import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s25191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 734173610880778264) (lf 57349) (lf 57349)) (node (lf 1908903) (lf 1134992876326207516) (lf 1908903) (lf 1908903)) (node (lf 8707854109071898132620) (lf 137999849668635) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 138554371817700) (lf 118758396592166) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10268778631) (lf 123158389325868) (lf 10268778631) (lf 10268778631)) (node (lf 34638307581975) (lf 117658348077086) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 15838699628) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 1153035864956862502) (lf 1040507) (lf 1040507))) (node (node (lf 46732801187861) (lf 1135019269370642508) (lf 46732801187861) (lf 46732801187861)) (node (lf 138551150149788) (lf 1008906378532012078) (lf 138551150149788) (lf 138551150149788)) (node (lf 15101305037) (lf 1071986461941547116) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 9003074071839315427408) (lf 3522845) (lf 3522845))) (node (node (lf 119309428007061) (lf 10200924184) (lf 119309428007061) (lf 119309428007061)) (node (lf 48933166964745) (lf 8265060179407863906358) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 8781695088973470040072) (lf 7852597349) (lf 7852597349)) (lf 3490127))) (node (node (node (lf 7158066364012550996100) (lf 89620667023388) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059428) (lf 1008892084881096732) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1712209) (lf 9396248588) (lf 1712209) (lf 1712209)) (node (lf 17047609574) (lf 129755526299716) (lf 17047609574) (lf 17047609574))) (node (node (lf 7453250302387237781643) (lf 1335342) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772813337) (lf 1008905279020367916) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332377) (lf 1130517866820010022) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445872513899808129212) (lf 9076734934150581715000) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 17044108140563) (lf 1135024762163740739) (lf 17044108140563) (lf 17044108140563)) (node (lf 1441187619047702584) (lf 1135017065582231598) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523603999) (lf 7674521149379438624776) (lf 8523603999) (lf 8523603999)) (node (lf 3326247) (lf 1153052362060709992) (lf 3326247) (lf 3326247))) (node (node (lf 10478164998020038606868) (lf 963853888912883736) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 128106595147973) (lf 1008918473160097856) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 7969876222341210996748) (lf 16443547845) (lf 16443547845)) (lf 3391835))) (node (node (node (lf 13221601413) (lf 86865915248670) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 10603560990) (lf 1482805) (lf 1482805)) (node (lf 102158438002440724053245970) (lf 10403102742) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 17181573200) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 100061195821110) (lf 1171471) (lf 1171471)) (node (lf 516123) (lf 13422362668) (lf 516123) (lf 516123)) (node (lf 778315) (lf 1130512371275055172) (lf 778315) (lf 778315)) (node (lf 17249059068) (lf 9002947964452679057476) (lf 17249059068) (lf 17249059068))) (node (node (lf 100615985488019) (lf 702645107840745496) (lf 100615985488019) (lf 100615985488019)) (node (lf 55531042086981) (lf 16912449582) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490649) (lf 8707610875103090622472) (lf 141302345490649) (lf 141302345490649)) (lf 3424567)) (node (node (lf 86441664369572064459407374) (lf 9371909843336049639448) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560226109437932765320) (lf 112163608428616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 8781587005880947834894) (lf 15638257863) (lf 15638257863)) (lf 3342697))) (node (node (node (lf 10134610055) (lf 1144021518340046878) (lf 10134610055) (lf 10134610055)) (node (lf 103915996881045) (lf 9297978755151535980574) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 13154345028) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975031351) (lf 135256305746036) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114358739894408) (lf 918844288233209928) (lf 114358739894408) (lf 114358739894408)) (node (lf 2056347) (lf 15033172012) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 1062963868517138459) (lf 2056403) (lf 2056403)) (node (lf 3383707) (lf 9076734941847163109446) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346069) (lf 810731499300421656) (lf 48929945346069) (lf 48929945346069)) (node (lf 127008023060679) (lf 12080283700) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 7969885227341442498568) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 12148056197) (lf 918820090991181852) (lf 12148056197) (lf 12148056197)) (node (lf 100344827939109294114947140) (lf 138552156323916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 9076870022348193775636) (lf 16040960235) (lf 16040960235)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 878301993096364056) (lf 1138821) (lf 1138821)) (node (lf 1908901) (lf 7896026204447548293148) (lf 1908901) (lf 1908901)) (node (lf 7449747527) (lf 1130494775062216712) (lf 7449747527) (lf 7449747527)) (node (lf 138554371768524) (lf 108863999754296) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 110511187370117) (lf 138549404860460) (lf 110511187370117) (lf 110511187370117)) (node (lf 93696104730988573316399126) (lf 139648580960286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571270) (lf 16846274670) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056435) (lf 1153055656166457382) (lf 2056435) (lf 2056435))) (node (node (lf 99516339626131) (lf 123151745450051) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362592287) (lf 109955995140142) (lf 4362592287) (lf 4362592287)) (node (lf 14832738461) (lf 1108016360619688046) (lf 14832738461) (lf 14832738461)) (node (lf 3473695) (lf 1153055658985029712) (lf 3473695) (lf 3473695))) (node (node (lf 972878684850667656) (lf 7527082313574408159256) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 44535120437257) (lf 12214501430) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 9076870015751124008968) (lf 7315693637) (lf 7315693637)) (lf 3375445))) (node (node (node (lf 2483101701) (lf 900827138327379996) (lf 2483101701) (lf 2483101701)) (node (lf 11142112669538808283150) (lf 8265105201110486532124) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510223433) (lf 1130517865209397262) (lf 6510223433) (lf 6510223433)) (node (lf 7315726417) (lf 114362497499206) (lf 7315726417) (lf 7315726417))) (node (node (lf 24740957888517) (lf 139646432993326) (lf 24740957888517) (lf 24740957888517)) (node (lf 12416639157) (lf 100061195714604) (lf 12416639157) (lf 12416639157)) (node (lf 119311441666201) (lf 1071947981182058534) (lf 119311441666201) (lf 119311441666201)) (node (lf 14093884496544902529086) (lf 1153051259327840312) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 47832447049751) (lf 1135030262339436640) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926223028280) (lf 1135019264605519918) (lf 175926223028280) (lf 175926223028280)) (node (lf 17114587351) (lf 107761266884616) (lf 17114587351) (lf 17114587351)) (node (lf 3506477) (lf 1153056760509939822) (lf 3506477) (lf 3506477))) (node (node (lf 121506572181645) (lf 1143997876692058136) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912455614601) (lf 123151745450048) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 8781623033578455236620) (lf 7449944167) (lf 7449944167)) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 900827138461597726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33538930286629) (lf 918821190502826014) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135158293) (lf 1130531059885998102) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 134154915053656) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3154370575) (lf 13087719478) (lf 3154370575) (lf 3154370575)) (node (lf 1564861) (lf 963882476215304236) (lf 1564861) (lf 1564861)) (node (lf 614427) (lf 1130522266879852612) (lf 614427) (lf 614427)) (node (lf 17249042656) (lf 8781623064364780814404) (lf 17249042656) (lf 17249042656))) (node (node (lf 118208171532423) (lf 85772107743256) (lf 118208171532423) (lf 118208171532423)) (node (lf 112713432342661) (lf 9371765743541136310324) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474257) (lf 8560117987306438590472) (lf 141302345474257) (lf 141302345474257)) (lf 3359035)) (node (node (lf 999903581552459918) (lf 139648178307096) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663051) (lf 123158724870216) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1153051256509267982) (lf 16040911015) (lf 16040911015)) (lf 3375473))) (node (node (node (lf 13355901063) (lf 100066497314860) (lf 13355901063) (lf 13355901063)) (node (lf 6936804533563976614036) (lf 86867056263198) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103366625961301253300994070) (lf 13288562758) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798732086115580952630) (lf 8707691955289546227748) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 3422740499) (lf 1135017065582231619) (lf 3422740499) (lf 3422740499)) (node (lf 4362575917) (lf 1144052852273938476) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 1130534362313244752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293449) (lf 8781623065464292442182) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 918817891967926296) (lf 31337759285257) (lf 31337759285257)) (node (lf 1035937878814244998) (lf 9298167918430513791028) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925351) (lf 9002902895471056437256) (lf 1925351) (lf 1925351)) (lf 3293511)) (node (node (lf 30239724199943) (lf 10469343260) (lf 30239724199943) (lf 30239724199943)) (node (lf 100344827939107644646129676) (lf 1144031961552699476) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943787) (lf 130851950936086) (lf 16040943787) (lf 16040943787)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 10939990040) (lf 1138823) (lf 1138823)) (node (lf 1044936279761125512) (lf 963856087936139292) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449698375) (lf 1130517864806744072) (lf 7449698375) (lf 7449698375)) (node (lf 8523735087) (lf 130854232637496) (lf 8523735087) (lf 8523735087))) (node (node (lf 1646729) (lf 98966985670702) (lf 1646729) (lf 1646729)) (node (lf 7010591510958326464662) (lf 112155286683692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 16846340214) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050675216444) (lf 8707746009480191049784) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99516339626117) (lf 688195) (lf 99516339626117) (lf 99516339626117)) (node (lf 8523341879) (lf 123151745286190) (lf 8523341879) (lf 8523341879)) (node (lf 794719) (lf 76974940848136) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 8781713147352444665944) (lf 3195173) (lf 3195173))) (node (node (lf 221203) (lf 819738699360550936) (lf 221203) (lf 221203)) (node (lf 57730333810761) (lf 139650191573046) (lf 57730333810761) (lf 57730333810761)) (node (lf 6778560549) (lf 114358605185036) (lf 6778560549) (lf 6778560549)) (lf 3539285))) (node (node (node (lf 4630618117) (lf 1008895937198424092) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 9371954881531346681884) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 1130494775867523092) (lf 5436448841) (lf 5436448841)) (node (lf 202317388120144) (lf 130855172161606) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 10537246859) (lf 1008905279020490804) (lf 10537246859) (lf 10537246859)) (node (lf 101717040857240) (lf 1144014369366392876) (lf 101717040857240) (lf 101717040857240)) (node (lf 123159866687640) (lf 1130511270958104632) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304358953199) (lf 8707755023276515573828) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100615582834835) (lf 16912769148) (lf 100615582834835) (lf 100615582834835)) (node (lf 614467) (lf 688174) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 127552476479496) (lf 1843297) (lf 1843297)) (lf 3506479)) (node (node (lf 990895282651873420) (lf 112160387203096) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128107132035269) (lf 1008923970718318656) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986864231) (lf 114358739402766) (lf 7986864231) (lf 7986864231)) (lf 3490145))) (node (node (node (lf 4764803079) (lf 1008895937332641822) (lf 4764803079) (lf 4764803079)) (node (lf 64325524299813) (lf 1144001175226794014) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135043605) (lf 1130538756467507222) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 130857453863016) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171597) (lf 5637693504) (lf 1171597) (lf 1171597)) (node (lf 2056381) (lf 1144026463994478636) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 1098986069003108379) (lf 1810635) (lf 1810635)) (node (lf 3219847) (lf 1153051260133146692) (lf 3219847) (lf 3219847))) (node (node (lf 7895918115861830975622) (lf 711652307095502872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8412634141899923931268) (lf 12080119860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564942032) (lf 7305793433487435923464) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522875)) (node (node (lf 352291) (lf 711654507326717980) (lf 352291) (lf 352291)) (node (lf 15772262603) (lf 963882476215369804) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 118757188632596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178869))) (node (node (node (lf 1188963496369373188) (lf 13086752812) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 9002857884217955877012) (lf 1134993975837982750) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 16846028880) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050111280365782) (lf 9003074047650059616292) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12013723795) (lf 112155823800387) (lf 12013723795) (lf 12013723795)) (node (lf 4094074909) (lf 1008905279020367918) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 1130531064315183192) (lf 8389402717) (lf 8389402717)) (node (lf 3162391) (lf 1153051260267364422) (lf 3162391) (lf 3162391))) (node (node (lf 10330573028832560988180) (lf 10200907800) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 44535120453701) (lf 9372080995515052818484) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990891) (lf 8781587002582412951560) (lf 1990891) (lf 1990891)) (lf 3440973)) (node (node (lf 10847144912192639614982) (lf 819740897712652316) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510062301381) (lf 17046683732) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501005) (lf 7674674279463350894614) (lf 8389501005) (lf 8389501005)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 734173611149213724) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 1144000075715313692) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322848423588385046542) (lf 1130534357481406472) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 8523735087) (lf 108864805060676) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624254603) (lf 117658683621422) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651826838) (lf 138546786975788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 2097403) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304224719069) (lf 9076689898154307928120) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 810731505810817156) (lf 138551552344148) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819292319) (lf 918844280247222318) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 7305550239107557474312) (lf 8523604055) (lf 8523604055)) (node (lf 3162407) (lf 8781713156148537688168) (lf 3162407) (lf 3162407))) (node (node (lf 1269907) (lf 9297978751853001097240) (lf 1269907) (lf 1269907)) (node (lf 99135754527527676485877828) (lf 1135017065582231616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 130851279847436) (lf 15638241445) (lf 15638241445)) (lf 3473751))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 10000343173) (lf 10000343173)) (node (lf 12148170899) (lf 819741997224263710) (lf 12148170899) (lf 12148170899)) (node (lf 15101206733) (lf 1130522263658627092) (lf 15101206733) (lf 15101206733)) (node (lf 7986896979) (lf 127557308317776) (lf 7986896979) (lf 7986896979))) (node (node (lf 13758472325) (lf 13087703092) (lf 13758472325) (lf 13758472325)) (node (lf 499739) (lf 123151745286188) (lf 499739) (lf 499739)) (node (lf 761939) (lf 1130534360702631992) (lf 761939) (lf 761939)) (node (lf 9445881521099733975230) (lf 7969930296323065118788) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118208171548823) (lf 17046683715) (lf 118208171548823) (lf 118208171548823)) (node (lf 1663171) (lf 1135024762163740718) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 17180983304) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424565)) (node (node (lf 10551816850382935736334) (lf 1134990677303263256) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 128106595131529) (lf 15033172032) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 135249460641806) (lf 7986798631) (lf 7986798631)) (lf 3309923))) (node (node (node (lf 4764917767) (lf 13087522846) (lf 4764917767) (lf 4764917767)) (node (lf 134702322573461) (lf 98966650126366) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400518164) (lf 12349300792) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134706416615604) (lf 135255768875116) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1155209) (lf 548928) (lf 1155209) (lf 1155209)) (node (lf 2056383) (lf 138546787287084) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1071965573368102982) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 8560226107782356140102) (lf 3449251) (lf 3449251))) (node (node (lf 7896026205551422750854) (lf 8264852997332330070040) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5839069255) (lf 109963242962996) (lf 5839069255) (lf 5839069255)) (node (lf 942183) (lf 8707745983091911983112) (lf 942183) (lf 942183)) (lf 3440961)) (node (node (lf 1400995) (lf 86871887822876) (lf 1400995) (lf 1400995)) (node (lf 59928820162629) (lf 1144026463994544204) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 7674674278363839266836) (lf 15638241481) (lf 15638241481)) (lf 3342711))) (node (node (node (lf 1188989885655097350) (lf 112163272884268) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 34638441930791) (lf 112160789856286) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 16846094424) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050110474928310) (lf 8560172046994641551398) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 15944596496403) (lf 13690830915) (lf 15944596496403) (lf 15944596496403)) (node (lf 8389107741) (lf 900819985864507438) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 1130538761970434152) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 8707836094666878156880) (lf 3391773) (lf 3391773))) (node (node (lf 101715094462601) (lf 83567179055128) (lf 101715094462601) (lf 101715094462601)) (node (lf 48933703852103) (lf 12214337590) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990819) (lf 8560262102494514708488) (lf 1990819) (lf 1990819)) (lf 3359055)) (node (node (lf 1368229) (lf 85767544487964) (lf 1368229) (lf 1368229)) (node (lf 130305886822541) (lf 9372081014206750490710) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 114360215797796) (lf 68726792233005) (lf 68726792233005)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 878288798956634136) (lf 155653) (lf 155653)) (node (lf 15637880999) (lf 1144000075715166236) (lf 15637880999) (lf 15637880999)) (node (lf 8707854107422429315212) (lf 1130481580922486792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307833233612) (lf 127554489745446) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 110511187370119) (lf 1335340) (lf 110511187370119) (lf 110511187370119)) (node (lf 65424633159703) (lf 9371909846634584522782) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 15972810779) (lf 135804116164759) (lf 135804116164759)) (node (lf 1007723) (lf 8560262118987189125158) (lf 1007723) (lf 1007723))) (node (node (lf 83418980840614172431630340) (lf 1144026463994478659) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564735) (lf 12214255662) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 1130534364192292972) (lf 16980386013) (lf 16980386013)) (node (lf 3359007) (lf 1153051260938453072) (lf 3359007) (lf 3359007))) (node (node (lf 119309428007049) (lf 1134990677302951960) (lf 119309428007049) (lf 119309428007049)) (node (lf 57729259986953) (lf 112162400469046) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 8781713103371979554824) (lf 7047258181) (lf 7047258181)) (lf 3539279))) (node (node (node (lf 1089541) (lf 89620667170844) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856059404) (lf 10469670940) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436448841) (lf 1130537656284774412) (lf 5436448841) (lf 5436448841)) (node (lf 7449976937) (lf 130855037943876) (lf 7449976937) (lf 7449976937))) (node (node (lf 1155085) (lf 548910) (lf 1155085) (lf 1155085)) (node (lf 35737953558553) (lf 12080021548) (lf 35737953558553) (lf 35737953558553)) (node (lf 48933972287513) (lf 1130522264866586662) (lf 48933972287513) (lf 48933972287513)) (node (lf 9335178535360133824700) (lf 1153035866164822072) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 30238650343447) (lf 1135024766928781398) (lf 30238650343447) (lf 30238650343447)) (node (lf 1441187619047702584) (lf 1144024264971190318) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321431) (lf 90169080578056) (lf 15101321431) (lf 15101321431)) (node (lf 3375405) (lf 1153052362329145452) (lf 3375405) (lf 3375405))) (node (node (lf 10478164998020038606860) (lf 1008889885857677336) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 110514274869385) (lf 13690830912) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 8560172032700990390284) (lf 16443547813) (lf 16443547813)) (lf 3440987))) (node (node (node (lf 11074183301) (lf 89620801241118) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579237) (lf 1134993975837818910) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309215443) (lf 1130494776001740822) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 127557845188696) (lf 16577880243) (lf 16577880243))) (node (node (lf 25840603750411) (lf 963877534855512118) (lf 25840603750411) (lf 25840603750411)) (node (lf 1007679) (lf 1135017065582231596) (lf 1007679) (lf 1007679)) (node (lf 1007711) (lf 936856480001851419) (lf 1007711) (lf 1007711)) (node (lf 141304291885280) (lf 9076734940747651481668) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 118208171532435) (lf 702645109048705048) (lf 118208171532435) (lf 118208171532435)) (node (lf 46734412128261) (lf 17046683694) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345490641) (lf 7231952413996934955016) (lf 141302345490641) (lf 141302345490641)) (lf 3178809)) (node (node (lf 855771350710796430) (lf 123155503644696) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8560262138234951729288) (lf 9371864833728054919240) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 8560262105793049591822) (lf 15638257831) (lf 15638257831)) (lf 3457387))) (node (node (node (lf 11208351879) (lf 4496670764) (lf 11208351879) (lf 11208351879)) (node (lf 134702859460773) (lf 9371765731446508404766) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003847) (lf 16845930564) (lf 65426781003847) (lf 65426781003847)) (node (lf 13798732086116386390070) (lf 17181868148) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1204243) (lf 13423108168) (lf 1204243) (lf 1204243)) (node (lf 9224227824150015983770) (lf 1135030259721961516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 1062963869524000848) (lf 1728667) (lf 1728667)) (node (lf 3178761) (lf 1153035867104346182) (lf 3178761) (lf 3178761))) (node (node (lf 31337759301641) (lf 819738698689380376) (lf 31337759301641) (lf 31337759301641)) (node (lf 118210990497927) (lf 1135006070466052148) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 8560181037701221892104) (lf 1990885) (lf 1990885)) (lf 3195205)) (node (node (lf 15369412773) (lf 85767544471580) (lf 15369412773) (lf 15369412773)) (node (lf 100344237589254090412032012) (lf 139651667968076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 108861718052886) (lf 15906726091) (lf 15906726091)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 107212584943640) (lf 1204357) (lf 1204357)) (node (lf 1515657) (lf 100066027552796) (lf 1515657) (lf 1515657)) (node (lf 5436399631) (lf 1130504670667014152) (lf 5436399631) (lf 5436399631)) (node (lf 1957999) (lf 114361557975096) (lf 1957999) (lf 1957999))) (node (node (lf 13490004101) (lf 138546787147820) (lf 13490004101) (lf 13490004101)) (node (lf 101717107957911) (lf 98959536537644) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 16509747227) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 7305793459875714990136) (lf 2056427) (lf 2056427))) (node (node (lf 86321931657349) (lf 123158389325908) (lf 86321931657349) (lf 86321931657349)) (node (lf 8523358271) (lf 112155286831150) (lf 8523358271) (lf 8523358271)) (node (lf 16980353181) (lf 1130538762373087342) (lf 16980353181) (lf 16980353181)) (node (lf 3490079) (lf 1153056758496673872) (lf 3490079) (lf 3490079))) (node (node (lf 972878684850651272) (lf 98966247473176) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57730333745221) (lf 117659958689846) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 1153052355618258952) (lf 7315693605) (lf 7315693605)) (lf 3391829))) (node (node (node (lf 4630585349) (lf 918820090991370268) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852390) (lf 117658213859356) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 663625) (lf 1130522263255973902) (lf 663625) (lf 663625)) (node (lf 202317522370664) (lf 118760544075846) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 42334217674757) (lf 918833285130903604) (lf 42334217674757) (lf 42334217674757)) (node (lf 101717107974297) (lf 1008906378532012076) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622395033) (lf 1130534359494672422) (lf 123709622395033) (lf 123709622395033)) (node (lf 14093884496544902398014) (lf 7674737355146901635140) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 84022336846697872777953286) (lf 1135030259721961539) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 175926223011896) (lf 1144026463994478638) (lf 175926223011896) (lf 175926223011896)) (node (lf 14967038111) (lf 108860778528776) (lf 14967038111) (lf 14967038111)) (node (lf 3359023) (lf 1153056760912593012) (lf 3359023) (lf 3359023))) (node (node (lf 846763051944411276) (lf 109961363914776) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 128107668906183) (lf 688192) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986815079) (lf 8781695091172493295628) (lf 7986815079) (lf 7986815079)) (lf 3375457))) (node (node (node (lf 1006706695) (lf 918823944785068062) (lf 1006706695) (lf 1006706695)) (node (lf 31339638464533) (lf 1008893184392413214) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 1130533258909286422) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798452) (lf 135254426697816) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10671480971) (lf 1135007169977540662) (lf 10671480971) (lf 10671480971)) (node (lf 1548467) (lf 1008918473160097836) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 1130531062973005892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162371) (lf 8707908145663846449220) (lf 3162371) (lf 3162371))) (node (node (lf 118209782210711) (lf 9297861658262689251352) (lf 118209782210711) (lf 118209782210711)) (node (lf 125907840311429) (lf 98961684168756) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345441489) (lf 8707691939896383438856) (lf 141302345441489) (lf 141302345441489)) (lf 3391803)) (node (node (lf 8191210140077751713934) (lf 9372080980121890029592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 630859) (lf 138551887888456) (lf 630859) (lf 630859)) (node (lf 16577781959) (lf 9076870019049658892302) (lf 16577781959) (lf 16577781959)) (lf 3408241))) (node (node (node (lf 13356032135) (lf 100060054863916) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 963857187447767070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 16845946950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421687) (lf 8781623046772594769956) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10134659219) (lf 1135017070347386952) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 819754091852234798) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1098992666072973339) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 8707908146763358076998) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 83568521216024) (lf 48929945329673) (lf 48929945329673)) (node (lf 8486466154191170060422) (lf 9371954894725486215220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 7969930263337716285448) (lf 1990887) (lf 1990887)) (lf 3539273)) (node (node (lf 56628540203047) (lf 1134992876326191132) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114897932) (lf 15033172052) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 135249997512726) (lf 15772246187) (lf 15772246187)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 1008892084880932892) (lf 3154485291) (lf 3154485291)) (node (lf 5033746447) (lf 1130522262853320712) (lf 5033746447) (lf 5033746447)) (node (lf 909359) (lf 134152767569976) (lf 909359) (lf 909359))) (node (node (lf 13490135177) (lf 100066497314862) (lf 13490135177) (lf 13490135177)) (node (lf 9076653869361651925158) (lf 117653515911212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 2097179) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050138345532) (lf 7674737348549831868472) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6641530511650192507012) (lf 1597524) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243487) (lf 524334) (lf 4228243487) (lf 4228243487)) (node (lf 8523620447) (lf 8559919828922833928200) (lf 8523620447) (lf 8523620447)) (node (lf 3227941) (lf 9003074076237361938520) (lf 3227941) (lf 3227941))) (node (node (lf 221195) (lf 7527091320773662916632) (lf 221195) (lf 221195)) (node (lf 48933703852041) (lf 918844280247222336) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906709733) (lf 118756651761676) (lf 15906709733) (lf 15906709733)) (lf 3359063))) (node (node (node (lf 2483200005) (lf 10469269532) (lf 2483200005) (lf 2483200005)) (node (lf 3691405331) (lf 138548935098396) (lf 3691405331) (lf 3691405331)) (node (lf 6510223437) (lf 1130504671472320532) (lf 6510223437) (lf 6510223437)) (node (lf 7986913395) (lf 135253218738246) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758472331) (lf 12080021539) (lf 13758472331) (lf 13758472331)) (node (lf 516157) (lf 112155286831148) (lf 516157) (lf 516157)) (node (lf 119311374549144) (lf 936849885817864248) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358953183) (lf 8781541999571487998020) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 118207768879251) (lf 16912449603) (lf 118207768879251) (lf 118207768879251)) (node (lf 680003) (lf 138546787287086) (lf 680003) (lf 680003)) (node (lf 12986944728738600517712) (lf 129751499767816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522863)) (node (node (lf 8117414155484147122316) (lf 9298077831044803428376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912455598217) (lf 14362001472) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927751) (lf 118756785979406) (lf 7449927751) (lf 7449927751)) (lf 3514795))) (node (node (node (lf 1543626759) (lf 1008893184392585246) (lf 1543626759) (lf 1543626759)) (node (lf 64324987297813) (lf 810734798640676894) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 11006861348) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 138554908754148) (lf 135255500439656) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14026924173) (lf 123156241842240) (lf 14026924173) (lf 14026924173)) (node (lf 1564851) (lf 117653516222508) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 1130538759554515012) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 9076870048736472842308) (lf 3260675) (lf 3260675))) (node (node (lf 7896026205551489900690) (lf 6641539518842936737816) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1026930679425286276) (lf 1135006070465888308) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564909264) (lf 7674728314962298044424) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3350935)) (node (node (lf 417827) (lf 711654508668895260) (lf 417827) (lf 417827)) (node (lf 13758980235) (lf 1008918473160163404) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 130851816718356) (lf 1908841) (lf 1908841)) (lf 3195253))) (node (node (node (lf 9740205143286557491204) (lf 109955995164716) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002857885867424645268) (lf 1144001175226941470) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 14496235547) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050111280365750) (lf 9076870031144286797860) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14161207443) (lf 112163272949836) (lf 14161207443) (lf 14161207443)) (node (lf 8389107765) (lf 12080021550) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 1071975465952673819) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 9076870049835984470086) (lf 3277079) (lf 3277079))) (node (node (lf 84122774184073) (lf 1134990677302935576) (lf 84122774184073) (lf 84122774184073)) (node (lf 48933166964805) (lf 918834384642506806) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925315) (lf 9002947931467330224136) (lf 1925315) (lf 1925315)) (lf 3457357)) (node (node (lf 12282290311) (lf 85766202310684) (lf 12282290311) (lf 12282290311)) (node (lf 130306155323589) (lf 1144052852273938516) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389500973) (lf 9002947939163911618582) (lf 8389500973) (lf 8389500973)) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 711654507528044572) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 109961632350236) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920481182422974478) (lf 1130537656016338952) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139654017663206) (lf 114362363281476) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11476787339) (lf 123156241842222) (lf 11476787339) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 139646432821292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 1130504672680280102) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224653501) (lf 8707800052675719594040) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 810733704834072708) (lf 139646433132611) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 17114325175) (lf 109956800512046) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 81372987424776) (lf 6376054815) (lf 6376054815)) (node (lf 3211559) (lf 9003074085033454960744) (lf 3211559) (lf 3211559))) (node (node (lf 1269899) (lf 9371765728147973521432) (lf 1269899) (lf 1269899)) (node (lf 99135164195684672269221896) (lf 1144024264971190336) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 135249326424076) (lf 16443613413) (lf 16443613413)) (lf 3490135))) (node (node (node (lf 13221568645) (lf 1134992876326379548) (lf 13221568645) (lf 13221568645)) (node (lf 16308936883) (lf 86865713922078) (lf 16308936883) (lf 16308936883)) (node (lf 15101206729) (lf 1130531059751780372) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 129756331606096) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758603405) (lf 107214598045750) (lf 13758603405) (lf 13758603405)) (node (lf 1007677) (lf 524332) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 1130537659237564472) (lf 761931) (lf 761931)) (node (lf 9445881521099197104318) (lf 8560226106682844512324) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 100615582834823) (lf 17047249022) (lf 100615582834823) (lf 100615582834823)) (node (lf 1728707) (lf 1144031961552699438) (lf 1728707) (lf 1728707)) (node (lf 1585320401457315920) (lf 8707601867903835865096) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522869)) (node (node (lf 10551960965571011592206) (lf 1143997876692221976) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107668971721) (lf 1144037459110920256) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 17181032462) (lf 6912794663) (lf 6912794663)) (lf 3178857))) (node (node (node (lf 4765048839) (lf 1134996726899245086) (lf 4765048839) (lf 4765048839)) (node (lf 103916265447573) (lf 7527091324072197799966) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 12349038648) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 17181802604) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14026907785) (lf 1597504) (lf 14026907785) (lf 14026907785)) (node (lf 1466539) (lf 139646433132588) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1071965571220619334) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 8707800060372300988486) (lf 3482023) (lf 3482023))) (node (node (lf 1253401) (lf 86871619387416) (lf 1253401) (lf 1253401)) (node (lf 6912925767) (lf 112162266251316) (lf 6912925767) (lf 6912925767)) (node (lf 843843) (lf 8781532959386884407304) (lf 843843) (lf 843843)) (lf 3473729)) (node (node (lf 1466531) (lf 9371657643955939688476) (lf 1466531) (lf 1466531)) (node (lf 44535388872717) (lf 117661435084876) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 8707800032884510294036) (lf 128108541542600) (lf 128108541542600)) (lf 3449251))) (node (node (node (lf 1188989885655097348) (lf 5637693484) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 31339772698647) (lf 9298077834343338311710) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 15570526312) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372058511608756486326) (lf 8707745999584586399782) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29139004497941) (lf 13691805772) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058205) (lf 918834384642424878) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 140753058881640) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 8781695128555888640080) (lf 3440925) (lf 3440925))) (node (node (lf 119309428007063) (lf 918817891967942680) (lf 119309428007063) (lf 119309428007063)) (node (lf 57729796874311) (lf 1144014369366474806) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 8707836055084459556872) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408207)) (node (node (lf 15637733541) (lf 963856087935991836) (lf 15637733541) (lf 15637733541)) (node (lf 8707854109071898132676) (lf 138553498501216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824868412175078228012) (lf 118758262374436) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3539327))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 83565971005464) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515685) (lf 98966515908636) (lf 1515685) (lf 1515685)) (node (lf 8707854109071898083468) (lf 1130484879457419272) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 138554371817676) (lf 135251071254566) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 10268778629) (lf 548908) (lf 10268778629) (lf 10268778629)) (node (lf 93694038668630720082395158) (lf 123155906297886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068487) (lf 15973179502) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 8781713119864653971494) (lf 2072827) (lf 2072827))) (node (node (lf 86321931657363) (lf 117653516222531) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362592311) (lf 1135007169977434158) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 1130537662727225452) (lf 15101304989) (lf 15101304989)) (node (lf 3408159) (lf 9076870055333542608976) (lf 3408159) (lf 3408159))) (node (node (lf 828746454143238280) (lf 1143997876691910680) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 48933703852101) (lf 9298077847537477845046) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258149) (lf 9003074032256896827400) (lf 7047258149) (lf 7047258149)) (lf 3162451))) (node (node (node (lf 872488965) (lf 85766403784732) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 1134992876326518812) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223437) (lf 891797947900542990) (lf 6510223437) (lf 6510223437)) (node (lf 7449976913) (lf 135253084520516) (lf 7449976913) (lf 7449976913))) (node (node (lf 24740957888523) (lf 1597486) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737953542169) (lf 1135006070465789996) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509769) (lf 1130531060959739942) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089087) (lf 8781623057767711047736) (lf 2089087) (lf 2089087))) (node (node (lf 47830836387863) (lf 15033172035) (lf 47830836387863) (lf 47830836387863)) (node (lf 1441187619047702584) (lf 963882476215304238) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114603743) (lf 91268592222216) (lf 17114603743) (lf 17114603743)) (node (lf 3391789) (lf 1153055660864077932) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663780156267462668) (lf 10201071640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 119311039013063) (lf 1144026463994478656) (lf 119311039013063) (lf 119311039013063)) (node (lf 15369543845) (lf 8707800028486463782924) (lf 15369543845) (lf 15369543845)) (lf 3490139))) (node (node (node (lf 13221666949) (lf 810734798842003486) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864371) (lf 1144001175226777630) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134419) (lf 1130504671606538262) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 129756868477016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080497675) (lf 1008906378532118582) (lf 2080497675) (lf 2080497675)) (node (lf 417835) (lf 1144024264971190316) (lf 417835) (lf 417835)) (node (lf 680011) (lf 1130517868833275972) (lf 680011) (lf 680011)) (node (lf 141304291885280) (lf 8560262135479863541828) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 118209782145171) (lf 7526974227183351070744) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926681079912863791333380) (lf 1144052852273938478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961617) (lf 7305739390291907379208) (lf 123709890961617) (lf 123709890961617)) (lf 3211577)) (node (node (lf 999886538786652302) (lf 9371954879332323426328) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560262142083443769480) (lf 13422461000) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 8781623034677966864398) (lf 16577847527) (lf 16577847527)) (lf 3244397))) (node (node (node (lf 13355835527) (lf 98966985670700) (lf 13355835527) (lf 13355835527)) (node (lf 134702859460757) (lf 900806791725056030) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426780905495) (lf 13288128539) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086116386258998) (lf 17181884534) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 16912449580) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 1130533262801600592) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 8560262136579375169606) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346057) (lf 83567179038744) (lf 48929945346057) (lf 48929945346057)) (node (lf 1035945575462789314) (lf 117659824472116) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876163) (lf 8707754990291166740488) (lf 1876163) (lf 1876163)) (lf 3342661)) (node (node (lf 1026919682161262724) (lf 963856087935975452) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827885064449117683724) (lf 9372081008709192351820) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 114359276273686) (lf 15906726059) (lf 15906726059)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 963877532842246168) (lf 1335429) (lf 1335429)) (node (lf 1908921) (lf 918820090991345692) (lf 1908921) (lf 1908921)) (node (lf 7449862225) (lf 1130511267736879112) (lf 7449862225) (lf 7449862225)) (node (lf 7449960495) (lf 118759604551736) (lf 7449960495) (lf 7449960495))) (node (node (lf 1253513) (lf 138551552344108) (lf 1253513) (lf 1253513)) (node (lf 135802102669463) (lf 100059182383148) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 16510050422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 7674728341350577111096) (lf 2072701) (lf 2072701))) (node (node (lf 99516339658901) (lf 688163) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228309039) (lf 5637668910) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 140753461166107) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 8707908156658962727000) (lf 3522847) (lf 3522847))) (node (node (lf 237595) (lf 9297969744653746339864) (lf 237595) (lf 237595)) (node (lf 48933166948361) (lf 123157516910646) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 101164465455116) (lf 7852564549) (lf 7852564549)) (lf 3424597))) (node (node (node (lf 1409392645) (lf 918841536836894748) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 9371909845535072895004) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 794705) (lf 1071941932995690510) (lf 794705) (lf 794705)) (node (lf 202317522370640) (lf 127556637229126) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 42334217805837) (lf 98961684193332) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639129) (lf 12214255660) (lf 12416639129) (lf 12416639129)) (node (lf 123159866687688) (lf 1130537658029604902) (lf 123159866687688) (lf 123159866687688)) (node (lf 14093884496544365527102) (lf 7969885260326791331908) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 84023517546404981246148614) (lf 1144037459110920227) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 565315) (lf 117653516222510) (lf 565315) (lf 565315)) (node (lf 17114587295) (lf 114358336749576) (lf 17114587295) (lf 17114587295)) (lf 3408175)) (node (node (lf 990878240020267148) (lf 918817892505059352) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 119310502125705) (lf 138546787287104) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 9003074034455920082956) (lf 7047274567) (lf 7047274567)) (lf 3408225))) (node (node (node (lf 1543577607) (lf 918821190502998046) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864357) (lf 10603577374) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 1130534358420930582) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 17181638744) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10671480967) (lf 112155286855744) (lf 10671480967) (lf 10671480967)) (node (lf 1548459) (lf 13690830892) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 1130533261996294212) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 8781695121958818873412) (lf 3187075) (lf 3187075))) (node (node (lf 118209782145159) (lf 9371648634557661675544) (lf 118209782145159) (lf 118209782145159)) (node (lf 1026932878649893058) (lf 963869282075672628) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1013431976714764496) (lf 8781478916191355863048) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473723)) (node (node (lf 303139) (lf 711654506118758428) (lf 303139) (lf 303139)) (node (lf 876619) (lf 139651399532616) (lf 876619) (lf 876619)) (node (lf 16577781927) (lf 101165002326036) (lf 16577781927) (lf 16577781927)) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 10939269164) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857885867424759956) (lf 1008893184392560670) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 13959913552) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310323383) (lf 8781695104366632828964) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12013707411) (lf 1144024264971190339) (lf 12013707411) (lf 12013707411)) (node (lf 8389140541) (lf 900818886352863278) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 1098992666543030352) (lf 6510321749) (lf 6510321749)) (node (lf 3178765) (lf 8781695123058330501190) (lf 3178765) (lf 3178765))) (node (node (lf 48932092846101) (lf 963853888912719896) (lf 48932092846101) (lf 48932092846101)) (node (lf 1035945575395639430) (lf 138550545711156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892547) (lf 8560226073697495678984) (lf 1892547) (lf 1892547)) (lf 3375437)) (node (node (lf 10846928735012479320070) (lf 1144000075715149852) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082885) (lf 1144037459110920276) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 17181098006) (lf 1941613) (lf 1941613)) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (node (lf 15771984011) (lf 10469507100) (lf 15771984011) (lf 15771984011)) (node (lf 7449665551) (lf 1130531058946473992) (lf 7449665551) (lf 7449665551)) (node (lf 8523735147) (lf 135252279214136) (lf 8523735147) (lf 8523735147))) (node (node (lf 9597722763) (lf 10939269166) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651925142) (lf 123151745138732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 2097307) (lf 1777753) (lf 1777753)) (node (lf 114852565098911132447113276) (lf 8560181064089500958776) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 702645114753925252) (lf 138549404860500) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8523341871) (lf 138546787123246) (lf 8523341871) (lf 8523341871)) (node (lf 6510338079) (lf 8707493781512778776584) (lf 6510338079) (lf 6510338079)) (node (lf 3260709) (lf 9076870059731589120088) (lf 3260709) (lf 3260709))) (node (node (lf 1286299) (lf 819738700702728216) (lf 1286299) (lf 1286299)) (node (lf 57729796874249) (lf 1008916274136809536) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 127552744914956) (lf 16443580645) (lf 16443580645)) (lf 3408215))) (node (node (node (lf 4630683653) (lf 10940022812) (lf 4630683653) (lf 4630683653)) (node (lf 7717969971) (lf 139648446742556) (lf 7717969971) (lf 7717969971)) (node (lf 123709085556937) (lf 1130512368053829652) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679251) (lf 17181491270) (lf 7852679251) (lf 7852679251))) (node (node (lf 112710479093899) (lf 12080930868) (lf 112710479093899) (lf 112710479093899)) (node (lf 499763) (lf 5637668908) (lf 499763) (lf 499763)) (node (lf 123159866572952) (lf 1130531062167699512) (lf 123159866572952) (lf 123159866572952)) (node (lf 141304358887615) (lf 9002902928456405270596) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 87421443301511) (lf 16913031292) (lf 87421443301511) (lf 87421443301511)) (node (lf 1614019) (lf 139646433132590) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 130851011411976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375413)) (node (node (lf 1302559) (lf 9371864807339775852568) (lf 1302559) (lf 1302559)) (node (lf 128107668906181) (lf 1135024762163740736) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 127552879132686) (lf 7449927719) (lf 7449927719)) (lf 3539297))) (node (node (node (lf 2617368583) (lf 10940039198) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593337364) (lf 810734799982854174) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 16845684774) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513980596) (lf 130857722298476) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171593) (lf 123151745310784) (lf 1171593) (lf 1171593)) (node (lf 1564843) (lf 123151745450028) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 1130531063107223622) (lf 1810587) (lf 1810587)) (node (lf 3293443) (lf 1153052359644790852) (lf 3293443) (lf 3293443))) (node (node (lf 7896026202252887867526) (lf 711652308303462424) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1026932878448541828) (lf 1144013269854847028) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1153045214430691536) (lf 7969876220142187741192) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3375425)) (node (node (lf 1351843) (lf 7895918118056491204636) (lf 1351843) (lf 1351843)) (node (lf 1053954476615417994) (lf 13690896460) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1621353597059760200) (lf 135249863294996) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3162487))) (node (node (node (lf 1188989884648439812) (lf 112161125400620) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1499191) (lf 109961766567966) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 14496784472) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144050111280234678) (lf 7674674288259443916838) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7748434236364146507923) (lf 1008918477656555596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009373) (lf 1144013269854748718) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 1130538760896692312) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 1153052359779008582) (lf 3424537) (lf 3424537))) (node (node (lf 101715094462613) (lf 1143997876691894296) (lf 101715094462613) (lf 101715094462613)) (node (lf 57729259987013) (lf 100061195796534) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 9076734907762302648328) (lf 1925283) (lf 1925283)) (lf 3490125)) (node (node (lf 15503646887) (lf 900805692213280796) (lf 15503646887) (lf 15503646887)) (node (lf 114912724033677) (lf 138552827412566) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 1153055655092715542) (lf 7315497005) (lf 7315497005)) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 878288799225069596) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 112160655638556) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879407054862) (lf 1130538755527983112) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16040935654) (lf 118760409858116) (lf 16040935654) (lf 16040935654))) (node (node (lf 13624270987) (lf 123151745310766) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 98960341893164) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 1130511269750145062) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445872513900345131228) (lf 8781587028970692018232) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 810733705035423876) (lf 14362001475) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 17114325151) (lf 963880277192015918) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 6124994647185017716744) (lf 1040479) (lf 1040479)) (node (lf 3260711) (lf 1153051262549065832) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 918817891968090136) (lf 1286173) (lf 1286173)) (node (lf 114912455614661) (lf 112155823800384) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 8781478918390379118604) (lf 15906676933) (lf 15906676933)) (lf 3539287))) (node (node (node (lf 10000375941) (lf 1144000075715338268) (lf 10000375941) (lf 10000375941)) (node (lf 16308953267) (lf 918821190502809630) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 1130534358286712852) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 130855843250256) (lf 16443662547) (lf 16443662547))) (node (node (lf 112710479093893) (lf 900819985864613942) (lf 112710479093893) (lf 112710479093893)) (node (lf 516147) (lf 138546787123244) (lf 516147) (lf 516147)) (node (lf 761883) (lf 1130538758749208632) (lf 761883) (lf 761883)) (node (lf 9408965512754617893054) (lf 8707800059272789360708) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118207768879239) (lf 1144052852273938499) (lf 118207768879239) (lf 118207768879239)) (node (lf 1613893) (lf 15033172014) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098192) (lf 7305658325498614562824) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359031)) (node (node (lf 10551960982613777399830) (lf 8265105198911463276568) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560262142083443769540) (lf 16912449600) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 7969876223440722624526) (lf 16040927463) (lf 16040927463)) (lf 3211625))) (node (node (node (lf 10134560903) (lf 1134993975838007326) (lf 10134560903) (lf 10134560903)) (node (lf 101716973625493) (lf 8264961087021922041886) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 13153894427) (lf 65426915254343) (lf 65426915254343)) (node (lf 138554908639412) (lf 135255903092846) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1712269) (lf 138546787147840) (lf 1712269) (lf 1712269)) (node (lf 1466523) (lf 14362001452) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 1130534361642156102) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 8781587036667273412678) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 9297870665461944008728) (lf 13745439023113) (lf 13745439023113)) (node (lf 5839052807) (lf 9298077846437966217268) (lf 5839052807) (lf 5839052807)) (node (lf 106994141370981130044981282) (lf 9002893888271801679880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497)) (node (node (lf 10773348923200854310916) (lf 819740897712635932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928820162573) (lf 123158993305676) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 1153035863748902932) (lf 7449976939) (lf 7449976939)) (lf 3187075))) (node (node (node (lf 10268778631) (lf 123156241842220) (lf 10268778631) (lf 10268778631)) (node (lf 65424767508519) (lf 10603888670) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 16846225512) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056315) (lf 8707800042780114944038) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 1135019267223158860) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091061) (lf 100061195714606) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 140754334580840) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 9076843033735778336848) (lf 3473693) (lf 3473693))) (node (node (lf 101715094446217) (lf 963853888912736280) (lf 101715094446217) (lf 101715094446217)) (node (lf 44535120453641) (lf 109963377180726) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 8781623031379431981064) (lf 1876069) (lf 1876069)) (lf 3440975)) (node (node (lf 1515687) (lf 1008892084880785436) (lf 1515687) (lf 1515687)) (node (lf 8117504253868195217548) (lf 139653010145376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 135250937036836) (lf 139104127639757) (lf 139104127639757)) (lf 734172511369134104))))) (node (node (node (node (node (lf 1106053) (lf 89620398587928) (lf 1106053) (lf 1106053)) (node (lf 1351817) (lf 819740898383806492) (lf 1351817) (lf 1351817)) (node (lf 5436432455) (lf 1130485978969063432) (lf 5436432455) (lf 5436432455)) (node (lf 1135037413930598604) (lf 107764488110136) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13490004101) (lf 1597484) (lf 13490004101) (lf 13490004101)) (node (lf 93696104730989123407855638) (lf 138549069316126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 15972917358) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 9003074048749571244070) (lf 2089211) (lf 2089211))) (node (node (lf 99516071190675) (lf 123156241842260) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362592303) (lf 1144014369366392878) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 1130537662861443182) (lf 16980353229) (lf 16980353229)) (node (lf 3440927) (lf 1153052360450097232) (lf 3440927) (lf 3440927))) (node (node (lf 972861642219094152) (lf 810731500105793560) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729796874309) (lf 963870381587464246) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 1153051256106614792) (lf 7852630117) (lf 7852630117)) (lf 3293523))) (node (node (node (lf 1409359877) (lf 107212853215260) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 1144000075715477532) (lf 61026049777679) (lf 61026049777679)) (node (lf 663629) (lf 936833944174329870) (lf 663629) (lf 663629)) (node (lf 7449944145) (lf 17181474884) (lf 7449944145) (lf 7449944145))) (node (node (lf 42333143932939) (lf 138546787147822) (lf 42333143932939) (lf 42333143932939)) (node (lf 1405154423445291032) (lf 1144013269854748716) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 123709622509721) (lf 1130533259983028262) (lf 123709622509721) (lf 123709622509721)) (node (lf 14093884496544902529118) (lf 8707908139066776682552) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 47832447000599) (lf 15033983072) (lf 47832447000599) (lf 47832447000599)) (node (lf 175926223028284) (lf 13690830894) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321375) (lf 101164197019656) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 9076897093423981297774) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 1134990677303099416) (lf 103914386137229) (lf 103914386137229)) (node (lf 128107132035271) (lf 117653516222528) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 8560262104693537964044) (lf 1892455) (lf 1892455)) (lf 3539291))) (node (node (node (lf 13221798021) (lf 900806791725080606) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412517) (lf 86865713938462) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089988771729391762) (lf 1130512368188047382) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 130856380121176) (lf 2007157) (lf 2007157))) (node (node (lf 25840603750407) (lf 12214362166) (lf 25840603750407) (lf 25840603750407)) (node (lf 94905178124558540946620442) (lf 112155823800364) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007691) (lf 972885277557686299) (lf 1007691) (lf 1007691)) (node (lf 17249059040) (lf 8707836088069808390212) (lf 17249059040) (lf 17249059040))) (node (node (lf 100615985488007) (lf 8264843990133075312664) (lf 100615985488007) (lf 100615985488007)) (node (lf 97926681115941660810297348) (lf 100067638165556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474265) (lf 7674674271766769500168) (lf 141302345474265) (lf 141302345474265)) (lf 3277113)) (node (node (lf 999903581552459926) (lf 138548666662936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8560262142083443753096) (lf 117661166649416) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 8781695092272004923406) (lf 16040911047) (lf 16040911047)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 98960543219756) (lf 11208417415) (lf 11208417415)) (node (lf 134702322458773) (lf 918821190502973470) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 13288824902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798700558169410289718) (lf 8707610890496253411364) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5570207763) (lf 13423370312) (lf 5570207763) (lf 5570207763)) (node (lf 4362575925) (lf 17046683692) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 1071971067906097179) (lf 1663131) (lf 1663131)) (node (lf 3260681) (lf 8707836089169320017990) (lf 3260681) (lf 3260681))) (node (node (lf 48932092846103) (lf 900803493190008856) (lf 48932092846103) (lf 48932092846103)) (node (lf 963880284776317062) (lf 123157382692916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876131) (lf 8781541966586139164680) (lf 1876131) (lf 1876131)) (lf 3162439)) (node (node (lf 1368103) (lf 1008892084880769052) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 14362001492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 118757322850326) (lf 16040943819) (lf 16040943819)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 1008895936929988632) (lf 1597573) (lf 1597573)) (node (lf 1908873) (lf 85767544635420) (lf 1908873) (lf 1908873)) (node (lf 7449747471) (lf 1130512367248523272) (lf 7449747471) (lf 7449747471)) (node (lf 1040495) (lf 129754720993336) (lf 1040495) (lf 1040495))) (node (node (lf 13490135177) (lf 139646432993324) (lf 13490135177) (lf 13490135177)) (node (lf 135801968320663) (lf 4295344172) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 16509788278) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347516) (lf 8560172056890246201400) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99516071190661) (lf 1335380) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228309023) (lf 117653516058670) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 140753461534830) (lf 6510338135) (lf 6510338135)) (node (lf 3178789) (lf 8781695132953935151192) (lf 3178789) (lf 3178789))) (node (node (lf 253979) (lf 9371756720948718764056) (lf 253979) (lf 253979)) (node (lf 57729259970569) (lf 138550679928886) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 107761535320076) (lf 7852564517) (lf 7852564517)) (lf 3473749))) (node (node (node (lf 2483134469) (lf 107212853379100) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 123155772080156) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 1130534357884059662) (lf 53331750395977) (lf 53331750395977)) (node (lf 202317522337872) (lf 129755660517446) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 9887797121270128132100) (lf 1008905283517022260) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12416622745) (lf 1135007169977434156) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905540248) (lf 1130538757541249062) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 115457101795695841518534718) (lf 8560181070686570725444) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 87421443301523) (lf 1144037459110920259) (lf 87421443301523) (lf 87421443301523)) (node (lf 581699) (lf 123151745450030) (lf 581699) (lf 581699)) (node (lf 1144037465621446814) (lf 118756383326216) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3457327)) (node (node (lf 990895282651873428) (lf 7896125281440327368728) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 119311039013061) (lf 139646433132608) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 101164599672846) (lf 7047274535) (lf 7047274535)) (lf 3440993))) (node (node (node (lf 2617319431) (lf 86867056287774) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864341) (lf 1134993975837835294) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 1130537656955863062) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576181) (lf 129757942218856) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86871016292486) (lf 112163272884288) (lf 86871016292486) (lf 86871016292486)) (node (lf 1548443) (lf 1135019264605519916) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 1130534361507938372) (lf 1810643) (lf 1810643)) (node (lf 3195139) (lf 9003074065242245660740) (lf 3195139) (lf 3195139))) (node (node (lf 6715326495144419672198) (lf 711652306961285144) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 918844288368394372) (lf 1008905279020466228) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1153045214564942040) (lf 9076626821371245559816) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3506491)) (node (node (lf 319523) (lf 6715326497336932417564) (lf 319523) (lf 319523)) (node (lf 614411) (lf 9372081006510169096264) (lf 614411) (lf 614411)) (node (lf 15503777959) (lf 114359142055956) (lf 15503777959) (lf 15503777959)) (lf 3482023))) (node (node (node (lf 1122313) (lf 4496818220) (lf 1122313) (lf 1122313)) (node (lf 9002839869819446395028) (lf 10603724830) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 13959651408) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310192311) (lf 8781713118765142343716) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14161191059) (lf 1144024269602144328) (lf 14161191059) (lf 14161191059)) (node (lf 4094074925) (lf 963869282075574318) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 1130537660848177232) (lf 6510321741) (lf 6510321741)) (node (lf 3277077) (lf 9076843028238220197958) (lf 3277077) (lf 3277077))) (node (node (lf 48932092846089) (lf 1008889885857513496) (lf 48932092846089) (lf 48932092846089)) (node (lf 1646665) (lf 139650057355316) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 8707800026287440527368) (lf 1892515) (lf 1892515)) (lf 3391821)) (node (node (lf 10847144907794593103878) (lf 810733698323693596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871693) (lf 16912449620) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478765) (lf 7305658333195195957270) (lf 68726792478765) (lf 68726792478765)) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 1135014318682636312) (lf 1597575) (lf 1597575)) (node (lf 128654337392778) (lf 1134992876326354972) (lf 128654337392778) (lf 128654337392778)) (node (lf 12322920488879407054918) (lf 1130533257969762312) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523735143) (lf 17181376568) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476770955) (lf 112155286855726) (lf 11476770955) (lf 11476770955)) (node (lf 9076626847213796245654) (lf 376876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 2097275) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224719085) (lf 8781541992974418231352) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 810733705035423890) (lf 138546787287107) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8523341855) (lf 139646432968750) (lf 8523341855) (lf 8523341855)) (node (lf 778327) (lf 78074452492296) (lf 778327) (lf 778327)) (node (lf 3309861) (lf 1153056759033544792) (lf 3309861) (lf 3309861))) (node (node (lf 1302683) (lf 100065759117336) (lf 1302683) (lf 1302683)) (node (lf 57730333745161) (lf 13422362688) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 129751768203276) (lf 15638241477) (lf 15638241477)) (lf 3424599))) (node (node (node (lf 4630814725) (lf 10469531676) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 86864505962526) (lf 12282405043) (lf 12282405043)) (node (lf 14027432137) (lf 1130517865612050452) (lf 14027432137) (lf 14027432137)) (node (lf 7852679219) (lf 118761215164496) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246853) (lf 12080144436) (lf 10537246853) (lf 10537246853)) (node (lf 499755) (lf 117653516058668) (lf 499755) (lf 499755)) (node (lf 778333) (lf 1130533261190987832) (lf 778333) (lf 778333)) (node (lf 9445881521099734106334) (lf 1153030369411907652) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 100615985504407) (lf 17046986878) (lf 100615985504407) (lf 100615985504407)) (node (lf 1630403) (lf 14362001454) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 135249057988616) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391797)) (node (node (lf 34636696838159) (lf 10201235480) (lf 34636696838159) (lf 34636696838159)) (node (lf 119310502109321) (lf 1144031961552699456) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798663) (lf 130851414065166) (lf 7986798663) (lf 7986798663)) (lf 3162467))) (node (node (node (lf 2617434119) (lf 10603749406) (lf 2617434119) (lf 2617434119)) (node (lf 99517816152213) (lf 8264952079822667284510) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 12348489755) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 138554908754100) (lf 134156257230956) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1712271) (lf 1335360) (lf 1712271) (lf 1712271)) (node (lf 1564827) (lf 688172) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 1130533262130511942) (lf 1827027) (lf 1827027)) (node (lf 3416479) (lf 7969930297422576746566) (lf 3416479) (lf 3416479))) (node (node (lf 7896026205551489900678) (lf 711652309645639704) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1630279) (lf 8265042163909842763828) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877)) (lf 3408193)) (node (node (lf 1368227) (lf 8264852999531353325596) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 1135019264605585484) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 8781388850795878055956) (lf 15638257865) (lf 15638257865)) (lf 3252619))) (node (node (node (lf 9740205143286557491204) (lf 112155286855724) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339772796967) (lf 8265060166213724373022) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881943) (lf 14496522328) (lf 122610110881943) (lf 122610110881943)) (node (lf 1112522164304265398) (lf 7969876236634862157862) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1220629) (lf 1008918473160097859) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 100059853537326) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 1130537662458789992) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 8560262142076933308496) (lf 3375389) (lf 3375389))) (node (node (lf 119307280507029) (lf 819738698689396760) (lf 119307280507029) (lf 119307280507029)) (node (lf 40136939708425) (lf 1008906378532094006) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 1153035862943596552) (lf 1990851) (lf 1990851)) (lf 3539277)) (node (node (lf 1035927981061849222) (lf 918820090991198236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323533) (lf 139652339056726) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792429645) (lf 101166076067876) (lf 68726792429645) (lf 68726792429645)) (lf 3473791)))) (node (node (node (node (lf 1597587) (lf 89620667007004) (lf 1597587) (lf 1597587)) (node (lf 11068316684945203691532) (lf 9298077833243826683932) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12322920488879407022094) (lf 1130484879725854732) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 17047609578) (lf 127556503011396) (lf 17047609578) (lf 17047609578))) (node (node (lf 13624500363) (lf 376867) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558581) (lf 918833285130780716) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 1130512369261789222) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445872513900345000124) (lf 9002947957855609290808) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (node (lf 139650796011678) (lf 13422362670) (lf 139650796011678) (lf 139650796011678)) (node (lf 778271) (lf 7305586267904576503816) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 9076870068527682142312) (lf 3309863) (lf 3309863))) (node (node (lf 10478020865789331144716) (lf 83568521379864) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 119310502125765) (lf 963882476215304256) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676901) (lf 1153022669072302092) (lf 15906676901) (lf 15906676901)) (lf 3359067))) (node (node (node (lf 11074117765) (lf 89620801224734) (lf 11074117765) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 1008893184392396830) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 1130538756333289492) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 135253889826896) (lf 16443662515) (lf 16443662515))) (node (node (lf 918820095354028164) (lf 918834384642531382) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 516139) (lf 109956800512044) (lf 516139) (lf 516139)) (node (lf 778323) (lf 891820483057057819) (lf 778323) (lf 778323)) (node (lf 141304359002337) (lf 8781587035567761784900) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 118209782161559) (lf 702645107706527768) (lf 118209782161559) (lf 118209782161559)) (node (lf 46734412161093) (lf 1144037459110920238) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179345) (lf 7674593206973476683784) (lf 123710025179345) (lf 123710025179345)) (lf 3408183)) (node (node (lf 10551960982613777399822) (lf 117657945423896) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7969930299079227113608) (lf 17046683712) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 8560172033800502018062) (lf 16577798375) (lf 16577798375)) (lf 3309929))) (node (node (node (lf 13355786375) (lf 1135014319085289502) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025301) (lf 100066161770526) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 13154607172) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 17181818990) (lf 2023543) (lf 2023543))) (node (node (lf 1712265) (lf 139646432993344) (lf 1712265) (lf 1712265)) (node (lf 2056371) (lf 1135024762163740716) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 1130538759688732742) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 9002947965552190685254) (lf 3547567) (lf 3547567))) (node (node (lf 31337759301653) (lf 83565971079192) (lf 31337759301653) (lf 31337759301653)) (node (lf 98531217821732469624815622) (lf 1008905279020630068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 7674737322161552801800) (lf 1892581) (lf 1892581)) (lf 3522881)) (node (node (lf 10773348927598900822020) (lf 85766202294300) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551661581) (lf 9298167931624653324364) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288176133265261412394) (lf 8781713109969049321492) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3219847))) (node (node (node (lf 13490004103) (lf 123151745310764) (lf 13490004103) (lf 13490004103)) (node (lf 65424767508503) (lf 1134993975838146590) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 15838961772) (lf 135804116164807) (lf 135804116164807)) (node (lf 1024123) (lf 9002947947960004640806) (lf 1024123) (lf 1024123))) (node (node (lf 46732801155093) (lf 1135019264605519939) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091037) (lf 963870381587218478) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 1071986461069115419) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 8781713142954398154832) (lf 3490077) (lf 3490077))) (node (node (lf 119307280490633) (lf 1008889885857529880) (lf 119307280490633) (lf 119307280490633)) (node (lf 57730333745223) (lf 918834385179476022) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 8707908112678497615880) (lf 7315726437) (lf 7315726437)) (lf 3457359)) (node (node (lf 1368201) (lf 10469359644) (lf 1368201) (lf 1368201)) (node (lf 8707800064226900869260) (lf 139654889193596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930598604) (lf 101166210285606) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 878287699444989976))))))
set_option maxRecDepth 524288 in
private def p25191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a60d3811a8ccb19a42ac8664a0e300ac248506b808a41aa837c1cf0b7607c2836c5bd0c3941ae1da83528b6f0cbc2db845d06bd41a618e90678a5a071a832c7bf0ba9413613d824f1ffe413212fc25f0231418e3d4871ea0c315fc2ea4f8d8b8a3e3433d447788ee11ce23984e8a0bf180482ec5710ca51246196858d08960d1a247c48f09ae12427dcc06b1f71416e2268346a02b168480a4f5d866a3d72001c04d025a000c03b505985064132232c5b708ca0d7a82bd03f00a21efc82ac07705331ea43744297852e0b4c14c5003839a400a826c1cf2099414e23d836aa0a3001c0a8504f839e07bc8138076a09b16bc02b81f086cb0cdc1b247c7839e03940af827b03e204b438e86f38f8e1bca139c06506d109be13982cb04dd412e291854ca09304e4295848ca08f11e41b24dd18762165c2ed4b538cc62d4c17b8a9c8cc70bb417382e91549055e0ab8dcd02d638320abc16902de37420a9c1570026054a32ec7dd0faa198a32bc3090a2a3fda304c65d0ac6195a05ac019016a3d9a302c6090ac21812822c2d105921afc35d50438fd21c9e3e78726a083153429286c10aa540fe2d685d4a07b084c116503b8b4a079281ac22d0fc71f8c3f2872c83930b3c1648527039107de18c81f69ea708b43408f528f831d4c3e04725a06a1c9281cc59d1f2d07760e6802f043a077281bc6870d0a1b0a321cf7b05c6190c11f46798c76196233ac6750ad619e281ac7e50fe53dd60cb8f7509d140ce0eb90318b9a07da2aac3350a020d522a9c555099a154a817c7fb0ea30b1c3b08750a05b0a1c3a0c7f50fb61d020d8c19503611f7e293854c8fa71f7c3e9502b84fa07c2814c32f00b60d7a813cf5b0dc540960798473088d408e03a87118e2240863ef86e4a03f3d6c3dd501d80ea406e3b387dd0dc5406622990178fce1e363ed878c9e9319fc7a45015866a0edc01d8352a02715ec344864109d140461838322a01f0bb43474345865a0d12806c7dd0ecd402e0e681dc8d1f19fc34750098cfe0bcc34750078b7a176a31ec6890c7940161968583070e0d1231ec63d09d1400e12585850066077a800c583071617527ffc2a70e321f743a14ffd81d604527fdc3cb09de0f8a7fcc52d063a1aea7b0c3191ec13fde7f585369feb1a1c294866f0d713fce0c7830f024606f27f8c18f062603240df4fd5860e3f527f7c2f70bf21a4a7f6c5391fd70c9c1f5c7b10f661d720e3c197038d0f961f284bb07d53fa6276849f0a653f9e27d85f11e913f9623587078db21c1a7f1c18d0a6e113c0d046a18a0e1a8208ec6850d3e1a8431d859b0af5045e08b800b02391b46022834e8d9f001436886ce86db01a41b64fe18a721ab47efcf3d0f551bd63ed86f486db0cdc24385cb06d93f762cb834c9fb716140ee419b866e066a7ecc23705253f5e02281189fab0bb419342638b42011c13181e48e8b3f1c3a24fd385fa07927e8c7dd0f753f3e1748f388d7b1a1c35e47478f8e1d1a7e2c3371f893f361d08fc29f973f2c2ea4c2d985e30b42744fcb9f8e1ef27e4c5a5008e0d427e3c7df0e213f1623d83a506cd3f0e2e08fbe833711ec1d2836a8143066c0504fc1866e0d9a7dfc33706d13ee619b8fb89f6700640ac47039f661c0a7abc6db0e111dfe7ab877e9f7b1de43f04fbb8d0e07dc2e485cd0d793ee62e783689f6f075c0fb4fb5886a15327d9c7f10f553ec619b836c9f5f3e8429c4fad866e173c1b647d783ae173c0fb47c58e461de63f887788ddf1f1c377473b8fae1f1236fc6df0e753eae28182fd1f531a143504fa78fbe1d8a3c9c7f10f253e9637c87ac8db71b6c3bf4fa38fca1c927d0cf450f593e7e3c987f10fc11e6e3d9879a8db31b643cb4f99832a142c7cc4f9d8baa3e6e3b187df0f793e6617f81b09f2f17843004f958fde18b239cc7390fb61f9a7c9c5bf0bb53e462ca86550ad6176a7c7c55f0ce53e362b8861a9f17157c2b0861a9f131b743f54f878b8a19ca7c2c62f0fdf1fbc3f887c89f073db42f987e91f0318b43e6c6db0f993db617a8f6c9eff3cf43f04f7d8d02147430786a69ef707640ed82e29e731a043078f389ec719fc7b14f798eae1be63f286f89eef1b841914ac385da0ba45614f7581e6071a39bc7e50e6d3dce19c833b09d13dc621f846a9e8f3d1c3184f6f8be6088a7b6c4ff0be61a4a7b5c18d09fe0682370cf450ead1b5e33f82f70be618b43e487cb0dc21b5c3bc87e30d2612dc79d4f6985f604340d74f67836206b417d81189ecb0ab40c44f6389fe1a427b0c197026e071a7afc5950bb53d762d083529eb71f7438c4db7819236da310c6ff0565187e30f85690c4136de3098db69eb31fec3dbc3230ebf1b7c3af47338dbe1cca366c6cd0f6e15727a9cf530d593d5e3e787f681030ab4040813b03113d561168f538fee1cbe3e7872e9ea32df414f8b588e571fc43954f4f81d600827a6c19703913d2e0f082109e9318b43498f478f963d163f287e29e871d547a0c7f10e053cfe3fc870b8f661c2a79ec7f10fdd3cee25d841c9e730c2c28e86ad1e6f0c9c37fc7ef0fe21d5236ec6dd0dfd3cd6216832b8a2214e2194c5710ad2065c0e38139026e19da0d7c195035d0ace19582b306513cce0c684f305d60682798c18f0a2a0c240de4f2f8126062a29ec6130c5d14ee29e84b70a753cb615183050651) (q (ReplayFast.packedGroup 6 0x18fe31f823e8cd300f4334510d8f2a119a885c041069d442601381691edd441e2d2804706a944162f481d8a20700ac03b51018ae2158432c50ff804a01d287ec025009601d212ec0eb04ba046287dc47b073e3f9a87cc04706a511d63df829900e911be23a846f09d1040e08181dea0cb0a6483250f782de01e287ac15d00ed1f062cb83b10f8143ce0228f5c8f8301043e050f180d63f32875c24d21d543be0348fc2a1db16441a243a78b820e9a875c58f03bd423e2c8908ea1d308dc14a4745804a01c2377c745054d040e37781028ddb16d40f746cb8b6a013c1138075204e07ba1d3c3a704e502be36586ed015d439e01a824b03bd439602b827b2131438e3c6879e8e2b1c543de50e1826603d286fc4d70a991aa681786a8a1bb16bc86dd0030b0a3f2a86cc03703bd1c567e381de8ddf1bbc38a50d7821a435617d8509035d1cfe2d781ee850f1b4c39f8286880b013c84943ff87fe1344202412b81ca057c09547db80b21f6a869c2e30bca025a868c5370e9e1eb2867c0eb1fad433611b8268a19715a42ff4097812e0762802c3d92009432618d82e2a18f1be479950c5859a06c2145c28b02a941fe02b907ea187171c7d850c1863a42fe2968f4ca17b160c2ea50bb84ea07c2840c031210116362c68346a173049c1af50b7847203d2845c5bf211542d628083fd216713642a650b18a4e0712855c52d0395428e1e980a0a11f0f6c1a250858b8e0daa840c3db200941e62ce8350a0af0b24149504f816200827ffc5271e993fee28282fb03613fbe28281ac9fcf173c1b54fe38b820daa7edc0c30d9d3eee2798fe281e73dcc0794f83809e413a7b7c38320ad3db633f8fe69ecf06547b347f18cfe3e0a3f2c5af21451f760278ffe8f9f075c7dd47c385ee3dba3e0c33521551ee61bf87c08f6709f483c47b1809e423a3d4c05b2101119619784648f4f016c84247a5839a3f6a3d1c67f1fdd1e862128ffa834306340d041b9831e06e20dfc18f037d1a5633f869483bf07340ef41a3831a068a0d2c18d0349067e0c6819e8383063c0e041bd831e06f20ddc18f037507b60e781ec86bf0cbc1af41ef839e07ba354c6810d511abe34086ae8d571a0435546a78d021a9a3b0c67f1ed91a4633f86908d2719fc34946ad8d021ab2386c7610e191c063b087008f0b1ecc3c247818f661ec23bac7b30f011d4e3d987748dd71d4c375474d8f521d3236ac7a90da91da63d487688bbf1f3c2ef47738f9e1dca3a7c7e50e9d1b4e3f286d28edf1f943b747878fe21e1a39ec7f10e7911063ee84408d971f7436545df8f86177a2aec7b90ab9132e3d384ca8f3f1e8c26547878f3e132a3c2c7a509951d3e3d084ca88831e14220474d8f0e1102163c74f058d1d2e3a682c68da71d2c16340058da60012365c6cb00091b5636a8004a0bf1a5c2cd905ea15f15c430050ad8b8e0d9283dc5050fbd41be02d906ea08b0e0483d4273866e09ca0fbc1d703ed40ee0ea903a83bb162c0ee5025867640927f8c52520891a8634286a09fbb147c7f846d1866a1b42131c1d504c53f160348fc49fa707547e94645866a3f720cdc069033503d60cc80f4842f1a2432241d983b2085a35bc6870d6d1ae634386b88d771a1c35d43d586720f520d5c195035506b60ca81ac836706540d941e583aa07921a7c335069d0d5619a83548d3f1a1434f469d8d0a1a721b5c33706d508fe0ed823e888f0cec22341c5832e07120e5c1970395070e0cb81c28d471a143514f6385f23d8a1a8c33506a10d3619a834ca123172c848507d83b241f27fac31b1fe93fe63438ff88faf01ac3eb4fc9866a3f22855c3f506a10b6e16d82d5052542a60978020a14b0e2c85241f18b5e073c80f81f0a14f0964171425f81d6097a3b3c4cb058e1d9c3d2505b8716416a1b3c33708b60d9a02fc05f1fa3171c7df47198b5a1c647e8903ea0c7167483147678f661d3a390c7530e411c660e7832f0e321d9c0f8835f04ea116c0aa50a5806a40047cd905a9fc3144c7f0479789961e5c23550a3a056407e80f85d4816b142405a50a18ece1f743718072a08f172c823509f8f5a1e2e3f2878aa0b70cb42c1905a890b013c2ea84852125425e7bc83208fb70cbc3ed46e9a12e1c6231ec7bf0f521ba403c40f38c7a13a407984469f5b01ac7d6509d839e089c0f74347865a0d1a84dc5810ba942660e781f0a0ff073c2d7907ea0fb179483e50978fba1b8c03c50958b8a41ca818c06703ae0a3c8185093804e05ac03b47db88be0d7a3cbc7970fb61e8a3e0c581207d12163e086ea88ff121423f43ab80d20eaa848c33700d2121c1b547c780ae1f1a1b4c5c1066e017c1b45079809e16e483c508f82d2093c7ffc27d1ffe40aa846c019019d41ae2cb906a8e931fc43a482c6a11718ec33850898b2601ea843c5710c39421613d906ea0f340ac319866720f21c822dbc05b0b6d0d4e19a8352a107158430e46f18fba1bc283fc27b03e1418e19a804120fd16de2db90632057073c815505388b619d21d5c5c1066e0eac8295081865e0a0c232906f20c7418c3b4507f87f20d4223fc47f09d141f604d8216a0f701442db50798ea61f623eac7dd0fa941de0e7804f205716e4815407b8bc2180a03cc079000201ea83ac32d00560d1a839c5e10c3941ae19a906aa0bb41742ff50218df21c123b1d0210ec5) (ReplayFast.packedGroup 6 0x493a076c25901d90ee62d083b8a077142c8f14fe780d63f9a023c047207549ae18b8f411e7a49aa939d17d1fbe3cd2935c52124d606f432f811f091949c6277926f886614e2908c4fd242149b627e83251ef24842935c3170d5549a627b80fd05f20682897c519225d499e292831b0d7147b61a6850923d949962898536a4c7048c79852618d923fe292fc50f09e614da7f2cfe50379497628d81250379496e29b8fdf0d5549661859158a4af14b418e86b889970f2c27a84caa4ab13fc0d15253808a45da928c509036142ae18e90aa858f0c141098321058e09dc114524f807e0792926c02b0b063dbc2d68583207e00ac3de87bb1f4e40341a3849b244907de0fb81c68833145c21f841908d118fe01485851edd03b6076863e8e7f013c39f43b9808a0d521b4c3b906d1492e01b8591068d49262e3861aa0bb166c82e524784a6077a914c59d24514916102826ca48709ec0f8524180c2033a91fcc5f18ea0dcc6335221806e164480550e78762488282ad0e702d2415438b50e78b22439a378c70f0de204b291ec583068948ee1ce9220a4730e7491c4faf9f5e1a4a91cc3f31f910a6e337829aa46f172483952358b26180a919c5c50c39040e2c78253020548b62d0922ca047408c805523181461084070522f80c6033a66cc4ff05f21a4a616cf430649139e273840f08163362613c75706413096393875a89cf139c26e84d509c6309c6168409184948762e39072a037059422f901a8077167401d83b3243931ee63d8c5ea3cb03fc8f2506d8bc241b2916c3af0699450e2c991430c0548160219204a08b014480e9044a4571b9403852278b3a489a914c3af07e60d32913c3f300f54896028835ea4470cd419b83c2a443167490e50a1a142119290fc5ab0ba948761f98350a43705bc03b47118e22077290cc3a51fa131ee633837518f5485e2de8dd0a42b14548f5521386120c920ddc1250375484605681a2a41f1a2c2f384e8a41b13cc8a2520b9f3200f48e052098286052401052078a261a040c684f30e9d481613391dca4070cd419c83faa40313bc89f46518c9e19442bd51ff863214ac0a581c6a3fb15ac2af8658a3f70f1c1df85c11f6147e618c8137038547de29581390389106620c91f58db61e628f9c52b0272071a8f8c3150c323d4a8f7c319028e070a8f6c5a121e60d4c05e81b2a3d706fc8f4c7030a6d479e75d8d6d06ee3b628bac67f22e9479627b86490d2a405c8f051e385fe1a7a8f0c43f0936115a8cdc50b2335470628591c0a3bf0ba48cf51dd8b4607928e4c50b239146be17d91ae8f4713bc8ab87a2a3b7028c07051d9887e1e1a8bad1750d2546362f9918ca3af0f2c3c351d5a2ea460a8e9c13d031147462fa91cf884e46328e6c5051ed1472e3fa86aaa39304348e051c781763e628e1c2e92385471628185250d7e15428e1c3230eaa3cf48b351c185fe06ba1fbc2ff1f320fdc35051bf817606b28dec523094e15327aac6191eaa1aba8ddc64904a946e610985f5015a088a8c5c213019208b23f3d18b0fcd46de30891b5862e148435651b38a4a153a8d8c08d01c146be08681aaa35b10cc7ca51ab81921cce1168733083946a617a912b0c921c043f6919ca10f166c8438602a34f13ec3494fdb84263f6a320c641088d1d063a086ae8e471d243918220a34b08b48d1c70b0e610f9e1f384c10a6546862d1859f0d45467e1098222a33b17e427d8694a3370bfc7d4519989f61e8a8cbc6490e71465607b8454a32702348c8c2af0315463e2cd807aa31b0c2c307851d1f29462e3c68456a3131b542ae518786161aaa8b3c51d22cd461621c9124a3070bcc3248690a30301a40c4517f887214042a6517d8a3e0c5c8b3517b89b210028bcc3fd22ef16741a951758f0a1faa8b9c32322e31b84349516f8a061a7a893d12707c145b61e583e0a2d7149435f854e8e730bcc39c8690a2d33cf435651678c1e1ab28b2c51f019207028b1c10d04d945863e6862ea2bf148c253854ea2bb0f2c20e515ba16610028acc6111f29455e3f591558f0214ca7cacf950d59454e7ab841ca2a3149c7b0514f8e5e08aa89ac6810cc208c489a514d9e7e06fa8a5c5cb06c945263bf8416a28f1864356514581f606828a1c5690bb51ce639c8254a2831ab43bf841ca27f0f2c1f3513d8f361aba89dc7530ff144e63c287f8a26f1e342295135a05e1aba899c3591de544c628e83590cc2126421f8466a25f1984355512d84621d22895c2ef09ea02b408081a48e671ccc3c151298ee61bf23cdc79b0ff1449e3a987eaa24b0f542744def8a0a06c268fc0691f8134766f78d1f00b6016468e4d1f9bde34f402b8d1e9bdf013402780511bdd406e02783810b7601dc80d835ea24743ac12686ee8e231c4403c5121899e03ca0d4c03d023606540d484e89e9f01847a7511f8b7607ba88ec0ed047d4236030908d02b144662c280290dca1b8c7e38f5b0f4a077c39f82ef0426446288dc04f00e944662d7804f0e7e4264118830d222f1b4c396822ca22b149435c509380ca3f4282dc02721261d8c82d458d88a21632889c5af0ba944462d790008cd300f4334811b1ef6413a872c45b06c9421e2b886589fb71d2439182228ab715ac84341ed8eaa0c9a095c6e30de23d6c37281cf21ca09ec072855b03da3f6c09550f98b4a43e2887c71103bd))) (q (q (ReplayFast.packedGroup 6 0x3b5e76b8ef7070635aa9b9c3b904d54dc66fb821d1c1d4dbe2ce834ca50f1674943423d863619ac11e49eb85d60ba417689eaa3d314548f481bca1931a1c11b90c8a6a34d444df8497136d4d4e9a98bb2a6db0ba41768888a6d73d047f9536985f6065494bcf7b252e0b8a9b3c7810a714d9637082b2a6c715ac2af8652a5b30bb496c8690a6c3256c2508a7ca4a302ec928535f8a2a0c24381c5390e0606fa882c2fb032a15c49419104a6bb2eac24f8b96a6b726942508baaa6b30c4c90a5357860e3f549818a42a6ab13c427784ed17ad4d4e24b8baaa3d7145418491eaa55709b49555351893a12845f3534f8a1e119a9a6c49d17654a160089284a697004c003811a844b0c4c0c78224a693146c09481c0a42346747bc9302a31f15dc2b286588bfb0c742fe4725a33e1c949004f7f815a17d4908473da076463c8cd4285a4023dfc8d342259e821cf43a481b9044a0a129a3c231266d41560159054a68b167c0f25343808e07942cf83fa8bfb065c3438f7b0bf94d0621f874ea67f03048fc40bd8a12042c05e4f599eb244ba99ec2ed053e41c4962c6e1202144d610991349ed70c44962421985de086412682431ed509561738254a67716bc2da862a817b02f40d64b0195e20a7c580533985da1a4a809c5cb20254cde10982ef0da54cd68e0920b02314cce7d186d3048e0882998c5f305ee3d1494c84bd0d254a6610982f70cfe3e8c3698243256d2b8e94c8bdf0bea2b8a94cc5f125314cbe15292910e9944b625b81a08e830c34896423d847a0a4a356c30b0d590a26188874105114cb61758f388e73192427b80ff0e714b1628c92c4a6570bcc8d35329a63a3e2483853279ef24c72127c2f90fe61fec12787b6a59b093c9665321858a08bc99053258c1e184c59f502d824e40b2965c31b2595072e18c81caa423467c37e9210a6034c0437d424f85f2093a991c09b05c544d618686110a3244d2990c29303ce08aa10fc2c50486087a98fcff924ae0ca4919502d86221984816912e9ed71d443f6868e849f1be47a28f6b049e3d8a8ddc10123754c7617884f90202068292ac30f24a94c6e37c81a0a633165432a53178616459a922c2e9044109c6922827084470ba41115315800e0452989c04504d14c46290831703792e365c68bb8a61f181472d530d86c20f12985c305064116662cc859504dd4c262b885690ced1a562f986948d5b3d6435653078f9a18aa821d0430d1d45368da83170a424532977c59f0c014b1633086aea51b15a43004147828e050401051058d124a3204dc09b22091a8696293028bfb141c35085fd25dd4c1622284e8a6070ba419353018dea05c2136c2690b4609b297fc31905254bf603481548d2b0bdc11190430d2949e611b9278a34b084c8d252fb82e203dc8e04f558a3a3d528c4d29505c507ae37e822283c3043c0f041e983d607a48c452d5846e4b5297cc3d921d94bde33b9280839714ac0a581caa5eb172c33951a58c26469296fc5bd25bd3f9628d8fe4a5e313e497851418a3a4502979c4f905d64bc607e81a0a5df1a1492b8ff90a5a171496151e181fa4782976c2f91ed54bae3078e5ea5d30dd46af52e7846e0a42972c6191e514b8e0e380611e994b863f08f3d225d4b7e2df86bc8d5309dc35452dd888e13a2722ce451c8e188c721425784ae0b8a354c30d04fa089435452db86de175296cd27b0fd94b5e28c92009ee3126c7b852d582960a52969c11f038d4b461838b3ca59f0c141518324937b47fc4de47cf8a5a0c743e752cd8eae3f52348c2ed0d214b2e33786bca5930bac17489e6a58f17b411152c5984a477a961cf73023907860f0826ea583030411451478a3a451a0bdc17b038d4afe1e5835908314af60ed9296a5773e248c1517b899a45ea95cc4eb1ed10f963a983e4a15304d485452b78be6084c11052b5a54e3daa85fc31d018242fa959cf4303794ac627f82f903423e247b146fd8e4e1bf2957c7750eb94ab62968f60a557194c13652a9821204440104b8d971a0a8c4e152a79ef20c9a952cf43064d4a8e1938f43037d4a86183830914951f3e3e78063217d420e2af9082a53f041c010529d838e3dd40aa42178476085a94dc7cd0eb5220643e88810af54a662f98acaa52f08e4010527fa2c21d6a8d2cfdd06264692336c66d24fd4a561e883d303b14a4e184830514b94a3e183928ea5233de4159528f860a2c02946c23b05c54a2e2b1855f0ced4a266168ff2a50f01041aa528580320552941c09b03b14a06296831d0d7949fe335857aa4fb0c240df527b8ebe0c9a93cc31905c549de39391dea4eb1c3426552558252146c0de51a78be2469a927c7530e5149363958754a48f0bec0d7412b80ae04aa8acc31522b1448626f91209fc31a047f0521f86ea493290dc04f243541161c09044a0b70e2c82d40b5801202d28f6c5a123d9480618a9146a3cb160490f51e38b1e491a273c42109cd458e17991e4a28b109490041bb8a3606ea847c2fb22c51d361789144880b0e5c202428b805e423a078c0f105151a0e199874c88830ccc22045df8d06177a826c15f2099467617a9210a25f0c44897518385f24952876c03721d9447e02d911ea0e313dc8c1458d871a41c201ac0350b1945ae17b919ca1f7140c8b5504780d243ea232c337208d016602c8464a0133ddc80442598b3e) (ReplayFast.packedGroup 6 0x2c8c32993c9040e306c2c090f900b60dbc1d787e51822307420485c518312c8e10393c918260dfc2db8c1d0b8a2c8a3b4d3c9040e1da46078c0b8b8e2c8e3398c188ed31ecc9e48c071646327c66b804f0afe188c66e85c50ed2337a591d3c90b4a0cd434584e505c2136c26981d52026171c5918d0b0c463962591d3c90b8e2c8c6818cab0afe013c3b4c7690fc92c8e311862719ca0e7487c47dd872e486a3d9c7b3041232d23d9c687180e32dc311861f19711ea63078b2288f3121c1b3c5cb0ce1000e16c82df052208240018cb508f232f43448687180e3e1c1b38cb68e3b16bc02787bb0f7e3d6c806829920de0d7c09386e888f3081c0018c0b1936013c6228209196a416438f8f5b05321eec23c836f071e43e46584479a3ca32ec9028c33004e43d21b3c623197101661ef834480070824103800308f201646528c49009e16e483b81630e3e0a6438e8ccb005601dc1b793c50fba09041b391dd03ca33dc2af90e50f650d9e003804318760d9c3e3471d841232940b1804704821f7202cc00300b2301c38e8623194d1c766038479009e41dc38f82990c46312c0b187dd0482011c3748ccc80b3000c23c85ab180e1ea46538c43195615fc60a85d50f76403402c871c982b0e0c38ec71d193d1ea660385ab009e40ac7ad87bb0f523134625906107061c746234c078d161a1497747a9809e40ac38f829902c601e40b1804f20561c7c14c86e906de0e0c9ec871d21f2333a38ec68b0d0e492223cc209040e30546048c0708f219cc60c85c7181e4f543d446738d161a1431192ef182d11e682c8f5b0f76081c34586890d0e07549e48c0d2786303c19b857b0b3e305c311861b1831000e10482df05b20a4410386890d0e000c23c92f5183911e619b868b09ca1a2417084db09a61a1c0ea8673194a310c657804d02c6172c80993c90cf6168c64e8479195a1ba4651871d0dc919ce02786730b9633e4628907f02c61c7c14c86e919a601e43b4c36f21f11ba61c791028ce7013c19b868b0d121a1c0ea93c90af615f42d186e90ed2313c33d84790ce5313e9218c508ce71a2426d868709c219cc24647698dd21a243438c4919f2332c67b81630cf600ac03b84790dca33c438ecfa70b191ba634486870dd233e4665867b071a11e467846e98d121a1c1cb838f19a6332423c867a8007082416f82d90522081c37493c900064f1438e8383071e330238ec20727aa303a001cd1d0d121a1c00186731839000e38e80030ed11c7634486870ce63142001c27b02c6000c3d3907f19a9000e34486870e3a1c7c3798299000601dc22d802b0cf6334a3b4c6890d0e4f3a374c2071a3a082416f82d905221a1c2d386e9194a30246218c9f195e0e0c3b486e3201a414c1af476982c60e0c03c46e9840e08243b485c519f230746288cdf070641fc0b186e88ed3081c68e820905be0b6414886870ba24f4413d8c07189219d462383830abe169c344868508b60d7c3b487bf2136194c62753d18b4e082410390990e3a1c7c37982990ed24f4422d93d719aa311c607816300060dbc1c793d9a1f233029ebc20706be0dbc9ea838321f24f129eac36f040e30541ba90f918194f4e23d8d1ea7a31a1c33a53cf8ce632ba9e6c5cb090e19ea9e5c55f0ce14f26345868903aa0cd42d2857aa78f16b42d78c9ea78b3354665837718293ebe21985f11f5d4f0e2c18375207d089618482e704620c841128754a60303f498092f0a7830c1c19382b704593f863088fe0a77f0c2428a8feca34b03248d253bd85ee17cc7d74fbb8eae1d7437c8f450f023eec7b153bb81760ffa9dcc02900e940a62dd90289bb316cc366425384a63762953d2a71e654d9e9b39186a76f3f9c14845fb8bba17ea98ac0132629402617385f320114086976902103794ed63a6902124b94ece17685f322e24c0a9d8c5c106c9454e0649152a05f1a04109902f24011f9e83886490fcd4ebe17881a084770c5411d40b5832a02d29cac2eb27294d26187934883c30abc0f05147862a451a8f1c03323c54836178920ca75b00a46fc42c78e620b1a38cc05b0e3145d617691749f5f13c47d753ab86222bda9d4c4ed22d3144c8b4853686d711ec1b553a786160c1c1828b06a74b35541c38d78a72b0bd49ca53a38b9619ea943c011000e02fa870c10721c13a56184925c86d701a41b54d4587f24a1a6a1cd4306ea3512747ce8f06ee3a529c5cead27154e861758feca71735549c58d78a73f0bf43515367a6ce1fe28b4d1690f554e7616982c904d54e6e1f582b29b230f7c6c853998a161a8a9cbc30b1fc14e5617c8abc9d730e3c75c5279832e49e29c9d2a9035d4e4619d85770ada19cc249538f85d6068a756cead1d8a0ddc772538d9d5a35549c5c3751ac13ab61c1838f1d594e2627784ed1739246627884ed1231438622290e09f933f241a686d10b4209ba9c3c4f109da2eb29c2c66117654e0e7a19302a7030bac17489e8934326844cf849d174d2686250849713414dfe53e8497150149b627784ed11e5496e17a926c8b9b2fdc24b8bf08477144c92d423984720b7c11d92dc83ef173481881f6817302e4010537d846e0c6c14850e184724382865c55f21954dee1848326a6f30bac32b5377a5020c7484881c6944b13c427984ed14494dd65d18abb233a2852471c8e3093e243a94fc03d253d)) (q (ReplayFast.packedGroup 6 0x1f7422f85410a8e13a222fc3370ce6117a3eec3390676150c2a484e88f7316dc19b8e350f720dcc2e88e4c8b6f16dc19b833518c6389c70c8c5f06f219f470e445188a20cd419b8e1906561f743398e1f070634a406f8e1a88a30cac3ee867308a20dd41bb8d3101be38e2228c32b066e1f743398e2d0716249c29d87ad08a2244a3eec32b0fba1f9619b83350fca38641bd8e1e8fcb0dc41c38e2c8fbb19cc19547b9866e0cd471383711c6919ce1b7856d0aca176a31ec38f25d1113633992ec889713fc8938cd886570cac493844d0896174631e8c6d18e219f4720444b889a239c21d8e370f72067400f800f11ce0cdc19a843b077e023c08a85d1089a005c225880b0a9a1f7c6e7852302c205446f247b98ba211343dc844b12251ee671b85491c990cae22684ff06561ee447d88e7066a1eb437c8f452306336405185ed086e0ffa3dcc5d10f721eb437c8f4523060f7c66c47b9889a13fc19545d1889a0cd470d844d0b6e249c473843711f60be427f8faf234e17c426091268b6f17442db83350a8615246318c5f1ee5174619a8e1a889b239c22685d08cfb151c2a08f728ba3244c38c85d10cfa125417c84ff124e247c255843f102a4bc407e87978df61e3422a467d894a249a2e8c4250f2e108433e444d91ce1c6422684210f72174448584ff0fba1eb433ecf4519b20cd437c867d23051f7624a87b28ba310842e888f28f73113447384510f2f1eb43cb8719092a13fc49387b38a2214da3cbc4210ba223ea3b4c30b06491c662108335066e1a2e04883be8ba314042e8468987ba388233ec0a30bda0ffc47d467b884a23ea226c3db07b21132339cf8919b1114637c8f4525da11447b1465b8d0e14947b9463d8a9632542a5853f0a8a32647b945d186720cd490183fd0bda028c226d2bb19b1112e225844d256116de19a8e2684e30e3c2c182708b4b157c2b486028b47012c1ca80748b1b3d6c80690b92131162602880292045136e02690a088c30bdc2f984f10d2501662c4805888bf136c7218e3706f638aa22ec45d1bc61184719445d88be11746f544db89b638e41bf8e2889b70e441bc8e2c892300dc1a344798f5a3cd2208c6850d0e1b021b3c4911f3640021a2c5f105c317cc56642df88a2244a02cc03100b10b46208878684e31ef43dd87bf1f4e403414c85ad005641d40c89225068a10fc28b83cb09ea1e5a133c051004e05a403b425d805601d20c9c06b2431064602681630dd1016e0159004800707e41028002808f010c12e40358b060e3c83a40038006082434286870d8233f2012cf51172d000e3d98003040e009401a8c09181a160c0238c0f00b60154601836d183a09f40c8911306de19cc8498c188323081c60e85af0d121a143dd87d50322116c23d8667182618cc8528c1b180a168c133419180d2081c6058fb080b7081c0238c0f0b5e1a24343805b0f763d6c8159099183a09d49e6405b840e011c60780690b064444609847b00b630743f2836f0ce6421460c405b8d121a1c1b34047840e4f0c2c1837500b61f9460e85af0d0e1eec7ad900d21320d7c13a845b1f1a306420a84091806035c6084035804a1ecc001811f0cfa00d419785ad00a20e0c631802b0b06487c9e187bd0f761efc7d38f5b201a41d41a2835f09ea10fc1e58517008e1e7c36c846b20ee3152023c191032630040e786d4806b00943d9800303aa00d464e8cc1009e011c83b8f5b0f7609c41ca8397198a3f1466442718b5e41846038ccc808f3304344868719a6011c24385cb212215f433d836f217500d63d980030b060e3c2d282df006a3e9c3de85d522264f1c1b68cae806b000c3d985a505be0e3c2c1803505321efc8898478806b000c3d985a505be0e3c170827105a232b401a8c3085a30e3c2c186890d0e013c0f886e904ea05a41688c3508fa4e8a170c58300560e3c00187b30b4a0b7c0ea804301d611e402787dd03e21ba413a815b0232078c635868b09ca0b8426d84d3066e4bf4809847b19e911e63448687193e11e465742df871e160c16c82df0cbe16ac14985d50f7a1eec7d38f5b20ee327c65680690b1a00d46518c3108f6169e075817702a916962d18c1684cf099c32d4271995e30fc02781690dd1011e34584e505c2136c2698cd319820cdc80940258f661da459180471866000c13880eb0b4a169c012857f0b02301c6824025804a0e0c8898f6f0f7e056c0b782990e3243f40308c2a8b4f1ecc59180470b6e169c0b78c788b6f4f24342857f0b02308c68283f92195169e3d987691646011c13885a5070618f488945a58706328c0b79205195a18f43dc42718b4a30c40138c0704e1169616883832792169c34385d10b4a0e0c0138c39186e16dc61f85c5081230f22e8c2d12792169c2e880dd183d17461c186870b4b3dbc7c1857f0c26187c6038d0285a305bc0b48c3884e3328c653816f0afe3dba023c769008e3054655840919420ebc87c404796461da49e485a500061a2434285d10b8a11f432982d105be30a41388046983f00940138c1e98530e0c9e485a701d605dc87c83af185e33a467784150b0230a40308718985f0e0c61787bb213610246834c2f9eb641bc2058275081205540308c2e8ba31da41ab93c90ba61a1c30f85d09867169460bc6890d0a194a60ac6870c3d2c8e3b485a5040e1ecc34486851812) (ReplayFast.packedGroup 6 0x1f74900414f8a4a1ada00fcfa525e1003e00788e7003e249c1de856d001e15942ed8337066a217c3f28c7b0a8a14fc7b9401f8a6230a400788e6802f0bac3b4400f801e005c1de8c3f094a0cdc0a785d1003e1b04342867d01aa139a00fc3bd0a8e1afc00f414f802e0ef441485d0803f0cac32d4017801e249c06f842d187e0cdc71e8e2901aa21e2007c1fb104e005c0a78c550d0e007c00783350d661b2460282951c0e31647b98699022a384c16f8dcc852b236c49386c90d66301440a82a31072232427982eb0cde306c3d987ad0df24bc4489414f802e07ec1b7856d0aee19c422d86c7187e0cdc19a8e5f1c4e38d469c85b30056014480e9224802f0a5441381fb029e005c19b833506be0eec19c83c287770eec61e8e4c852b209c0fd814f0d8e005e4938c3f003e005c940831b0d7a14a460d815121d20a542588e0c852b205446d82a51171053e0fd8827187e007c00b82951cca34dc70a86c72502053c6f584db02c620344048802852b30fc19b801f002e0cec14a814f02aa14ac940833909110d7e3638c5e867307ec1b78c3f066e0cd43638e5f1c4e38d469c802b06bd0a560fd8927104e0a5419c86c7084230fc9408511102a136c60d853b0f563d0445d885889b70cdc19d8c0e867337b469c8c011c2d0a560fd882706de310c19b83351c52386c6968de51c1600ac0b184da83f7209c2b6801f002e15dc1de843b094a2074342861b238a054433881fb0cfa0b7416b8295189507ee21d881d066e0cd41e088270ae607ec19c9235233507ee281856d0aee0ef425291c50ce2007c00b861b02a20cdc19a83c106de003c08a88c30d3e463c60a8901052e08dc0fd8268982b30fc19b8c1491f7102471f48c38ada15dc3388565066e003c19a82cb05923f4c14a89011c66389469b8dfd1c2a37540289054903b10ec1de84a518be0ef42a388fb0657007c00b8197032a054419585b7103a230c6204c6386361aea62fc8291c810d7e02885b300ea1b8c806835f08b612c2413c82718ab30fc19b8e5f1c6a1024720841501ae36ea413c337066a209c493843b041a0f02413cc550a621b2424a829d066e0cd410683c1084210dc29d87ad0f6a1be43af80dd05663e644134c55841a488a628c6c90d8e14b46024c4f8a26480240bc3151fc11ffe7028e5d044e36e2195c7ff0656205a339c4950ce5313617a92f0923f244c24b891e986b0c548174935926a22e4324891290f310546d84829987e0cdc4148e348c0f134c34285730aca180490185730d0a159430384d3186a21e46724c4b987e0cdc4808c159c7e38cc2048e5c9203232449d8661123d23be27b843f01fe1f9a470c42508522382467c4cd09250f6e477920c87b30f6c1ec8d9686730ce419a8c14911b0c249814871853a43a2413c82710e24674467487990f222342fa8900989307941084c479c36364471d485f866e0cd463e8c6306ea31aa40ec85f1039311617a8f7e90c3144c28a886081270cdc19a8092982b142460a4c43885a249a049c093077d30fe2b9856d0c3930f619b83351cca34e47138e350056411261dc2eb064d30e61768ff6986f3a547a19212924712747fb48c3824a248a3f2c7e5066e0cd470d8e2906ea38e245dcff311860c2445d4c3586720cd421083fb0cf5230e7f9925d118512e625c8fe4901304a44044c3389e60bac9df4c3189e20bb49df440381763e64201482f89e613b4417485f8656217a617c3831aa530ae1ac841698530dbc25a845e98470fac19248a590b23f744524c1f832a14247b94c1d86264ed260dc815093a247a3dcc5730ada14b418e8f61038e18743dc4c19866e14ac09c91ff272130266048e8f1a91305e11f9322982b02ec1fe4c13884e44fa201c5730aca0ce419a8509017618042014c118a3e063c21f92751d2906ce17f81b2981f14a42494c0d863a47ca605c509237d30266a18383071e3a2a603c2f31eee41c2602c685032a142c7b94c0385da4b3a479c511084a1e8a477cfa50a75202e18a91688fbb3f7c299468b8e02132a1dec3bd0ada159419b83350d16176a30dc5030d0a0ce419d861a8d1710ec345461b832e300a1dec337066a186c21d83bc8c37117c2b9856d180a1a1428190fb11de186c307880b1cbe32143ee480b88be23bc30785730ada186c3ef854d09ba23cc4058e3c980b117c2db88ea90f317c42f988788ce7239c22fc67308bd300e29384e88ce7037c3394c0182c609fc404482da13e1152339c335066e20b43398b239d5a0e041cb838d1d5d242e1b9837f1aad20b619a833706de15b42b2882d271a176c6bc482d8aca15b41b7833712160dcc416490b8aca15b41b783351aaa0cdc6a8837f0bb6355a424c38b1ac520b61c585db1ac51ee62b6857702724bda2dbc32b0d1a15cc2b287b90b6e140428285ff105a17c42138e3a8b6f0cac34685b70f72212447dc65b0d8123ce32d88ef0ae615b419b861b0c1e38c2424ce41066e38d42db85730ada20e4282865b0c3620a62048e5e901723bc424840b081245323dcc43b08a20cac2db88290a0a196c47785730ada1ee43ee861b25d51ee621d8451065616dc41485050cb623bc2b9856d0c36183c64445b7832a20e2228c337066a16da195c337066a0cac22885b78b6e202c3dc923f18ce0dc42e8480b866e31ac1ba867318f91ee63dc83390676)))) (q (q (ReplayFast.packedGroup 6 0x35469b83950c4e196a651d0631cb1328623d8e4a993f188c72e4c9d8c52396264dc6271cb9326606c8d9a9913209c6ea4c85800e3f0263ec2ff273126862ca85930d3920560e281c3099a2052237c4e908de14fc25741558016001c0aa412d81ca09fc0af812c92170bdc9b28692901b0bac7fb416185d61d543ab8f410df23cc40b081a080af015c92147e7892e1f9a1ddc2e707751e0e1c0890a8c7b0e1c31e44d789ae1e0a1f7c9a11019011e0ba804681330fbc04c405f8752017a354c2ef2665086610e821883d3089c35441cf839e07a263dd2e3253931e634292c2858f1d741634c71809e446215ec2bd26411dc617791348d430c1c35042dd85f61dc211cc2dd047131b617c91ba843f0ad410f4c6b85ee4ada633c3151ea91e0e2719120883b14b49bb400fa0ce003c86042b7860e12dc25d841d0e661e0c15b927a9847308c29b4c5f90be1eaa08ec6bf023921969b6881f2392219262cc6191cbd31561b783831fa238d240fc2e905d6207a628c43b09561f7a625c5030aea159c35f85251f521f943014b5d8aea15bc5ae46218c4246da12ac29f04620952621c5111fd931063638e5e987f3f744284c3d85d64a9a61dc3ff07a930e62239124986f20846db8818985b13cc79a4c29885a30ca60fc2eb09fa068260dc757096e4c6a498c2130c2640d43b048a1906a24c444184ff27660c1c4504c1988722ea260ac4a50aa51ce611887389113065c4444c0f85d6425c979486585ce0ba44324c058d7e40ea487c4a1100523f627892d891131a1c18e8f7a8367142c0d9487591fa22242f8887491fb17cc2fa88fc916b24c445a8649121d05460eb8015003a076c0a892ff02a930068a386ff20212ea6280915a96bb18747fc4aa58aea006c29f9184953f1b4c61349a3886a154a4d0c1950d0a0bfc7bd46ef8496400c0b686ee92771b1c7d44935884e4572493c90b1aa1247e61681bc9187004400388c2923319fc27b874e92270f8c26284549203149c3f248eb860e4842473c359083d2386092849d23d1236e2fc88a4919f047c0dc48c99e863f72461c5270d3203340e248bb893a14da007c0cb001d22e628788028d4f127492f44078d02101c204874f0fe61a9a452c2ed22e20c9a443cf411e6121e635f886185fa1a7a42fcf411fb9047629285030d72047435d4859a2a63f7241cc505236520be21d855290530e2414547d5a1d618cc38787d50ccd0226292861e810702240418020904f025401e800e903b3d3440ac2c903612036281852705fe06bc6f7920b1ffe071c04a800e823b17147d485e102391d8e07d82a52522067a248c5910b661d8c248480980ca3f023a2c04b0e8911b61858519227a11b2401c4ed0a6d1f9e21f850f08d11f9628084390aa11ee6098813b01711ea60208d4506aa168435140998bc602641ea400f801e3d3a3b8c00f27251da600792bc8e33003c94b4715801e4da2359c00f253d1aae00792a8828f003c0a34699801e42a2336c00f0cd919f600792088ca3003c3284669801e19a208ec00f023915ee007857a8043003c010467b87124be2214c04d085119ce1978dd88ce316bc0278585005219c484c867300ee0a8438a91128ce7161483246718b5e161480f465b809e44642b640af805a0394057461b82ee11ec1cf84b28c0f05dc86745d1887e16de27b87e68b6700a402680768acb15943f04577853e4c2a2b9c5730be617c454f457396ba17d4552428b85161d8c87f456d809e4ee22b2cf3d228d136e99b87568823104464c44738c26183c59d44518c261ea2214c16300e1100e0778f75059206ba1f5c1970a0a41ec23981c687770a9461b40b9801e02cc05c433b801e02dc82740939342024a19bc00b20a10b7e74d8f011ade376c3d88e7c81272ea45d8849b1345003e00783bb124e0fac42c851501261d743c084510a6d024e46d83eb10b22234443400f87d621641dd8927123e0eec4938515092a0b7c00788db066e0cec294848b023e3cc47a087ab080619cc0498421105e14e2201c2df0a520eec4938687180a307c48c85390e32238216fc2df0ce615b42b284290cbe136c20188db12760c2c1dd8927001e0cdc19d891309da47a408f88cf1ed115b61dd892707d6218441785370f563d04452456591b624ec1dd892707d621848c387f90a5f1e04256c42d0a75117e8a38f3f1fb910a626d82df11b60eec49388e7122622e4276842905ce4efa201c2df0776239c256845e85bf0eec49384030776249c46d893b07d6218416f84210a721eac273cf3d262d136e1f5885885bf236c1dd892707d6003c04984950952136c16f91eb10b10b7e1dd86c7124e19ec16f44db92760eec49392650f6a1d7c1f584db0c0e14bc60f883889b7236c49d830b187511461dd8927080749b4201882e87770eec22888e687d7003c3dc893b09b60fac0078c191072249c41788db0616247c3d987b50ebe30ea26dc00f09b647241f5918f18a240ea26dc00f07d61ee460c800f0ada15942bb86710d86194c7328e63120224d411b82ab211d0fae1dd85b70c36114447543bb8776003a1dec78d0ee10eee25583bc85a31464340843f09da14cc3d58f3d0f261aac353846705820b421afc30b0a2613c461c433989e649941f58016866b431c3d6432b85ce0a9419242df987e0cdc77184151e0d0a56176865683f7) (q (ReplayFast.packedGroup 6 0x162c10e858880af011c729840b195a36e2023c04700ba3812023c03b06de009c2d7805700c61b943718fc7201a01ac03783af073a0fd41f98e4b1c66366c72c87db03ba37ac0238dfc80df015c65b8e3f00d601bc32d86291cb20fe4070406b80c60a643df803b06de009c1dc8e610b02444a031c03b06de018c2b68dfc80c7081402bc03b06de009c70a86711bfa075403580631b364814730858100ae37ac41380dd1b720dbc71f840b00f238cc0b7839f1c9501ae2d7803b06de009c14c87bf213648147304063809e0dbc87f405d80c638cc01d80b51cba07f470a806b1c960ebc02e40b580c638cc05a8e4b00d6117205ac03b075e23ea035c16f0c7e07e46fe406380760e7471f8c9b00760e7402ece3f246e327201dc027008a43cc730858100c600ec02e8d3721f237f401490eb1f8e1ef48bb8e590c46397405a903f1c6601ac7e840b5872e0e0c1ca8e4b1c66064c71f405d83fe00ee01390f31cc2018c2c08e0521f237f401d80570ce237ac69b817300b900ee013803b21f237f4702806321e6398405a8d37070600a471990eb0c361c3c6f58f5b20fd02d67028027007643e46fe804522ee3964031817f00ba37ac83f871b00e73f1c0ee8c9880bb01141a9856701d6017403980208077392c05a839706fe0e4469b8e331c7e00ec02f8c9f1cb102d6031802721e638142d78e6121361ef43df8fc7053202d469b820701b237f46cd802f21d502d687b8e4a80c7385465b8e1500c6098a039c0450da202d47fe40639c2a045401390f31cc216046458c8f0b5e082c69b8029009e018c725911303e21ef43dd87bf1f8e3d6c14c87a503be07bc03b824704a20c341098165050d018e1058d37009e16bc08a8027008a323464881810da245dc72c807300c60fd41f683f101de03ac6cd846f1bd607743888e330b1a1c3a08ac027191a32441058d37072e0e0c1ca8e4b1c6638fc0c080630da203bc1f683f108dd018e0228fd70da2045412d83f507e206c2013c0270909010606f88fa804f0dac719815d008238540b580631ca637541b783b71a6e009c0b4826705321efc84d8e611cca3dbc2bf905f1cb112162e380631ca6161424245c786d638cc0208e1502d6018c7298dd50b8e37f4801871705321bbc73090151a6e0e0c13346ef808238540318e531baa171c6fe90031f8e1ef41b58e3302ba442484d8d3706f6092a2e3c36b1c66010470a80631ca6375488482071a6d0dae0b5839f06d6121687c8dfc86d705ac1cf80411c2a018c7298dd5090a34dc80a8e6106d637ac82681ff1c090dae1b580df0b8e326c71f448582ba010470a80631ca61bbc70284850ce11bbe0b5839f1f7105760208e1502d6018c7298dd50b5a16bc7198e05073e07e48238fe703fe37f46f5845b1a6e1f5c801804d02ba039413a86f08083018c729840504c637541028dfd0dde082c69b80411cc2478c38b82990ad9010663880411b3608146fe86ef041634dc02790ff0dca3f1c0ee8e5920be3992638c2051bfa018c72986ef041634dc027816b1916323c6518d9b195e39842d08353073e0ebc7198e3f0812102c63890fe995f018c7298585195e3752651c2051bfa018c72986ef0b0a37546518e61195f3f2c8f14ca380c6394c0b585a106aa0d4c1fa839f1c7e38cc32d8cae8ddf08146fe8485041634da242c36f00c6394c0f3816b009e0e0c1ca8e331c7e121400380412432366c377870f1eb607bc06b87fe8ddf05ac0ee92291cb117f606e8d9a890b48ec72c80631ca6327c2e3861d0ac20d4a0b5c16b1c2a32dc0318e5302d638542028e4b194634dc1cb8dd50b0a17f42428e048bfb05ac22ec1fd1c2910162d7826383fa38120b5c16b1c66018c7298e4b194634dc1cb8dd504c637f433886ef1c0a09d43eb426380c6394c7258ca31a6e05ac71983971baa07e470285af080a0a643df909b20c2398472c92391c7e189c7328e5d0d2e40e20b5cdd51c96328c69b816b00c6394c1cb802706ae16b465a8e150316099c86d86e31ede37f47ad900d0afa16042bf92251cc2396422d845d04c607e4702906f223e09d430981531cba178481c861f0c061a5c2fe4cb580c6394c6ea8e4b194634dc65a8cb7840a37f265ac16b0c7d32c606a8e3f195f102c6dc4ca39c96081c6fe8ca300c6394c6ea81ff0416381486e8e14994b3ee47024ca380c6394c1c8824b81be38fa095c0df00e718a471f40638f8e37540318073049638fc6dc8027009608341008e151c0a3294038812b1bd60eac2058e3284971f041068d9b1c2a00b41078d37194a08241008dfd0496155a039c0730f8f083c69b40739c96018c6dc8dd500de012c013816b041a08241008e151bfa092c2ab8e3f072601cc20586e51c663f1c1d081df0b16328c07045579c0a36e402587c11b3601c437286e31f8e3d6c0ef81dd0aae39640f792270ffd018e3e380631c0a32ac65347c78f8e329e1048dfc8f8f37543e38ca1840238123e3c0d51a6e32bc71983a11fc6424c1d3845b1cba38fc2da820d1c2a329c3e38393194237aa657ccad01ae38fa656c0d51a6e0df4068856d0812366c3728e5d1f8e41b40ee8e589957035469b80290b2e001c03080651bd638cc80d8e4b076a0d4a653c0d51a6e00a40278ca500ee1b8c806845b20523f347194ca582de05a4725906b1ba9196e0608c8b191e) (ReplayFast.packedGroup 6 0xa6a00ec42d1fd900562ba856f0c3a046402c800d003a018c00a88071002006e216861301920adc9af4015801a215408c800d003a018c28a8015032a0bfc025801b1fe63d0c796401b90d246944494015802a006c067805b103e0c9c61b84f302c2195a031c8511136469443e401d8aea15bc30e8ff11895003602c81190aea15bc444806b003a003430e8ff0803b222417e82ff05ca1444216801d106a13cc7f6932f060e224200ec8070ffa0c1c2798fec801b0464444806b05fa0164006801d05fe044c17285750ade159c2bc8831101e220445782a50ec603ec159875d0f02222417f85750ade075430e80631ff2184c34d8ddf043a375a035c1190aea15bc30e8ff900b21b24006801d11424304282812a80b30464035805902a2016408c806b02ca2144494830905da0c9c3aa8f41187e226a0b2c05900b6219419387570eba3d143c0816502d23cd4276891482d310b4618416590b6118441f41638eba1e0479a406382ca208202cc11902c605a408c806b00b221940b540598aea15bc00680150036023405f861d019e01640708c3700c61084619884a82d715d42b780150036023430e805b019e30dc19387550eae1d747a086f90f0205940b581a3014603842108437187e238c29d416b89e613e448341698aea159c2bc91c9238e19643018c7c82cb30b444d406b8d0e00742bc806b0d7e140c8e290fb192a129c2238aa480d715d42b385791142473432a8601116a01ac43a8e5680d7159c00684390176306460593bb00d60d4a0b1c5750ade15e48348c0d026e187497b415d885a13c47a441518d922d72095c0d11ecd046649b88d702320ba444141199e72235a08ac2d709ba1aea03bc3d91b1d01ce6cf8ea307ba3aa2035c00d003a12ac08c406389de018c40f805b08664efc41f92111031018e411886d188a225202fcc4707b21a2202dc3070612210a02cc5750ade159c2bc88d3110223d444d88eb1061015e2f98f4880971a1c18d8f7a808f13c48ab907080834094274403b8a0e1a8a01ac4a52095009e01d8e53004e389401a838f1a6e0e1c1254035804e389401d8e530b06010469b802b006a38fc0258e15008e1b9414c8fa71f8e1f4c3df923d00b642041eb8e591b363994302868d0d2e3984875909b1bfa1564325824104b1011e01d80270082011c01a83c7078238fc7128d370056394c2d18db900ca01640278e050b9e015a02cc03b008e009c020803507820f1c69b804b1c2a389472981911bd611ec0158e3f0b4636e403b90ff02b605a46cd81511911012e01380411c4a34dc015807308ea00ec01380631c4a42f47294035804e389401d8e530b06012c71985ad1f3a010469b804b1c66009c712802b0076394c90f85ad0b06322c6478035247a13d42ea87bb04e20f2c8068e15244a10fc28b879f0db211ac38e82628097009c71280411a6e00ac023803b1ca60e9472580590b5e16a42028e051cba385491b816f03f239646fe80d71b72012c37486e51f4e3f1c91e85f52441016602c8047074a392c01d8e53004e38940208d3700560d9c730858320ca010469b803b1ca6009c712804b20b6375487e86e91b36056c0b78165007a385412f8dea80af01347d8847b1bd5010601d8e5300d6092c1038dfd008239740ff8e050076394c2d780271c4a00dc023805f1cc20d9c72583ad00ad017e2cd8e650d2e3e5a020c03b1ca6011c3138e3f0752010471940478256009c712805f1a6e00ac01d8e530f7e0a6408a8d9b02ba38fc2d1804682bb17f408ac0271c4a017c69b802b0f7e0a6408a8e3321fa36e413985cf2236381208ac0271c4a017c69b803b1ca6487c9e181151c9504ae0138e250076394c2c1903f0baa38cc01d8e530b5e329208ac5ad00a21eec3df900d05324894374845b02b612ca077c69720b901ce027826280c700ec2028e5280bf017c0318e3280bf017c652406b8256396202fc05f040e37f202fc03b1ca6017c3de80ee80bf018c71980271c4a00dc01d8e531f4e48f41eb81150f763d6c0398e590b4a017c71f90811931017e0f3805f04e636e402a806a822b00ec72980ef804e38942c19112816b15c4301406381be32c201dc03b0f8d01763b286eb0ad9016606b8db8808f03446dc403b80ba329c1008e05009e009c712802b1916323c2c8803b008e1b943718fa71f8e3d6c80690ed249648840ef90eb09ea090c12480631c7e01641d38e33223e41bc814821304f201be21f851707961d9a02cce610b2a009c71290ed07ae3d6c100806b00f6396402c85fc80d7381472e87ff0dd9018e0138e2521da0f5c1008e05009e00ac145867b1b36396484480d11cba1b2c6dc40478402381402780271c4a097401dc2011c0a009c712802b06de0ddc1c68e331c9617041d58deb1ebe058c13d91231cc1009e01d8e53004e1f1a01dc0271a6e00ec1d98e3f008e015e719840b01aa36e2023c0271a6e0da41d1803b1ca5009e0138dfd008e08247294027804e011c729906b1c96015c71983a121e238148778deb02ca018c6558fc280c7009c0238e5300ae38cc87883a121e6398401480631c7e155c106824d1c29018e01380471ca6015c71990f11c0a013c1d090f31cc200a48358e4b072601dc3728fc721d601761068e1480af011c7298ca1004e011c729906b1c960e0402280571c7e1f048738d9b1cb2))) (q (q (ReplayFast.packedGroup 6 0xeae1d3849507f10e9e1ce8939023a23e421c91c5126612541998c0b24a203dc17d88b70b6e24421cec28b073a2392095c0bd02550e8e09492550e0e11a21cec42b0a3a0cbc19883a284e7122c2e5827287370cb419990710c924062138c27122190e66352827507d90e1e1a6936f0b421a720f6d0e308a9047608e81ed06120e1a0f6c427056e24cc0f6893905fe1a14282819505160cb41978c050d7e0a1c8f6919b1d6e48740a785cb0c7619dc007847e856f0cb419883dc83db0a2c15b839911da07b421091c4873310c40f6436b8a3609ec3838e94856f047441b893309fa17c420141ed823a147c08e883709fa06d41eb82b70612063c199833106d6152c637878703d90dae41b811d05d613f4184818f06660cc464b836a853717c427d88a4823b0e6442b811d07360a6c41e830b070d0a6e35f8ff924ae171414d861c87370e647cc80a310ae0fbc18e830305160cb41c388ed1152223c21885f505d2467c1f28728870f0cbc19884270a3a0e1c8b3439992660cb419885f109f60bb48d387e90ee6109c1f0429b9ff2179c2b8831d20d21a1c92b8527032e140c87d920f1eea11f4223411d823a0bac79c8938833732141a7411d884e0bac27e832d06620a6c08e82c906060c7442e85030d7e3ea41d38326823b0a6c1ce84950a4a13f4145832d065e0cc41d586bf023a066c35d82fd07e21dac3bb83e3015a2104439839b07324b8c62a43f185d61d7c380919d10d615dc433429b865a0cc414d419b873a215c292831b0d7e1aec35c85c5065e47140e3819b1c690eae17583aa873b0e741f8831b0896149417590fb075721741d58307114d112e196833108950fc614588bd21f6232c2f883f0873b0cb4198839d089717c4213844a873b0c14175839d0a4a0c7487d83ab85160cbc19888e908623d3445380c10c260c9c957841a873b43ec42e42b7856e23e41d5883b073a43ec41e43ab926643ec28f83aa874f1d5c2f683a683db0bac0f643ab87561a0449c43ab89fa0bac184818f06660cc41b542b785160eac15b867f05da11be184818f06660cc428f836b8f0a0daa201c18f06660cc428f917487e30cb4198843108950eae1968331108e213440d843105350a2e145885708062364293846f0a0224041b38c51092a0fc41d586c088df10ec293840311b20cb430f846f18a21f7c2a8849512720fc447c86c1106e183c21382ff1f321ea475f446f8806187c21d88d909d61414281846f115224f4481840585da109c202446f8d020ccc198851d0c1e4c5c3f9874f031a339c213882a88bb129401a8553086b140c36044038516215c21d8525238a236418e90c125c6032c2018435092a12ac4998911123a0fc4409883711de14140c988b6886b10ec46c907b06ce20dc49988a311f2109c17584058c263db2201c43b11b212948ff8c0d20f620dc4518911118e204c18382a3181d0fe61f8883687eb46540d743dd85da13ec2f883dc8417083410583c687e32444409832d066613e407e879725e50fb633a8661004d0f7689391a687b3109c8a043b7a33217e43f4877307d10ece29385050aa10ea617f811c85bb17b463e428b85ba0a2c87d8939075223621d6c75f11190eae8e38836875345f43fd875f111a22121d3c76f07c10e8e1c39316873b14841978331084e45f41c3c60f22910dae3ae8326867714142a642dd851624cc1b582dd086a140482042dd8cfe063c19983310876147c19d88cd11be13ec16e433b8516063c292854d11a2141419d82f910490dae145882f0a3e24cc176828b031e1b04292836706760ccc19888f109f60da62f89174867719fc199833109ee1e1c3f0833a86cf14047da433ba34e23e216ec3172272459a15bc4ff09f620aa14dc5f108950a2e2558813094a1254196833305161e2c48e851b04f61e743868e950536244416e8939056e209427c80fd08a90ade28d827b0f3a1c3474a832d066606746028647056e114a16ec51b04f61e7438682d7824a4c4215bc4f5119a471c412429b894a0a2c48e84950a3609ec3ce870d1d2a24440c783330662246446e428b894a147c3ca849504f62472143c31b02390a0689b879e84f70ccc197812508d109e6185868104260ba454f427186620ccc3a74267894241c42db87eb097e1e0448742638c5e1fbc8da425f84be0a841518b5084bf262c14f89a484bb140c351407783aa4314050405f80be01da12dc10503a909665b38beb0c922fea037c527028e071a015c5bb0b2200ac24885b30dca1b8c7d38fc71eb64034876922103be41bc88f922509ea0bbc1098231050201ba128c50304963ea434e82c905fa168433c911484970fcc9b7424985d20c8a123c195080613a2103c3071fd907c61189196801f166c2f18150801b003400741e7801a209a0edc00d1185020e006808283af00343dc411d801a04720eac00d067502e600680b88327003416e4191801a1aca0b9c00d0d55051e006814682df003434c416b801a19b20b4c00d18f10596006867c82bb00343284151801a15ea010c00d004104ae280854d09b202ec08cd1791831044e0d581ad059213340e3406b862a3d4a031c5052379016e17e865880b30bec928404b91923f5200ac5f302b9003646b805910220054006811926da215418483270eaa3d0474a851f1fba3fcc0de811f03ae076c44988990636) (ReplayFast.packedGroup 6 0x13c433f833306620d7c47c8c0d21ae215c45b818f0a2a475215cc14905720d7e48e8497122104d660580bb0a1202f4082813485730ae40a48911022612541cf839b0a2613c433f833306621e1c1af439f821a43848d781d5027a01f40c3439b831e215a1afc7e120e222da15cc14904f7204c2508910843b084c035414982920fbc13d821c83db14ac23a81c503da207213dc35f11b10876499821d02920fbc41b82b9238e03dc2898681023a0cb4199832f06620e6c13d84ef0a661eac3d687870ede0f842f68c7d0772331c65f8cc3074a12d21cdc0f70a26109413dc27b11e10ae68e08836843b23640a483ef0a261a943408837043a0474199833107360ae48e0891709da43443618c928573144c34080f7021a09ec45682b9076e471c48b42b987ee0ae4427829f23fe230213dc32d066609ea1cdc32d066624848e080f7120a09ee276882d1005044e09c91f323ee0b4c164827b022606bc05b84cf01ea11d213dc10b020a11d20a4c3ef043a20dc0a48933127224441b588570a2a13b419683f7238e0e7a0f6c0b102c9052648e893907de09ec1f788570d1a19fc19690690292050c86081d508ea2444288839b01ee011408881ed116e18243248cd0873713c40d582fb073622da1f4c31d0cde4b5215bc433056d0e8e9629198850311140a18109216d09ee28a844a843b087441b4271826204ec0ea421d84f60e8c10e82812382482c08283b707d20fc4427836b08fe246c460868104e10fc68e08f9901ee028c1968333065e11543c4878f0f261dcc9a783f10f4221321f8d1c1020a3e64051920b065a0dac23f83f10cc21e8445f43f1865a1e8448143e9a382041407b920b023a0cb4199832f1212214c22a836b08fe1e2449788c50f2614643308466876f0474237890909ea23da140c11d076e13ac25b84bd26aa3da4140892a876f04741968333065e0fc407b810b020a0edc42e892b122e11d423f84552182232c3c4893d0f2619849a743b787e2041408580f7065a0ccc33f83f508aa1e243c787910f261dcc36f8453014604741db848507d223da229c10d020a042c07b811d08a6214c458847f0c92231412a88d488a70414085832f0fce047c42b841d88ea20521fac11d1212213c23a847f2182230448d82718cc209c21f8c11d06660cbc1f88909122e213c478850f076e044c08f887b08d23e7c8cc43f1823a0fc449588f707ea0fa446a43f5823a0cb419991af1162192443f8453202e45aa1f4c11d065a0cc4051887f0bf222741f4924f23bd0fc619683f110ba23fc20e80a3016e02c40b79069114e0fd449e441d865e0cc40d681ab02261334164811f1e9a0304212841887e3143c199832f076e46bc1f8879508d2047c089841d10890fc619683330f163d1422986491156466443343b78cfe143c05180b701620fc40b79069076e240c43b889704e2084c30c866100d64cfc45f43b7865a0edc431888f07eb1e8489d9146876f0cb419883b687e30cb41988841076e213210ec3a304f60fd423783f10a3608740c7832d111621ec8e083e501ee31840f6446f89da13bc478421d84f60e8c1fa851b043a1eac29b421d8a36063c19983310f0e11bc10e439f87ca318210ec32d065e31846348c771842441c1cf8c5326de0874640446f865a0cbc05b8c6118d231dc1cf834e87eb0fc428d818f023a0cb419983311256242447b91c107ca13d407b84550f1231843c343f18a36063c08e832d06660cc433f83f11ed246bc27580a30f0e1db4237887f07ea23da242c32d066221bc1fa88cc88df19fc1fb43f18a36063c2258281823a242414088b0874709ec08e850901763da40d88f99181602f416582c9020a04d41d188531256145c48488b1031e0a021d1c0f7074611bc499413583620b2423a81c3103a04d41f8816e88eb033423a447fa3f20fe423ac0cb004111be199884f0b6e21121d1c50f01ee116c196832f031e112c48b81ed18c231a463b83a3073e181c0c093b71195112e33f84f107ed0e8e199832f0745107627b839a850319fc1968333066213dc324828083db0cb4199833109da07b2201c16f20d109ee13d881287f303348f743f786660cc40c790d084e3143c199832f269e09c436c82c123950ae619983310a6e0fdc3d582bb05721e1a13dc27b12210fde199833118460b0416190d087eb17e41f443f189b201da13dc27b07dd0f9617f850b0f5206cc02283b906aa167463e427b84f60fc422d83e487e313b428c868106660cc486843e5823a0cb41978c7318ca0fd462e427b84f620dc1f2893312720fc442b43f5873e12ba1f8c4f70cfe116c08e833306620e6c25883f118e6143c86843f1823a22c417d811d065e0cc483492512182047c47b80c1084e10621f7c11d12490f9619683330a160bfc1f2850f09da0fd43c587ad07db10b429a43e5823a24bc429836ba0d23e648e081e7218109ee08e83330662063c1b5851b024a09ec3ce86d90e1a06f4161879f09da2352138c333065e09c21f1c4390fbd0ef61f183bd08a90f76125922d0d39047608e88d88757165c1d3d2df0bb50e76860909308390a2e8e286bf07ed047608e88f90a0210e41ce89390a4a15341ce8939023a23e421c828b11ca4714499867f05da0e9c41b84ff0756129c488891d07ba11bc42b43dd892a0cbc19890c120d2030408f842b0831)) (q (ReplayFast.packedGroup 6 0x10764af863f13050cc68ff8281083a13bc288833124de192c3da875f0656194419240e78cf6116c35980e709de144493787b50ebe11045008a0308860bb418586e106560c9418c814b0cbe21c44f7444189de144493787ad1e8a1be43d583cb08b6063479992f30e9a03e45a0867f26721a443c385f70c6a11043e8864c81cf13bc4a08805130a260c0c6851107961a049cb86e124de185430b87ab0f5a1e1c37c8f450c723ccc99c869101ce17dc22485568d97300c546467b89de144493787ab0ef21e5c3da875f0fb619ea221ca01180627c204cc09908851a0e183930288871eec3418b27143a0bac27984428d071a0c3dd84ef0a2249bc3d686f90f563cf435986cb0ffa1c3698b8a028d974c5c4c246b389de1444359870c8d071a0c288836b0f762c9c3658a1c8d0713bc288836b0f761a0c3f384ef0a2249bc3d686f913fe1ff69798b308fcf1eec1b587db8a2213bc93787b50ebe1eac3bc87970fb61a0a3eec2eb26151f6e3598f2d14151a0e4c086b312911676309859c8aaf1a0c2ab47d38f5a1be49ba47c78f563cf43ded147177d1e5e29592cb0396182c3cb47bb97462c4c3d884ef102e2efa3dcc0fd16951ec6277851124de184c3d58779217e24d2361c5f524b110768ff82810d8610723d4c165038d1b0e14091ff0d86192c8a387f31e8a46644b1829f12c11b0e17682d5202212d44ba441d933226344e5829f05ce30021d1c2e920210266298836b0d86026216ac2ed07450a06295828105aa02dc058847502ca071216ac52b0502044420e816508ea0b523cbc0c10f2d044617d81110355026629586852336142c7cc920b0132091c0f646c38a56065436190370a163e648e0920b03da042412384450cfb026433e479f8be22ba231fc5110ae10b567a682d50c7e207201fc1e5008600fc0d942f393d60bcc5a9476589de1d923cec6111015022e045834986920f023cbc51122b9094e12682528f2314a4965478f8ac63e3a245d03109151e261b1806c8eef17641aa415782ae346c693816d1a5d1dae27884ef13650bce17982f1142d1d9e1cb838b1aa51a6606486988ecb10cc40b4763921e3e94934473998be3cd238ec30b060a298a388c305060e2c0a386c32f14691c1e37f8fd48e0741c4380cfa11e691bce3d686f9263a29f2378c4ed14451bbe5348a53263a274230dc61b150d1bb627984ed141d1bae2468489027a3f42374cbaf16aa4c7450c46df96de1b7c5f846e18a264d9a139c1390a5609cc82446dfa63a28d236acf091d463a047858ddd0f6235da367c19926091b36022811a8d9713cc359c2eb040d1aae2cb83548d53089c70046998a2a1c0a33ed10118f902762f3809d07a9097e33e825f16f11a5e4c084a116611a261089107078519f612f8997054a2d1a33dcb031682300c4c0467996060a8c4c0467196a22ef43248baa8cdb0b9c30782a50d59196e185832a84af0ff492984008007000c12b46598c322c4a31ed1e70c7a30bc755465586160c549d5464b8c96266c14f898e8ca30bb45b8464b85460a945a4426781fe099a31fc4d10141111600c8445224915de17385768bab04f42ea463b89da13bc5ea462f854a1284611430f861e070230dca7d0c03192452c45fd885e3fa22eac1330041173e1b183be8acb159483840838952008404191d2808f144421280468b970a8439c45c7989e10cc3ee40b581da447463e8563016917064e084a117d116de9a8839e8b670ba47fb44798df211e2002c6f3000905c607f81708b5b184c81e45a38c2624d22cec5f50c59165698492328b1b158c857458389560d9a2bdc57b16c90fde18583f68b030d241ff457b8c922f9a2bcc64109d115d628485568ae313c429c8fa1233115be2f885f31591159e27b93388abb0a945b24559a62e2a0a0e7c0f50041047608e81ce800b04740024557823a157229ac11d0d99142608e86d489bb047436744b58dfe451a257ca811fba2cda02fc05f188d121607e902088df164c1d34455a2161b447f7403d85f600f2225cf450cfe4ce4225900e88a70bb418383210eae19fc9d985f304264024225c4bd0d51110e288820687ef0c1c59d43f58c12392200ac2f700290fc61798fae87df0a8c9444097812e0b8a1dbc7610dc2092201ec5051bde06bc01e8095863201bc04a8ffe874b147c30980c91fba3d5c49a439f896239321afc30b1e6e4802199c30b05d23cdc8a342b789e20ada198c4250c324e5a197c42d0c1e4e5a196c42d27790b0e02980c3015f1be47a280ae856f46647d0926e83470c249c18fdc815f047417c84ff25da068c8d380ae84f70d248fd411d87de047413d82b7023a0d7c1f740658b96019208ec8d907de144408e42b7856e3034196411d823a0bac1f784f3031a0ccc19890d105863fda15bc2b710ad05a60b48150856f236419783ef023a13cc15b93be865b0cb449c432f823a0bac46c432d87de047427983330662481c23c42b7885a0fba032cfb106da01948554217863619ac35e41698886085a08ac6870d760454164816909d2178c7d441498c260c4c8c5411d823a052449241c3828e070a0a4c83702920adc499832d06be05247cc91c104f6244424f88e506c6096a196c2ff24a20cb419783e51c310e6e0ea8f98856f052415b827a857317cc485400d863a003215bc8d902920ae415b89391222) (ReplayFast.packedGroup 6 0x26021aec4fb01c90a861cf844306ba15d40c9836b05422e8a221c4430aea0e7c3438193000a0d745ed85b3063a14b483490c125c64a140aa871506630cc40ec45b38b661ec22bac39f06ba15d408884438aea0e7c1ae800503260dac5ed8be108862d6a088d06907f243040a081d5022211d22bac00503262f6c24e84ad000a064c3c38bda86bb064c0028a1d17b61a9c3d686f90f5e2e8a1adc35b06ba15d23d8c5710f0f1eac7a08ba31d2a29e21cfc787093a001429886c7073d1ebe9798bd48f2f1d7c32d444388862f523c3c00503262f6a370cf430745049e09386611ee115c628788ba858303447cc4193832615c4370836b058213bc00287870a1e127429b87ab0f6a3d043af8e950f2d1e8615492e68f2f29043418a4c8f0f13bc56e8a810ea70ba43a6c425277d1b8600286398a624d4425886c91c9915c62b882c1000a28ac277850f093a14dc3da875f13d21a0c4ff4571858200142b886a70f5a1be4979919d15ad15c62b88adc87eb0c1c19542dd8c8e0b748a242c18326001416086390dc212741fa82fb0a5a0c7429890c125c6109406581730356034c2588e368dc32adc3708a110ae315c48ce433181360cc2394cfaf15c916de29885b68dc32adc1b58bb50a220ada31cc6390aaf00145d943f589de143c24e86e086634c24940432f884a0cc2160c19309de00141608bb3093a14c41fa855685830cbc00282c087eb0dac33884b107e918e6277855794de1a6458943db81924d62197c4ef0a1e127429b87ad0df218e45a842c194222d349a6842507b504b6096832a83271ca419782c109de00140c98bf70a1e127429b87b50ebe4e9c3a682a30aad1d365588683160d155e287849d0a6e1ebc37a8c2305d20bb45588ae9024e4bea0c9c729065e0b04002875309de2fdc287849d0a6e1eac3d687b51e823d143af8e950e9a0fe42ab850b1f3202c40c945578aae1a0c7ea8ae88ea70014160832f09de2fdc287849d0a6e1ed43af875315ea0a941594753860e1a0c1958aa68e9b29143418a508e530cbc51a832f000a2fdc277850f093a14dc3d686f9065e4674573471d9e7a313a197c2c109de0cba370c7d30a6d0b061608b1708c714c430f861318810b06370849d0a1e13bc21985330f561eb479e87790d020f2c3078f7d22ce105c23182c10e9d1b860028bf709de00142198817161d1b3e9c28b7885a3109433082d08d9744bc8a389f08d6710948aa46ad8f7a2c4a354d12f14bd1a6618988e08d2b13c49d943ef8d923fd2150cacd05d229e45c1851502c30c241f7415f85d613cc28a830902c214dc611815f23d105c615081708ca317d43284691a7363cd233dc2eb0f6a0c1415187b68ca30ba490882bf03d5193636793348c7f10b429c416d8f462a1a0b3cb6d23322a8a0b0c2eb02da058490986f702ce221a0b6cf3305d605840b692128c73483450a40158c26005231ac30d1261185e2fa83e788660f9c394919e8c2b032403545f784260c4c1e5861323550f9e27787810ea60f9a0f5d19d015a07aa2f7c3150d024d1a2d9c4f117c104762f7811c8b63084c34a459d92e2128456b45718a223e949384557968a466454d448f891e0f52270cdb30d52391a26bc5f10bea290a249c5f10bea2aba245c48b0911123e2f582e2866b183c528415f82be0cd222cc2a326010986213859c82c313cc0b0400384c2000a224c49711710cb6288832c80df0c64037439988b60e62221c49b11dd1106184871c887b138426b44078a3a101a112c29f0449086633f821883d31a040f442c785d20b1a20ec309123d0b4624b82d087d7148c1f5410385f23eea019c03302050d0e30884a127510d06060806a857713b42d9422989e64de20d9c30706122932096c30706160c24528412181924852002c42d0009029e15187dc813308ac2078228800b0aec21e80050132029c5938515168215c454b40e58be24ce2053ca4914a2293c2898571146d00b615282e70d59001621e800509de2c9a002c43d164e001422080a7083a00b421e83090a2a14e43d58f41037a04849af80530f5a1e2c3b786e1272e16c4340818f07961d3c31c889f166212840d940a7887a2602016c43d05762d0a002c43d000a005e27984ef13ed001622d843d083a110418482bb1686001428a85390f561eb43da8f410df21d7c0de834313fd0016184851512f620144a084ef0dc214e49af87ab0f5a1ed47a086f90ebe06f4799938f002e0394029812d005a029c00241b389de031430a834122da1e842f680a318fa06cc32380f708b10d0e1758f3302be484a1a0c343068215d215dc2bb164e10f620e801b08810aee221841d08821454277853908921eac7a092630a522c0c965866f0c160c2428a84ef0a721eac7a081bd023e1de40c783cb082e0d5c2478493092a10f43c382bb0cad11264c08443883a110427780c926bd110604c8a7901322934277841d01320c1c52082e9188510765898ba3013213bc28885390f563d047ee8a6e86630c4c34c40e789de13b44d6409981ce2c9c07380990f7614445f084f105da081a073c0990f76039c2208331083a13bc288926f0f6a1d7c5a082ed0ae2300c54d8a8d06161b8419583250632052c32f887115150cc6183833088831eec04c87b1083a13bc288926f0f561ed43bc875f0f2e11042b886ca88832a6458282e9259d))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc06684750172160204cc0990152144402c830713d628cc4a48a2b09e2248a054c099060e0a044f58a33129213c42888ff70942288a04cc307013214449a88218813302942888098814b0aa41f4409985d613cc18383e70b3a084c3418c3d1fda1d543958099014a040c25089c6814b1a0c3ab86f9271e0294054875504260bac0c6830717de26dc5c4867f25b2229407c87490b0e18dc08e43e7860e08620b1c83b07ce47242858a350a1613cc57381630d05142e1fc91c905860c1c1998aad0c320e648b48add092a1f8a1f3c50b0e4620941508005136a25d44a689c105d217d47cc89bb0146125c1f348258e4614c428391c7104a27b42f686830eb610b43098f808a1714c4363883d238e0a0428582a1137e4d4425889970cea198478b483d8a264e041af483b8a6220de362861f101b184c72f472385d61c8a07acf69235e02dc05880f48fc706440878191027202140c3472389e61bc6288842d040d0cc656b849f15810b0e27986f0848727b489789dc84430ba44b9421989e62032078c687032e03c419882e2839f0bbc18980c481230c4c8b2404d810a05f40e7404b977201340748b69154217cc02582ed15e20c1c309821916d614748c68725085602445ab421981d22da42f990c116be030427b85ad0fc61a4a0dac3091faa1d543ab8f41037e0b0c0de40af8612021e27f93b280970134074804a809b20dc0578219054a021c026813512fe06d44b7404d809a2a5496689e6809b0a9402681b5860e3f549988756809b06d4580897f255a013210cc2b30eae3d148388b2f08a62b52062c2130be619fc110824304323f6a057d2a105ce0c9c3aa87571e823d1483880c5015e4cc459740af85ce4a8419387551e8202bc062ca951fba28fa057c4531679014e0628053015d09163f99146844319fc39182452086088241bc0e917f520b61c2882c8017002c0038158906b035c860483186020b8a3b3c0d521810e161c287670f610e161c283910726355a417cd6d1dae0dfc6af482da74a35aa3cdc04506a1021e0748ae30f361b2472d407f810e01fc010404b96d22bc45a7804b14ad1e6e0748604824f049c3cd8f6a90570344860481785ce3ce2098c1310da506468fb90e108e903d60b784cf099a071c0e282d3019a11d40c880f4901f4a947ee41278a32049a1fcd1f9026e0fe4155880e8f8b02340c24725842601ac060915924621c92369c08d1ec913768fd8069077d074e17a91b883970bd42fa80ad0b461f148cf41c38c9e003a0a5c319038503a65dc8ae101d213743698a2f251e056c5c68c0f17d503a641686d309ba052c9648817060e4c0c3aa87570e561be42d680c1039603a49798f3917d9052e416852d03a61b4c26e8bdd0a0e065c964868510560bf4864929509d2085c834814b0282111a415ca2f25a220ac19087570df24bcc5f5482b854a2d9a412c2fd1275208e047843701c120562c2910e900f10ac47344dd8da64b24403882a81d328c441185191451013696488151ec204dc8fc850d102e187c0608823060e084c1af818d125a184c6438de9222e034406a80e91b3234d405280a9009a137240ac9c5104a256428c89bc900f20544e18807251e2a1486080c126061d54395882e842f156c10b482fa51e16b459e482d902a2a12415cf3917f9209e04691da904b25fc1af89c4904728c41af89fc90430abc0c2481fa692468c81e481b823e206628f81bc902f0ba479c8b3e8da70bfc92886d2902b469459e46d383a62f7235dd29b04c1074e0e98ae08a17142c1fc80c30da5074e0e985f5239e2ff20e9c6bb150a0dac0e98a2e88470ba4211403f85fe142c8d0803e90273dac3bfc77f044509ce13991f690230f2c2f047378e6e1d5c1d1480f819602343c381848dc31b847ee4807a55a2a12290c61f1e450d06176829f0896309a162cf6123f214341a042898a420c5409486611ed60a243fb82c5229d2016340843f22723daa401c30b1eb120067b091f90a1a03048f847ff8d8e1b4a15ec2bd0e911f9e1578f2e8fbb1b243dd47db89f645ca3e9d0730d791f4603e80208f7b028c8d747bb8a5a0c7498f47b78192168a3d4c0c1119e061a26ec4dd24551e1e083810f00411c562858f690da7466c843903a8d770e9459e41d389fa2b820e8c1d103a61d2235cc499257d1a862c890d88bef17e42fb91988c2b4b848cc45f7a4ee1fa21ecc3cb0c1e0f622f0c51723b1171633a8f048b671cac86080c12079108e211919e8a5702fc07045098a42084c30c861489b7109c8ac4423984a0e8a163c6bb0d72156c2e292330cee11c490742238a2e0f2c2118c2a836314ac3d44109884e147c2fb40c792ee19844be40c385f6491c08481d5036102ae33f818f09b617e410982ed060e1c143858fa31e8a1b4c1638223248a45ac11980c7018602ac2c785090e2e077a2bac4fb0b65136e183829f0462136c1d14279853e08c413c44fd89fa17d4056919d2252304a143c287138507ae17a81ea850f15d44d289b112e20a1c38a8980850f140c342819505fe1a8429282870d7e30148cd859b0c0617842f1814f09d24c2423890fa8d4317d47cc80a30d421e1a3d8cebb1dee0e346b647afa7162c8c49341019286267c08089868f0f25e48e789848e2b31144a44575938e26c42ba89a48b670c1c46d457585da469c3f6875f1faa) (q (ReplayFast.packedGroup 6 0x90400a850f08b6005c0af841301564dfc05b85370f6a1d7c1198a6e8157104c1e68241002a116c0af801f08520f6c149826d092e4d4c0868c0b045224345f78bd501562e221edc24107b510a695c8a248827090400b8413079a007c8e489d888270f34120815f003e472420984ed0dda068c4f144138482005422d83cd003e472414983da879b090400a845b002e104c9bf925f0f6a1d7c0af83cd0d0629ba209c24102be005422d84290826068c9a943db87b6057a214c241002a116c13684138482141c0af43cd8482005c52043ad860a29821adc56f15bd0aae3cf8ad084530aac114433789e213b456c42db85d2195a0dbc1b7082611a215dc3ad0f690aa6220832685270f34515426d95ba125c56b426584ca429a00fc241003d040e08185c084433d0c44641ff854226920fcc5f1182507d627984ef128907ce9c587af16461e0c42441ab86fa3b920c8c5310126040c24b849d061607e20a8c5d70bb205420b9c06900c9054e0b981aa803f0054117801702a607cc0c883130a1e116c0fa801f03f102ae0559254803f143c27684971fee007c11041f993721a544b541f58a6225944d384f108c21fac3c080930a6d07ce0c8831324ba3d043d587550d32112427893870d062b620c8c19112aa253c4ae83070d29064605b85710f5a1ed47a2875f26ae28ec2308a708133267404c89a882d729a41ad8a7282a7054c00a845b0a621b1c2db4153802e064417e801503e6054c154831b046e116c2989351096231d486481f5066e3ff413690cd041207e4149816b0bd2179472241f5855238346f387a103f207fc1008dfb1a5e390c01488150851054e22d81530a624d442588de7024a04a44cb41f3802e064400a822f0a1e116c9a88399057614dc3d687b50df21d7c1198a3b14d231344e84191802e005422d822f0a160c4c0ca82fd26a214b486482a903224df416d811f0cbe12e48f44191855208dc17e81f903e607d41358269032205ca296c45b26a20c4c02c82a10c76143c29b91e90f6a04a43af8991111a258a285c50f08b64d4415d805905410aee4aa894f12ae0c1c15d450789e60f6a272ca41042601ac54444c9810a1f42256c2a1135d0cbe277832e89171f5c245446397aa127c5e0444386662a221ccc4f309da274a1adc4ed0f3902de27884ed14fd005605b812100290a561758313101d048600d822e802b08bc05b8017002a28542798738816f005c117801514de1c8c4ec4015802a02dc00d91a5156d02de00d80b7052a0c4c9c3935b02410a568e4801b26b6217c3d584ac802b2a0414a8015016f438408691af016e02c40ea85d500fa208200ad361002a08cc297875c802b28ec00a8a70852b472402c800484670c1c9818a40845f057c5794229821a46bc13887c482bf057c2788017149a2c4c18493b3152d064610a815c82bf005c5268b4102be472428a842d162627fc16183092741057e0af8af282cf13c42768b3282bf005c0c8869700b22c4c0af8951045225020afca4d02be27fa00fc4f10529005e00f8017162503c60b38b5a803f007c00b8b50803f005c1cc80f1003d019603290c3250103c6860831d01820fe407a8687032e026c11982fd05c608bc052cabb0a2228545bc821305ea10b4309818d061a110a04dd0c10a5a0c74941809b06524a0200fc399002e269405280f10542430406590690a5a0c743438197003e0bf42838463046e085c0a0835b25b9118e28382fd25c6065c0aa8c7b252a1c62078c36b2182032c18e852d25c603c2052c0a505024304060935b0dda118c263c9df140e184c2168511061a16b41f4c3e90e61118e55d85110a6e1eb437c8c4d1755007e3768463272a131c5d6801f1e69131e28880150ec62ad2231ca17002a277a221c733098e445a1ccc01707322efc29886c707f2187c22186750d9e4b92221c0f50fc61254376879c886f101c23343e98f021dd479d8532879b125c5114399802e0e641e643e78cc2282a1e7c2f713d10f361e689a48133259418a8098879b0e7c02c8a148673084c19c4399802e1444279935b0f8e14da1adc4e523110ce63308c668207127424b89ba802f040c00b8af28207005c0818462846714c43ee411d81ee03540c3410382060dac3918a048207005c08184f105da1bc2081c42d0a222d4c5b184ed040d026628986110bea46b200bc099023a040c0c880f507f2005c59b8b2713fe2c0c2878305084a4e820c9c55b013a4b720c8c98103262c9a081c2810206001208ec09900b204744ff83f909e62c0c2888305085a4e820b1cb43166e0e6458141038322303409c87e3010a043c24a8b4313fe040c0c2411d80b202644ff8099023a260459b86a70f5a1be43fe411d8132047405284f313022c0c33d8f34823b47fc17593a70d2e058c3da875f0239058e27987b2823b19e419240f1822205cc296831d25c641a40aa876921820bec88280f12555040e14e8338813302640b140e5a702144418389e9106628ac50582130c2610b42d687330e621cbc39584c709920f341e787750f921d2c20f853d0c5a08cc11a857f06b5026604c836b27020c1c288842d05863fb204cc5310fba14c43648ff924ae026400280e50222165207cc4211fd9039622180e501f2252a072c76b060e0bac19387571e8a040c07293b312d1040e4d988eb12e503e600a893e8153) (ReplayFast.packedGroup 6 0x1da089c6bf04a1039621c812a81a7184c19a40b780160612041ca890d522a02011c6110e4900760758158802b008c55d801501ca008c05b801d26a64d7453781130106145415b8bbc802b008c05b801d002a4e2408981670c1219c472480d3095204dc28a816c826f29c409b8a6481a7059c0118113016e4e2400e80d302db14dc3d68f4523322ef20b3c113004602dc07291c11f3203dc051816701062eac11d8b9682cf039405b811300464e2400e80d30a6e1eb43b7878b1f32028c8e080f717662eac21f82dd08ad04de8cc87e90ee61fac3c085f9026e10bc3d1851514d1044e01180b71745034e287851514d5008e08980d3016e008c56680150cc61454394402381ca044c06980b7159a13bc01182e702ce020c198865682cf0b9c13686568047034c011411381a6044a09fc13f1ec9034e0b68167002a00740b680d3040617e405b860914fa005429886010c0a1b24792420381a6090a09bc42f09de0cfc2fe84c107c1034e0b684ef0ea603948e08f99026e028c07b816d016e00740418a7d047629d2041d1c11f32096c03e920b0162175408283e50952020c1b183bf0786034c1018788847713bc217833f093e08ec3d68533098212fc1de423b8ede1e2c489416d802a007405b816d14f20c245ad8bd5037e23f45f041bf8c922f820b6c23b002a039401f8137016e47049058f990162096c2ea807d07ca0c2428a82e902b605b40c4829d083a484c3aa875d1e821e040df80c104aa13b413c846306c61e2410183c284f337ec6978e1d0a760e242484255984614e423184210b9d05b624a816c847702dc00e8a7882cf13bc3a94137826e0ba40b384ef0e99059e09b80b717b602dc0b3816d8c760b6a0b3c49717a904de00e80b714f24dfc5408137084a0074287816c826f00740728f9901460ba430b8a4c81f317cc5f240b781ca00548e380b7270e03e454e8abd0e062ad207cc0e5238e02dc00e832d026e29c205bc0e524a20b341728c0b020a02f48e380bb016e14541848167066e03e406092a282cf494416682e51816041405e91c701760c2428a816701f2030411081be81f303e411d41678036059a05bc01d1482007407291c7016e494417282550de2293a12ac70108c1090e00e8a868477428c3e880e084330c5c1898b1683f703ac08d4137a34a2c5208ed1a51625044e00e8a4081cb0394376801d022607ec53441138dda005408e81130dda04dc23c931c823b04744e841fb8e722c3209bc739045d047639c89f282271bb423c86ee821b44ac37e81d281cb039461489e901ca0aec1618f3481cb0074086839901ca1bcc79a410d802a2962072c01d13b1011e3219280803b14c400e804706d61f72023c01d022604d428880e5008e04349a99389161a171c5ce410d97e2011e00e80170226043408e80470486011c00e810d023a13b400b8511026a125c2e391470fe63d148388be0808f043400e81130b9a04d45f18047002d04760898b37002e047424b8254823b04d4593410d89da039400e8113026a4704905810508fe4d4c0868bbf0d9e08ea086cb0f03f62bda072c01d002e044c288813501ca2cc410c9355021a047413685c7158d04765f38213026e20045c4410d97e62b6c5ec85cd11e5039600e80170226144409a827901ca09b410c811c81cb09e400e80170226144409a82130432039408682d10c320b145c542d18b9a0b42072c21309da125c07282d10b8e20045c142d197c6011e0238bfe84f3007400b8113026a086459b8497164e09560238b408433007409a80150a621ffa0fdcb1705a22c2a09bc2e7053e0a4c5f982d517b10476276811d228e07ec3f984251e8a41c4567411d95d2011c568410d853e4cf41d184b517f1039624b84ed05ce0a7c149933d07462f94359875c814b084c173829f0e6e0e8c12a87570c8e3e8c9638c7c80470054551401d81ca04340118c0d003a2cb43918ba6803b043401180e52182030400b92ad003a0294586401d8a1e005c17884f3255a1c8c00e8afc821b288c011c02302be005a011c0e5181a14442768017255a008c4f28a0914220bbc00ec3050039008e07290c1019641a40b78c0d01824ab424b802281cb03941e6810d023a13cc59881370c32202c24a86d2823b03947b0850d23fe0f340868b35175e0c1c1ed40e5879a04340c6801704f204745d780e5161904768f98303027247dc2888219187a125408e4279802e063413c8baf161a2ad45d3877116e909e60c683e717d22e1c569827916590f9e1f383e915520ccc57e43e9a25e1bfc2bb43e7a74e14441edc5cd04310f3608689f9144e278c1998a0e821b005c086815fa63a1be43d684ed1e690436086815f142a47cc18191ff002e0b9c00a83cd064a1d5c4f486f90dbe0ccc4ff43cd853e282a0afca1113f628b419989e4821b13b400a845b08921eac3d687b51e7a1be43af810d02be47e2086c45b021a1b2c374868314050a4e14f8802848b0f9c51a42438aca2fd2072c0e5048908ce2ad8c16814b2de411880a481cb2ad42f78b748047008c26389f28047008c07289fe82bf04dc060851102be10b45078a1913e6284424b81fa82bf1444119815f0ff21e04369849507d908ce2888a2713da280c5168213085a0c1c309849707d208b20afd1470e19043612189e48157002c9438fb3017d015e17b8056802b))) (q (q (ReplayFast.packedGroup 6 0x454410f82330d8224041f48b83171e46a45c442338a4e45445b68b4716c218548978b5b0fea160c36c913116b1087e1748a35140a0a4c50541b5826e06d40c682e9036608cc52c8a89149a14641099201186a47c43f987fb01823e8c3af81d3049229e410f8439104d08ce09b8fcf234a2d0a0daca3513b205ae28489fe818b03141db4047a1820c743438197008d04de09b8aa302d628ac5fa932917cd05ae0b5804b800a012a0b5caa305ce05ac09b81b522a2149c1198bff171e2d04860829f0182404428b86130eaa1de42d182a117c2160c5e54233a2a2065c1338687063a41a4860812f0602026c023c233008d099e8a8871117220a7c6038bf0836b04dc5728aa313d2290428d9329121a06d459842558e6a31b2127d2df1ba105ae09b827902d628ac1278bf482d704dc13c86a50d8205ac127851905ce0d7c5a0424f8616093c98b416b800a28cc517816b120227fc2028a1c82d70b9c4ff800513b228bc28c8285143a05ac12a826684f3001409b86a50d8228145b28b6d16ce09e452c890115e60aee2028b5a84f3146445981b515e509b67ee8b4284cf0d7c58f425593fe46dc30880c90fee1b6c15042238c1e459c1ac87f71de61b6c3308223170504de551800501d204dc21c91c5102e2b9a117c4e70ded04de00280e9026e08bc5738243800a03a435f87ba845f454456e83e9155904de1178a41000a03a42818ae721f6471435f84ab026e063c56e89e915822b5c566851b067e10fc98e8c610d1508ee56e8ac10c1e1dfc8b3422f8d0229040c78ad7159a27a427a931d0dee204456e42078bea299a101c82d0486080c3d883891d89080e1ca8eb883e300145e441998a520aea0b8cb1b15da2be40f88b2082d712ac4d1416189ee4eca0afc00515c104b60028a84824300145b34101800a2cf2049c5f30be22aca041c00517d500b60028bb8803700145fd40178d0a193200acf3d0105001600280150036005c096802d0cb61d5c37c920d13fe048430f8015033214c404991c70d8a4baa049c015024206648e38100802b0054049412d800a057a080c0050036005c0908b4504ce2cd2049c005130100b60028b12803f1c8484c4005800a007c00d8017020200b48a380930ff50406090861f000a066400f8531238e1b1462c40058036005c00f800502020054289894909e604b431f4101848200544a1914709e61fcc37c8101275d04b617383151fd50016002801f002a451c3838160800b007c00a8005238e269c1998972803f0484103801b002e007c10183f50eae1be49068a34803f048410381990a62471c41b401b8036007c526402da41a1c7437b401f82e204b418a801b002a007c016834314a900b618a8513024200b427684a1047605aa016ca690c3200b20b8c0150036256a096c1710037006c0968255045e145493984ed0cda2c3212ac01b002a2602096c01b024200544c2822f0a2a2c5c096875d0f02243c59a4207802a081a00dc45f003508ee173862e8037006c0908613058a10b4136420782422722101c121177d05c60908a8882bf2d0c090c15f002a007c00b8a5902e2057c090417182be005400f8b5082c30cb44b2415f82c20b0c0af8171054a1a420b8c16102be081c50a415f802a26dc00a816102be25220b0c005238e080c0b0826717560a94598845315ad05865a08203177a0b9c1528161150e08ec18383250eb21bd483491ff17de047c5c784a102e108ee0ad863882c3080c5de82e70a6214541dd816104762fd2122c309075908ee1f78b8e84070054101832d12e1081e27984792419080e00a89c683ff091451541f584261d02086ca4d14fa043453c41bb8d0219fc5ff41b7a38e1c520c8c2f90cfe04940c6843f01fa4bc481086f71e821e4c2f081b7037505b60bb859882971edc7ab809082070c4c40f40fb820203ec3dc40ff84f22efa07dc0fb01fe283a073caad015a2e0a052cfdd16050266262841681271e5c50a4005802a07fc0028015003e05b4049822f065e2622049c00502da0054049801b12f5024e17380050a2a05b400a84ef02062602002c01505b602940b6801505aa00144ce855712f2143c3b283f113520dac4d34005802a05b416a80a505ce00141b582030a2208ec10380e6800b00540b682d5000a024c0a580991381052e00a816d04060b9c002850f01ce0c1c0c88ff6812700540b682d5012602960b6801505aa05b405280151349040e2198206814b00540fa80a481cf25ec1f88982814b00540b68511047626041738206813300140b6897d0eca0952049c01501320b9c0b680e7003e00147cc91c124160b0405180b101ee052c052851104760b7418b85330206024c17843178f561ed479e875f228e192c80842dd85ba2612178c6c312d902964bd899d132602944b44093800a05b42988093092e040c1738293132902660b6809912f10b768e8895e85b705b44ad42d5803e005c4a942d18caa2c5c1868b7a858b1ce458b416f82de490215dc6b109190ade35886ea84db12ec13642a18a2e201a0f8c4f703e109e622d86ce84db147c42c4077802201da12ac0050959094627c91e0848712541c2423b885a0a1a10cc3090431039e073828683eb05b40fa42038ed60a1a0ccc15b073d05b60ad82a080570ddc01541678332111209bc3af07b9045608a86b6825741a422840778032) (ReplayFast.packedGroup 6 0x304293831d25c61a1c28b845b02e601d409380410a02031403f8c7b0b4e0f246058b41013b27fc27b867f087e06343c2875d1302029c58140418182145c1438041126a2c9a020c11f0d0e145c3bd877d0df23d1436c92f31ee2197c940855b013a01044fb835d1401010629381970a0a010483d4127a38a43040608173048e049a03ac07523ea0a82093cb21024e2c62123c4b30189049e49a8fbd06b9031e834811f218203040b98421087610e4143849b018e0f2c20c8359163d031e0b98439050e126c21d842120d2047c86080c10d0e116c293819716320cfc03a84190f2a1e641e486f90db64bcc15089f70c1614141238579250101be28b843f08b62c4c0b9852700de10ec21c828716562c6424d860f262e0cfc09387f515f61b6418c92d308d101be58980c700de3ffa063c2c906060c64063834916562c1c92882a3181e280a1a4c60f024e0d0c57d925113e1031e18c82c90c3e145c21f845b02e60a1c4c280c524a2183c98b80c7092a25043fa818d09f21b6421b85c480df05cc4c080cb16862c4c3079317024e1fcc37c92f3164e240458189ff0d82482c037433d86323ffc29381c723fe10e4062807f09650c4628186bf058e43ea0b9c173168605cc30f8b3103b6454429383110a0210e409a8583237a3f0433a860f166e10fc0da8af913ea19840c684f91e0a101c7794311964e0c448a88b02862305cc30f833d079614743078311166213d48e883d9018247dc5498c8310090cf6307842706222cc419e8b0f068f47dc06083d8867b0f2c28e84f510262014584843b19cd05ce0ed8c0d218241a4065812f02de132419e81730876314425591fb161a141402287e7013505ce0b98b1e867b090c5a0833d02e6090c60691510a4e2c7c21d8583164e0f5c1a385f109ee10fc28b8427079633841b48b12867b05cc834812f2182032c2648243181a076c2938b39163a10ec2c184ab23f62c945968b0f067a109c1a44173981a05cc1ac8b36867f0d645924173867e41a4606817308562c9c21c8e28867f090c5a0833f08620f5c834812f2182032c2648243181a05cc18e91510a4e17c43dd8347049e0d64596424f9db6152c1274347863a432c839928106524a2c2ff424f9db635947738397071a3bac1278eb0867f303486080c120d2047c2188243068e0cfc58983498be213d41ae87e90ee645b21a3c6b916710d0e9798c0f0dee0a8c79e9317160d08960cb927909d217ac9414123824615dc112875509864daa192cf4719b10aae2af928c850b17cc2f88a9081f30aac2fa80f883c727842f98a1e82f3135c51e85f314f5025e0769101012d0486142802d01d21b240af82a5024205e407b810101d2006c183857527660c9427f90d500b905e6074801b02be17cc226805d00b24c3a0b4c1e302d101360bc804c86830bb48b9400184fa18cc3ea866700021f64390902a8067113c01943378a4a15542a642ff98fa0bfc8698f98824b146c0928484800b001499240e9800a03a2143c005050d09660028258866b00145714331800a4a4a197c00514950cb60028bde864b00145ee4317800a2e0218ac00516ed0c060028bd285e300145d842e7800a275a16ec00514ed0b6e0028a5c85ab001453642c5800a2e82161c00517290a4e0028946850b00144e14279800a2aaa13bc005147d099e0028aca84ab001455c4233800a284a10fc005144107be0028b10839f00145dd41bba6c63d7a0dac35908563b7204cc5170d5e1fd43fb86d90db60264233414b8a3e052a0a8c4a50a460d9a03fc0cb02e61a1c0cb82170282051c223807f01520d2427485e302a101ee92080e080eb145c21f849906b211a202ec005145d01466938df71bfe084402e8e0700a208446938df71bfe0174703859706de0df470580d7036a36bc1f9841500f63842028c5bb1a4e01446fb802918b6315c03a86e50dc63f1c7ad81ef20de0c340dd8daf01ae382c2048e1120da383c2c5900b03be40f411893370e5906ee20a840b1c22382c83683b1036901761bb81bb00ba43b20ddc3770b2216ec028802918b6315c0dd8f5b201a07bc8379029061a145c03a85890dca084c7d38fc7068e077c21f84cb05de08c43a841bb86ee1b8c2b641b59bee383c2c581cd0f8236349b881dd0e1e06d470985970bb6485c2df8e11004e17743198672836b1f046c681dd0e261cec2c58d27036a0e04706922d1ebe0f5c2de93631c221a342fd41b59a4e162c2c441378a0a491a029c0530379043619f8eb2818b14041f1409b8096011e09b806b008e471421c82430136031408691a509fa2c9a062c4fd16b5026e50e89d9021227fa023c06b026e0c0402381b50136063417481b3037629340628a86837702bc5a08bef264e1a0a04dcb6d015e2962023d15120d2026c0978046836b281451989ff0be60c1c10983410896282c3ab9151074627640c781ce80d704dc0358fcf17ed01ae09b82e9036a076c8a881bb0a06314410f806b16de2e442bb8b4304262f340c687550e82187c7e0861306b2336a035c18d22a208cc28c83e922a2076c58186112402084c03587f301823e8c85881d3025e2e0c05c8439236108ce28c871105d22bcc5a382130c22480461a88030fee09dc8a741bb836a454409b82e90376087c0c6823316de2ffc5a18b9117e2084c14f82310e820952119c137036a)) (q (ReplayFast.packedGroup 6 0x5ee2d0825c82e7183c5a141718c1e184c595416f86124e3c0d080a301ee1ea4070403ba1f24c4c01d416788ca42b40a741438cb2184c58b41398432070201dd177069e3d7401d4137813619c2097c5010fca45ec26c91788257134485941278c2627fa086c4ab013903fe8e680fd80b20a1a063c6811821031628188788187140c430409985f637bc09b90c103ce41a203fc0e9003501ae33080988083001430f8c408073010430f8041007203a436280051cbd010601c8040809310ac31e404181d21f7201cc041094e0094024801700fe076c30f80391f82184c035842b262e1fbc29e406b894e2fdc5f88359036a3bb421c8645021a2f8a020c0250092005c03f80390c26076c03f80411f82149c04e861f22a201ac7db85c3024d01ae0ed807f00823f04293809d0c3e03140618f0f1dd2083c06b80dd1afa07246f7820d06ee01ac7e480c68187076c03f80411f82149c04e861f01fe02340ed8fc101ae037410682091ffe07240618def03160b4c07e806b21e609aa07fc0ff1dd9049e7768f0f01ff037c1c08d8081fb3acc1c08d5a818f39dc76482271b79030e1c683731ace34f41138d1880ff01fc86080cb20d204bc2648c0d03b6149c3dd80a70a0a151c04d8787232101fe86080cb20d204bc264816f22a21f3c606831d03b6149c21c8901018a04d405c817b013601fc06383fe80ff417c0f0404983b64544293807f063a430483482430f9e032c097816f0992030c2808439018a02e40bd8177018e0ffc1fe804907a24bba063d0f906960e9c10840c380fe43040658c0d0a4e030c05385470f75030e03f8243177a024c3028025085643040659069025e13241ce831d0a4e1eec12788351df20e046b7407f808201fc0ed9151002e0094309861f00723f0433a806f1e3e3bcc322808d1da60ddc6c4407fa2a2005c0128501087246f4309861f0cea10ac03f40a7a0d204bc860831d0d0e065c05381932501029e0cb83290c82449203fcf0500df1b3c07f8bb68083129c03f4025804a2e5a01ed0690d7e43ec92b847d014d009601e81f100de009412191c508720a1a012c06f03e2005c183803d21820304293831d25c641a406380fd0a0a030c561802520221d543958127025e01040ea8fee824f16b44b340fd83e200f400b90c101822f2c1838a1b12622b02063c06f03e245448ff8247050d01be0f8803d02b601bc8ff80c7096620d483d40c7807a07c400b8307218203043098a1b05d60c9c3aa87570e561be481e92f3157d029e25990fa80df2df4151803d063a07c42938197062207c400b8307007a43040608bcb05da184c80887550e5640f4560403d972e031c5e6806f007a26ac5be82a3178e200c15a902c807b07c400b8bcd0c22187c01e406f81fa04e44d581f100de140c07e8143024e2e5c5e680c7002e12d40534127a41607b2053cb7d014e286a037c1f10d82240403740c783e2005c5cb830706323ffc22880c1018e2b1481e872f0eb61a0a063c1f106323ffc06080c7002d03f65e681f1002e149c5cb81c502560304063d3170fee1fec397875f278102762a984350a9901fe8fb8273099e035c3ef40758be60bdc18282a322e501be00b806f0a3a01d45cc8b930be2136a03acbc1002e10145e5406f97362f0c2028bce8083076c293850504b6042c23a881c807b14743409151172e2df498b87f30fea1fec36c875f0aee2d648e68a1b031a00f406287e317822f1c5e283cb09ea4d0201ec18d16fa147424a84a7178a2f1c33a843f09f2198421b8f050a963ca201cc1db22a2187c00b8039177e184c168803d094e3f045d986cf0cea44ca01ed15116f203145d18813068e2eca01cc1db0c3e005c309803d0072129c5fb8fc1036a0d642a58ef4807300f400b8613011a076c30f8527018a2f8c2028bff0a06153401c8bf71f820d646b383971dd100f600b8613060e076c8a8861f007a031403784cf04e6010201ec42b011a129c33a8fc1007a10e476e83831ae101be00b830703b6454430f8527018a153401c80418cea3f0401ec22317b6474411d403981ae47da00bcb3102e6260400b8b130072010401e91ff274e01bc1518c0f13fd01be9d3834313e1005e5898041007200f48ff81730502005c03782a3054a2baa037d3a700de2c1c8e18a8c80df01bc2e58af523862a2a037cb4523862a6200bc2810a0a149c34291c7266a005c7cc867d02cd00f60b98b3b12fa0fdc03789fb1526470c15182a515fe00f4577406f82e625f411792f28073010459b8173130247fc589804100de41a408f817300ea27fc0cb8527063a47fc18890c1019606c48348143073a4b8c34385050502075412f82b1035a03dc022803902e2302496f85db106a15842c98c3b07d501d61758b1f1606128c22c406f82e610ec8e28b37006a14042828287168227fc07e82850899010621f8b1302e6145c020861f00de0f5c27a83cb050e126c03a8b430d02183c98b87f30e9e33cc2a58d0c80eb010403783cb084e13d430f8517087e2c4c03a86810c1e4c5c673913880eb2d0c020c517162605cc834811f018e4714020860b2502197c03a82871ee21e547a28b4106ba2c9a03ad1c520d2047c293831d25c643043438517087e116c28080c5048e01fc24a8c7b0b4e11ac1e48c0b0f2a027437c8a0125e6260a020cb13018e4714834811f2182) (ReplayFast.packedGroup 6 0x13fc33f90c101820c74343818d002e149c28081510b060cf463d83c915761d843f080af0bc22eca057c63516e901763b38005073a149c18e805d075606ac8e28bbd012a28549ca80050a4e0c7401c9069012a2854259847d0d7a182c04c85f31575026627f82d11e910036022800c80bb00141ce91c5177a20ac18e8767012a285429380490ba611bc1ff809300b9025600285270a0a02bc83d809501321d9c18e836b20d220ac05386090ce23fbc3038165006a11ec23e80490d7a420c1d34165a0d2001404f85a7067a18140498e56812b001405783b30d82482c7cc82c1012a02c485881650369078e4f485f503c5024e0498bbc839b0ba418383230eae3e8c3aa872b042631ac3e181cd014608d496080e082bf34c40af8d2e846b17cc18282490eb61f3499d82e90eae3d143478fa3068212f425d87550cfe108c229821318d600bc3a4858f046a077c38785350c1a177a114c641241d035606a81aa82c3009413d8da282bf0b4c69441219d863b841588d74821b043409041499ad20a046b9412da5163e4a090cd291a620a8469540038006046a086c10d1c3e0ac4716410d85860bb470c41018b564b6a074c43b09560cea057c0050a0a149c06e80d7103902460028527021a00e2041c091029101fe94380e0809735c477d82c31db900b6292917e803727344ed8339139d001603f804b0106001411483f9003600b2002c0e9005a02bc12387ed0ebe00140af82e90242484c09640838202020c00282d48107040403f80af0096020c00282dd04ee0b6c8cc82a30fd20a1c197872703a617dc3de82e68107040403f808309ee02bc03f80e9000a05e419883408203020c057815f020200b4074816102120cb20b0c31302c102be01680af000a006e074801a815f0164025405d85a20c9200dc15f00360174057812c84770be41e741db84762eaa01ed1c50d7e14943f2843b022a00f40ed89d9148213f453c41db8a4a1afc3f281c1152e1afc29287e50382076c593426b894e011a0edc11509fa27fa01ec6bf0f7600f20e0d1a5074a2b3208ac6bf10720a2c08a417d89a2076a06dc1c104d501360be8505035e0b2c7f7818301b602c40e2804c85073a246fa82831e5501e61b78078804b0e3401242ed871e0092169c38b00490b462158024858b0e2401242c38706009215fc38100490aee1bf8024856b0df401242b186ee0092150c37500490a4e1b9802485030dc4012427b872e009213cc395004909ce1c8802484d710e485a403b85fa00ea0cec30b238503ee0ce80fa84cf0ed432241f989f607e20a9c2fb02a503d602a80f484b34e9c16840c3818603a2062c0c501d1005e00b8004828f051c9cf4007800e09ea12ac5970f35093e20f84c1083502468d18090848f0d7419a85670601090e93f8fd48477128c012405b9f52016c34e42338876023c031810b06aa1372117c48f09d1062e7e08d1f03124c520abc18b02ae0a1a0f9c02509123e4c0f94223804a176c1b281f2819f187c0a1806f1e29006600c8013019d080e10183c70049087e218802482f741e40bd835083e30d6401241ef89362eaa0d5c3c503560092024c3c1009200920f5c1f30049014e18480870eaa1d5c7a0805283cf0c1c341924d0b59045635f919b180a166c1d4831b0a06149430185a50e7a045435b8471261104d615f81ea80a7147c184805324f9029e86080cb0a4e30342828135014d00960128a7503ce2f3422f8b1e83cf009453a81e717820e9458f41e783e210e45cb91c514ea2b045e5830902c22f120f0cfc10022004c61c41db89b2153a03ac67100ea186c1848b6d16c213dc9d98aa280eb19c45b68b6109ee09640f0898b03b614140f78b5b154601d45a3833d03cd07be12c867116da101400b41db9316076c50241e78d822db412c85270ce2005c3f282ba83c32bcc12c852703c22d6c2c1803883c319c42028b6c83b72d8433892f30df21d5c5b68fd515e5027e8348061218101f604f82e2809b01f402641ab83b607840d581e71ac1073e2498b828397158c9e541478a0603a2088d32b20e22f5207ec34515ca17d45f040f58b6a4272066c59103bd022e6c386231b1500062dc800080a3014470440658a8a11da020d12f0c223e12002c00521820102002c00503de184c12a80c101160bc40328517043a073a045c00503de0954025807f050247fc11986350629019683480cd01960014025806504660bec068815280cb00141788517019a019406081ef04aa072c16280cb018200140f7861300fe09542f986d70ec224c4210842b0fd20c3416187cd062a18ac0a385d30115001603f8101060e0014043815e800b0174025807f00b2001427b84fb0601001602580f501fa01fc0808307000a044403a8405062d044617680e913d209e407a805901fa0cd413382a30fb5001602580e9043e27a402c8111066a1814002421f843e010207ec0fd0525087e03f85f302020c1c17680e924c2182c10f86930b661f8210fc04b022201fc27b821e800b1b140028520841f1b7497941eda46e172430e85e70801079e0f0837b1af107860ed81ab07220de46b141ab872a0e4c0d541db905e3b5c1cb83811db1071626790de838345dc60c41b58cea01bc01341b197a22dfc3308bd883270c240c94125942a04945d941ad878a0f1c03483370abe3ec20c9c2ed2569)))) (q (q (ReplayFast.packedGroup 6 0x11cc057404380ba0014143808d03120004006815701d6056403380f7023e01949a58fc9008601dc7d5814081df082409691150d6e4e742ad90830ca5019602e80dd050e02340028157000203fc7cc88390c0a018c03b405d800a0a1c046805d21f603f4302807702ad0176143800100b9018e30f825901ba003407c809302f215cc3408663031e073c14f83e90aee08c4239835b0eaa1d2410d8d9c80bb001430f800d063e096420885490a860374210808d0312055c075815900ce004407b811f0cea1b047cc800901363f2417e80430d4601dc21e80ed02a208bc069815502a6342413e8ca8808716948a182230b3e0842004c675028601bc0678d89057e3bca000c287011a00140068523094e06240ab813d00ba018c000850321f646f48af831f08760024099813d0da20194244807709c6169407791431f6e084402193450006175410a816880131f5c8778fbf0422157c2d28043240a051c0f24001850e023402e8005094e06240ab86050002154c21d86d100ee43bc0048d8681cf08442af81e480030a1c36086870c0a023402e8005094e062409e8157022e0004368807721de03360048d7b1ab20b4c6bf400980123b1c13d8eca80130bb40128f0c80031814143808d00ba396400284a70312055c03181330a46116c006843b237a071409584eb091612240a582030412000403c86e50dc63f1c7ad80cd0482046c0d4800900f5033607390771cce39ec01480cc81cf3a443508e68800318146a58d411a7609f40008aad14162c0c5c780e70b61052e88383a10421045e0ab9033090e01dc21d8689077e1764022833680ef1b4408b4063826604f400284a70a46023428280630736042c12d8def22be10ec06b8605069e175416486c100ee137c15b86bd090e045a02ec005094e0624099813d00ba0e6c07e405d800a129c0ab80f70312047c006805d09d6140c049817903c64e0418481a10dee3d0440c405d800a129c0ab80f70312047c00691bd0876035c0a090fb0c3e01740b2808382962c2c0418ab2829717d40a58a8e82cb081c51d405d84b2055c07b811f02a2034c02e415594b617d451c4153a7020c8c6a68ea50eb609ec8b0405d80ba29320a8d38102a202440d08f79055105469c084b702934acc1544141801a024c0bc81e327020c2419387550eae3d0437c912d037901f603e84e8822f03ec6b28d7b0526356207dc0f31d8e0afc75840f3804a0ac477340d59a960b1474840cb8ad6157c2d2805a817f3b3c6c282c51e0102de6428fc110120d9400880e10ad615a405f819503c102a61a786d1016d029e2c585911d7900de6fc93ad006e354a038cd1d03be1c3c38b8f5b053201c46908d3f1abe1e9c6a3409f99da37cc6b98edf19d639fc0158ec08133026475a82b51ab902661628148812328742fa89e880cb1e3c241848703e500e60c48157040603ac36640358b1a0aac33b87d2802f3a846a782b51d310036002806501221d9c006839d218203048e28039002e079c572861305a2090c71482c31a59003600280912182030403291c50ece005c01c8307006a4e0404c800d0a020cf404f80a713d2282c51982a30399029e19387570df24bcc56b808717dd027e4e3894912e20c1c498400d800a00e40488065006a471400b8307001a2b345f08087143900360028039012200d404c800d050d026686080cb181a100c2558047021e464a006c039006a4e0403280050122430406091c5002e0c1c006860b064e0c1c3aa87570e563d1481e805f86ba2b92006c15b00ca001404890c1019641a418e86870a4e4a047fc836d001a083414680d5094a151c63d930907a9003600285270122027c94081f700ca4714415876700be00348838157076a084202fc60500bd00d603280050122430406591c5105641a404f850520f6054c0538fef006a125430380f70b4e0cf4302805f012b2f6c5ea8be10ba22d6a048c0170072024404a842706663ce4172938124a22b3204ac0950c3e019471e4091812a187c04880050d82240430280f91e4502465738005002e00e404883191ffe03040f3409180720ba404889c9002e0c1c5c882a320221d6c3e68261013228d46078bf08133471c5f1409180ca024204ac613002d019600b8613000a035c21c843b216220d430f80df002e017669a805d1c623ee49e990ef09c209ec728405d85860ac472886451c4500e60028527012a285402e843b0872037c06b88350072187c0a190b103923d3418c80651a3e0554002806f0cea02646c48ef302f60ac47694065800a149c02e80d71e9a0b6421c843b00720a1c0e490b1106a050c30f8095142a065c04c80650a96076c72340658a063ea434f854f0b4a421c0e1806480bb017404a8a15000a149c30f8143013a054422e84ab02ca1b0407981b5022e149c18c8fff038e050405440f3800a149c02e809d0c3e050c0b285470d820544255845d012a28540da83191ffe071c065811701e60bf407d40f38d0a149c0cb825d01e6137c1ea82252201045e00283191ffe1a1434d907d24f203ee08b80fb1ba50596002852712021544281860501263c8a04cd395177a024c04c415180ba187c0a182d11c7902be6a68e9d056a3a5a056cabb174602b42138da480bb001402e91c5177a02bc0498095142a005c66c87e90e4e2aec0e98ba2815f001404a8a15177a) (q (ReplayFast.packedGroup 6 0x93c20b80c907962c9a00ed0ad22961af200bcbdb0bea0d6a009c2870002004400285050a9a14942a9804d041a080c1f286c08023000400282870022004c21d91bd0a06181400e8017041a393a00bc00d00020a740028011002610ec14391bd09d6140c00e802f2702018400b8605011e174c98682030356441c1b18fb7005101863aa87e106461a4c122402980ca189c67f8d011b0639bc74280790b0a00a42d7806080cb3bfc6708d6f19c64eb46fc8e7d0b5201e42c28061809e1b943718fc71eb61e940ef873f03ea4262017c287000200440098005087646f4281801d0c0a13ac0478bbd005e01843138e3a80c308ec34987e90f9a18c403084271419018634987e90f9a18c43f586dd0ee61f847a0800d00c2069407b8187023e07e45338b73081a103c1874061814602b2017c287000200440028013087646f4281801d0c0a395400bc005087646f42818017182a135426981c50a461ad40cc86b1026612241b0855b0c3a0abc11f85e91061005e002843b08b9004e00280110a46000414e8287001a004c28190fb237a037c06e80d7041a08140fe861f00c2005c0178db51a62380c07a871f05321d146ca402f9b5636047368dc70e8a1b947e381dd04963c6200bc287002e00bc7358dc51afa36a43a286e51f8e092c0ee8f10805f34bc6d98e0101ea1c7c14c87451b25005e13d802f1a2e005c692402f84f634d200bc2bb04f6096407a822702e2050c069871b27020c8c7e387551a56344469180170b0a00bc805926b24b6280a030c06500c209ec0af40619a5e0bb47648dbd1b42018473b406582be00946e18da71e1e0184741402582c200947668e791b7e018607a90270e89004e00280110a46000414e8287001a004c00e8605013a023410682af0016080c17986090da2442c0c380e1023e424406090930d7a0c0c030861b0ce20c8c3aa8f41037101867808f1b04e63c4a00ec005237a13ac14e800d012605e40f1938105661d543ab8f410df202340b740138022000414e8287001a037c302820d055e0bcc009809302f2078c18483210eaa1d5c7a086f9003a03dc40d8186803b4bb460f8acd03462ca2009c0cd0016004c09e8fbf0abe0d3200bc48100271b440c3401180020044143400b801634cc1618e2e80230abc04d800d14de2e8c58981091575002e6bf8f0d057e3baa001cfc1101201fa000c005050e00340468001000610ec2558f2f0312004c075800b077e06ac0ac859700220184119852a80070004143808d000a003400b8fe70026000c07f801d2762039c1b2405da51604b462440518c1218140498671017d0076005810b0309004e006818902ae01a400e4003800a0234028805d00ca026c3028fe7001a4ec47e08d1f215a0d940b382111e96004400981850ad20c7c0ec800318fe33ec3118d0e80cb181400280932296059c0378e5880bb001404684110a9615042a380b680a3001404684110a0600ac2a580438a8202da015c0cb06c9005e0008287011a00140068043015200ac0288503002e032c02e800f009226842ed400f8a06104429f800f05920b3c16386750c3e01bc0a18ef31da60ac46c4400f8a06032c7d4916f20e6421c327815d0cee003c2f2814f04720c7c03781431a120b8a02ec09b01863d7c0864017800a140c006808d015210442a585410d7e012418f86752286005c63f8e5900de026c17e81470c9e3d7c2b4805d030a041c0768265088e01f40ec405d801a019200bc0050d7e152c00680a9002e003402e80f7030a0196055908d01c1005e33a816500de063c0908017043e2c2c5cf8ab316e628345d2862502060a2417a81e880bb00349c086750552009c3ab81ff0df2068460f84f903610146015800d050e0014000808d008602a402e80490412080409680630a8206ec032809302f2078c04d9381004e0c24137832700a203dc3ab814103261be413f8c1f17090196046804903761b04104860500da1af49ce813700c901b604680492106401a032c0991e010176302802b001a0a1c0028001011a010c054853f0a96017403280679a6638841588e2e80cb0034002808d0152024c04d80ef0219018e69c8e27056238d202ec61f101a058a01bcd871de20ac4768402b800a000402181950a0a03fc01580dd0a7e152c7cc8def05920b1c30f860501ae018c6e48f23082a3bc2015c00501fe00341438001011a010c054849500920824100812d228601748e281bb00ca03dc0bb802b043e0252015cdf9006e027c053861b00e2063c1268df11966351c7498e8d005639d2032c0050a0a149402491c50376450c00681af05921af430580651bf2048416f81cf012615cc129829f1d3d019602491430ba6026430d8671043e063c1848acd00ca15cc2f981bf17ad019610f80d50c561f2c5f0807525322c9a02ec287000a0004046800d01520124096820101fe01748e086c11f220b4436a405d850e0014021808d001a00040548049228604b410080ff02ee041402e8f9100ca0344036825a80cb0014360861f01fe00040328f231de2102478140658d82073c04980f90ae60a0c14f83e90af601cc5f0405d87360b04036404380020a1c0468005001a06240ab80eb02b20044021807b250e069c208819501fe0cec292831f00ba02d404b82fe80bb001419d80890a4a181403b81cf012603e42b9829f07d2) (ReplayFast.packedGroup 6 0x46f4003800d001e06240c386d3041a082c03786751e3e3c1408d8629003239646a28822801f0014000802d028645fc0448501087204ac004808f237a001c9a1800d001e06ac7d6806906da08447d882ad02ea47f40ac806f019e038c7398de100663c9a007c20d03f63cba004c005087200b48bf8501237a039404d800f0ba64ec4046820d0112062408f801103ae0022008c005005a050c21c917f0a1a00345d480e10bda03040088139260e1c22008ca4714760874539400f800a003c06c808501b5003e0028501087246f4072809b005a06ac68f8189215a452c156814300de0b44782400b957617d45d1400381323b7c6b982b11d8100060008005050e02341568021001603fc11b800f09563f2400180110092080410491430026018c36082fd028e09a48458177052d004e255852526fa0c6c0b683a6802300142a58003055a12ac7e4808d00c5000e00284ab011a00841568fe700063f142328296801f00040058237000a03fc1208287011a0084156808123261b4c07b810f023e003c21d8013099a140c04e860502821a9400891fb050e0ab413a835507720e840a5857d051e396401180791a9635fc6c282a70b5618cc32e874280471b9c14c87470f7e0a9c0808ea680230efc3bb81aa801f001404680210da6464c68f800f0da207ac8a18076801f464c369811f001e4e0407b800d036602440088c1b064d00469c08091064e1d543ab8f410df206f460f8a78801f0014369811f011a0ab48c98081046e008400884cd001e004e0468005232610ec82091fb05fa441c9b94011800a464c040810f011a0ab43698021023e02340028011087602748fd86ab03590046046800f8da2062c00981ea801700141438001011a0084156800f0a4a002c63180110102055c87d88390aa6430c302804708760092008c001000a003c292800b18c6499c143808d00420ab4008809b032a14140118185246604141144011800a0a1c255800f0002002c933866b0a4a318c0468021002215140b390952106016c1a6809300cd0046002828709560004007800b24ce0ab404691c500a200ac1339107030a0a3c108400b800a00040078287011a008435f86050022024c00584ab0a96182433880511e02361413382791e35002e002800f0d7e0a1c000808d0042004404986050636149434382ad04ea02040988157005200ac06e801d042e002c98c8255041203ec6a58d151a7635646c28031224500ae04686d100a100a6046800502ae18140498c7f08760cec30486710cd200e408d8f011b0a36b41008209008a3a1c7388ecf009e20a2010c4a7027d0046002800f0a4a0a1c04d80e9000a00040078287013614140ca831b0a4a1a1c156808d002208041d3823d0ac2008401181850522041416584471bde13a405883d4804705dc1388fee8043004400282870002003c35f8605055a023404081571fc603f403b4011800a0a1c000809b08aa023400880811f8207aa008c005050e026c22a8505001e1494343808d0a9602dc024400f850e0004156808d000a003c01084ab094e09ac22a80110046152c3608049007e3f9c10840238022001414380010042003c13584ab08aa02340db86050052008c6c382ed1da1008e1438001001e0014010801104d606dc30280290c3e12ac22a808d01f2008c04582ed1da900a630f8f211e3a008c07c4011800a0a1c0008021001e09ac2558455094e0ab4046800d0ba608048a180110d82187c9d8803702f203e40118ef504c60a0476a40238c2205ca010c00f055a02340028081026204fc0ab809b0a0a0e6c0ea810b1bde0084166904101ae0284360817c801f0ab4046800f010204c409f8023000a10ec2a9808d02ae1b041cd86cd23f5008e04682ad001e055c09f86d300461b4468f81ea8047003c369811f011a0ab40ab813f0102003412a8fe30c3e050c0118a6f2286020c0798d82804b024c03b40239d923acc15f8d5a80273f8c046800d14de450c04180768023004c2df91fd0021004e2ed8f5f0396004612e82cb20ad003e0068005094e29bc0468b5117662aec5d18bbf1626146c2fa82ef0045000600282870002004425584a70306004c0128029041a00ac0028503001a471435f8113001d00ae00285030cea01bc015834d26de066c1c38f8b1cb2152c0178eef1e3e102477e402f8c52188c025402b800a140c006802f0a96003e015800e805f001428186850092010c0154029800a129c157809a804b004c143800100220a7401280290be2024c00682451466496c572402997c20a1c008800100260b84012c005094e0abc30281370c12395a00bc00d14dd004e1438001002206040c180050956003407f8fef23820374304820d0c0a004c00b861b1e023c6c13c8d84802f004c0088287000a12ac0008181238203fc0c18fef01ba11540288505035e0b94051829d06120c8c3ab8f4501e204445a0842315c9004e0088287000a12ac25380010302470407f81831fde037422a820d00920d5c0288505035e0b9424a829d001a073c0bc8573060a0c8c3aa87570f263d1400b851b025211a4088843f17dd0046000829d000a0a1c0068011009a004c210843b01ba035c7f78f991bde1b4430282e5041a07f406681eb039e024c0bc8357060a0c8c3aa87790052182c31186131c860a140128b291aae0f7c68940298a3e))) (q (q (ReplayFast.packedGroup 5 0x245d592f10dee1bec7a0878d05ae09445df8647018900260008b51175613e460e8b12800f00f4002400380023a547a087550006001c0008005001227a408a8ae715ae031c8e38acc801300041108e94800f000474a8f410eaa1c147a280070012223402f8acc80130c24000832b111a27a402c8aa2800f000474a8f410eaa000e175937a800300440098003001a00140038009001e29f425580010a0210e48de8495151229bc5208a8113b21a04185860f22ce0674135851903e210fc168818d09f21fcc14e806b1f2a1d3c52f85ed079208dc01d83fa8023003c0068a87001a001c00280090956003c001801113b1004e001800d001e27640048005000210e48e2800d000e003c2558a8700230b4452087f10c262932001c00f000a001c00484ab0002140421c91bd001a03fc8e39251181602ec009861b0c121b04164817f030203842a0801d04ae000c1e983ab21f248bc108400f800a001c00484ab0002140421c91bd001a00442a0800f01fe02f48e39251181602ec36082cb059205fc0c0817704ae03841e9922f0522017401a86bd2776420c1a9400f800a000421c800f002a471400bd381002e27a40b58a34802f0a5479c8b42802b003c9c08309000a001c00484ab05a2063c0008439002a0014003800909560b444f48a23146613dc0938056802b0a549bd8c6f0eaa07440298b40801f28540028007001212ac0008501087246f458983130192003c8e28bbd12622aea007c61305a2187c0074013887202f405d812e802300140008501087200242a88525000e12ac04482d11e0e184c0b9400f97662c4c0f880c91dba20246e04009934a26044b881a3001d001e002800700120002007c00d12b5001e0028001087214042a68007134a001c002852513924cb44a44007800a000400380ff000a10e48bf80150166034401680130022143428091bd001a022410c9193055e003c3c381890102047c33a8017028601bc6e58f0508163bca00bd38102910056002802d0872004c008917f0a1a038406082af0312047c09c8f410e161d543fc8005005a1ab49c0937a8027001421c812b0a020364047808502310046002917f0a1a00b421c800d0022038406080d309ca2932008c0050022028c05980170a0210e48de802d2702174c0069193055e034c07b8787031204ec08f80130ab227543f986f9033d004e53e843f2702004c0cf89e9139a273c4ed801b00821984205846c8027005437b40118166001421c81ab001f464c15791810f0d001e00280010a0210e48de800f0136001a007c005001310e42a9802d238e1b02003c005000200b40a1917f0112002404785010872) (ReplayFast.packedGroup 4 0x3cf439591b716de3fd435f831b0cde1e445b6860b0cfe0af2005c00f001200041518003001a002c5408a4d1482297c7fa84428017003c00480010546000c00581c1166e2a5c5818ff51f9e2d0a007c009001a06cc002800b001e070454b8b271f9e0a6c5a186bf1681003e5268a4114f21aec341400b801201649c0800d03660004151829d00060c9c3aa8f41095e003c5208a5f1f9e002c544400f801a000c00481b300b24e0419387551e8212bc00082a3053a029400b800b800a10e4280831b0cde1e448748fd9029a051405c81ec80130034537811d1575000e006800314de00140048a410366293498187551e7a4b5c01e8a88801300340018a4114de00040028a870be6002453c84fb0ca227640d98a4d068217dc15280a31ff62962004c00d0006290454385f314fa00345378a4105d200048b184f714b21a4c02c87eb041e2762001c0010a36000c0048bbd0016285427f81ef03222eaa005c00b00062aec0048bbd0be6000402c8b5122c62eaa005c0031746000c55d8009177a17cc22d8001000a2eac8b18b5100163fec50a81350249002e0018bab087e00245de84fb157617cc33f851b031e028c00740098006146c0c78005001228548e38f99022a2e8c00580a3177e1a045d5843f09ea003e8eb876d1825002655d800105ea)) (q (ReplayFast.packedGroup 3 0x1c00982b909ee004453e401380060034543801185d2002c00092130a3e1b843aa8f411fe62c0a001c00b000600340088a8115ba1b8459b401184ea00140078ff50d7e19bc3c8860b001a06cc0058011149a290454380870aea114c4ec8a7900b22962008c00b05661d547a080111fba2a5a008c00f001a06cc0088b410be6229427b8b308023002c15987550e561a9400681b30006084c115822d00aa009c33285b9003e1f62007c00b001a003c520819d1511003e0078a970c422b9a007c2b30eaa3d040ce826c8017000400482a5053a000c0ad800d000a06cc005855d04be2a8c52c8af30426063c174888d0eaa) (ReplayFast.packedGroup 1 0x9001e000c0058001001a001c5208aad152e048c5518005270223249094005801a29041848005022a0164572829b1599001e001800b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25191 : (runProg 6 (evenMask 217) (s25191,get4 s25191 0) p25191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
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
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h60 h64 h72 h80 h84 h87 h88 h96 h103 h106 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4054,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R Z5113 u87 87),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1974,Z5902,Z1974,Z1974⟩,⟨(R (R Z2782 u86 86) u120 120),(R (R Z7416 u16 16) u80 80),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4352 u86 86),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1377,(R (R Z5300 u60 60) u124 124),Z1377,Z1377⟩,⟨Z2230,(R (R Z6331 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7611 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z478,Z4616,Z478,Z478⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5527 u87 87),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u109 Z2357 109),Z6675,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3458,Z7809,Z3458,Z3458⟩⟩,⟨⟨Z607,(R (R (R Z4976 u60 60) u87 87) u124 124),Z607,Z607⟩,⟨Z1827,Z5675,Z1827,Z1827⟩,⟨(R u49 Z2524 49),Z6870,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4134 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1117 u24 24),(R Z5173 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2030,(R (R Z6043 u16 16) u80 80),Z2030,Z2030⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R Z7448 u16 16) u80 80),(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z244,(R (R (R Z4410 u60 60) u87 87) u124 124),Z244,Z244⟩,⟨Z1416,(R Z5438 u86 86),Z1416,Z1416⟩,⟨Z2255,Z6420,Z2255,Z2255⟩,⟨Z3208,Z7710,Z3208,Z3208⟩⟩,⟨⟨Z513,Z4687,Z513,Z513⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5549 u87 87),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2398 45),Z6771,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3506,(R Z7839 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R Z694 u16 16),(R Z5006 u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1847,(R Z5720 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2556 113),Z6994,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4195 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,(R (R (R Z5219 u60 60) u86 86) u124 124),Z1307,Z1307⟩,⟨Z2107,(R (R Z6234 u16 16) u80 80),Z2107,Z2107⟩,⟨(R u113 Z2933 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,(R Z4487 u106 106),Z300,Z300⟩,⟨(R u29 Z1475 29),(R (R (R Z5470 u60 60) u86 86) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),Z6536,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7745,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z550,(R Z4907 u87 87),Z550,Z550⟩,⟨Z1729,(R (R (R Z5584 u60 60) u87 87) u124 124),Z1729,Z1729⟩,⟨Z2467,Z6813,Z2467,Z2467⟩,Z3575⟩,⟨⟨Z750,Z5046,Z750,Z750⟩,⟨Z1867,(R (R Z5758 u60 60) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2604 113),Z7148,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4252,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1350,Z5256,Z1350,Z1350⟩,⟨Z2199,(R (R Z6311 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3018,(R (R Z7486 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4556,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u93 Z1498 93),(R (R (R Z5500 u60 60) u86 86) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z6609,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3341,Z7774,Z3341,Z3341⟩⟩,⟨⟨Z569,(R Z4953 u86 86),Z569,Z569⟩,⟨Z1799,(R (R (R Z5635 u60 60) u106 106) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2507 113),Z6849,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩,⟨⟨(R u84 Z923 84),(R Z5093 u86 86),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1945,(R (R Z5814 u60 60) u124 124),Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z7288,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4076,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z5132,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u39 Z1983 39),Z5980,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2786 u86 86) u120 120),(R (R Z7435 u16 16) u80 80),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨Z182,(R Z4362 u86 86),Z182,Z182⟩,⟨Z1386,(R (R Z5311 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2236,(R (R Z6336 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7631 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z491,(R Z4655 u106 106),Z491,Z491⟩,⟨(R u29 Z1556 29),(R (R Z5532 u87 87) u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2364 109),Z6694,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3464,(R Z7816 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R Z616 u80 80),Z4982,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1831,(R (R (R Z5690 u60 60) u106 106) u124 124),Z1831,Z1831⟩,⟨(R u49 Z2528 49),Z6879,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4152,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1169 u24 24),Z5178,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z2035 39),Z6140,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 Z2852 56),(R (R Z7453 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z264,(R Z4419 u87 87),Z264,Z264⟩,⟨(R u84 Z1441 84),(R (R Z5447 u86 86) u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2277,Z6434,Z2277,Z2277⟩,⟨(R Z3233 u64 64),(R Z7726 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z531,Z4702,Z531,Z531⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5557 u87 87),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2420 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3533,(R Z7851 u64 64),Z3533,Z3533⟩⟩,⟨⟨Z715,(R Z5011 u96 96),Z715,Z715⟩,⟨Z1851,(R (R Z5733 u96 96) u106 106),Z1851,Z1851⟩,⟨(R u49 Z2576 49),Z7018,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3756⟩⟩,⟨⟨⟨Z87,Z4216,Z87,Z87⟩,⟨Z1318,(R Z5226 u87 87),Z1318,Z1318⟩,⟨Z2146,Z6272,Z2146,Z2146⟩,⟨Z2965,(R (R Z7471 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4504 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1484 93),(R Z5475 u86 86),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2310 45),Z6544,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7750,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z556,(R (R Z4918 u60 60) u124 124),Z556,Z556⟩,⟨Z1751,Z5597,Z1751,Z1751⟩,⟨Z2475,Z6833,Z2475,Z2475⟩,Z3589⟩,⟨⟨(R Z774 u80 80),(R (R Z5055 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1871,(R (R Z5780 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2614 113),(R Z7166 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4322 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1354,(R (R Z5261 u96 96) u106 106),Z1354,Z1354⟩,⟨Z2211,(R (R Z6315 u16 16) u80 80),Z2211,Z2211⟩,⟨(R Z3024 u60 60),Z7517,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u1 Z420 1),Z4583,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1502 29),(R Z5508 u86 86),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),Z6616,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3357,Z7778,Z3357,Z3357⟩⟩,⟨⟨Z579,(R Z4957 u86 86),Z579,Z579⟩,⟨(R Z1814 u103 103),Z5645,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2511 113),Z6853,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3649⟩,⟨⟨Z953,(R (R (R Z5099 u60 60) u86 86) u124 124),Z953,Z953⟩,⟨Z1949,(R Z5842 u106 106),Z1949,Z1949⟩,⟨(R u113 Z2720 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4110 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1039 84),(R Z5142 u96 96),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u39 Z1989 39),Z6000,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2796 56),(R (R Z7440 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R Z4370 u87 87),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1407,(R (R Z5422 u86 86) u87 87),Z1407,Z1407⟩,⟨Z2240,(R (R Z6344 u16 16) u80 80),Z2240,Z2240⟩,⟨(R Z3181 u64 64),Z7692,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z502,(R (R (R Z4663 u60 60) u106 106) u124 124),Z502,Z502⟩,⟨(R u29 Z1566 29),(R (R Z5537 u87 87) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6716 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3489,Z7823,Z3489,Z3489⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4991 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1835,(R (R Z5706 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u49 Z2532 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4170,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),Z5186,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2042 56),Z6184,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7457 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u72 Z275 72),Z4451,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5453 u86 86),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6496,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3242,Z7736,Z3242,Z3242⟩⟩,⟨⟨Z541,(R (R Z4722 u60 60) u124 124),Z541,Z541⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z5569 u60 60) u87 87) u106 106) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,(R (R Z6787 u16 16) u80 80),Z2435,Z2435⟩,Z3542⟩,⟨⟨(R Z721 u80 80),(R (R Z5026 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1856,(R Z5738 u96 96),Z1856,Z1856⟩,⟨(R u49 Z2586 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4234,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1325,(R Z5234 u87 87),Z1325,Z1325⟩,⟨Z2156,Z6288,Z2156,Z2156⟩,⟨Z2990,(R (R Z7475 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z4527 u96 96) u106 106),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u93 Z1488 93),(R Z5480 u86 86),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6557,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3320,(R Z7762 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z560,(R Z4923 u87 87),Z560,Z560⟩,⟨Z1761,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1761,Z1761⟩,⟨(R Z2485 u80 80),Z6839,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5062 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1905 109),(R Z5796 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,(R (R Z7195 u16 16) u80 80),Z2626,Z2626⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4328 u86 86) u96 96),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1358,(R Z5266 u96 96),Z1358,Z1358⟩,⟨Z2218,(R (R Z6320 u16 16) u80 80),Z2218,Z2218⟩,⟨(R Z3046 u124 124),Z7558,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4595 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1506 29),(R Z5516 u87 87),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),Z6632,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3422,(R Z7790 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4963 u60 60) u86 86) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1819,Z5652,Z1819,Z1819⟩,⟨(R u113 Z2515 113),Z6859,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3674⟩,⟨⟨(R Z960 u20 20),(R Z5103 u87 87),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1961,(R (R (R Z5851 u60 60) u106 106) u124 124),Z1961,Z1961⟩,⟨(R u56 Z2748 56),Z7345,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4122,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R Z5147 u96 96),Z1101,Z1101⟩,⟨(R u39 Z1999 39),Z6016,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u39 Z2807 39),(R (R Z7444 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4398 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1411,(R (R Z5429 u86 86) u87 87),Z1411,Z1411⟩,⟨Z2244,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2244,Z2244⟩,⟨Z3196,Z7703,Z3196,Z3196⟩⟩,⟨⟨(R Z509 u106 106),(R Z4668 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1591 93),(R Z5542 u87 87),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2394 45),Z6739,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3498,Z7833,Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5000,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1839,(R Z5715 u96 96),Z1839,Z1839⟩,⟨(R u113 Z2552 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4180 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1286 93),(R Z5210 u86 86),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2071 72),Z6208,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u49 Z2907 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4460 u60 60) u124 124),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1471 29),(R (R Z5459 u86 86) u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2298 45),Z6520,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3260,Z7741,Z3260,Z3260⟩⟩,⟨⟨Z545,(R (R Z4727 u60 60) u124 124),Z545,Z545⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5575 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3566⟩,⟨⟨(R Z745 u16 16),(R Z5040 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1860,(R (R (R Z5744 u60 60) u96 96) u124 124),Z1860,Z1860⟩,⟨(R u49 Z2590 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4244 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1343,(R (R Z5244 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2162,(R (R Z6306 u16 16) u80 80),Z2162,Z2162⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7481 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u93 Z1492 93),(R (R Z5492 u86 86) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6586,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,Z7770,Z3333,Z3333⟩⟩,⟨⟨Z564,Z4932,Z564,Z564⟩,⟨(R u39 Z1770 39),(R (R Z5614 u60 60) u124 124),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2496 49),Z6843,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5070 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1936,(R Z5801 u106 106),Z1936,Z1936⟩,⟨(R u84 Z2670 84),Z7240,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3857⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4336 u86 86),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1365,(R (R Z5282 u60 60) u124 124),Z1365,Z1365⟩,⟨Z2223,(R (R Z6324 u16 16) u80 80),Z2223,Z2223⟩,⟨(R Z3050 u124 124),Z7591,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z460,(R (R Z4611 u60 60) u124 124),Z460,Z460⟩,⟨(R u29 Z1510 29),(R Z5522 u87 87),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),Z6668,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3452,Z7798,Z3452,Z3452⟩⟩,⟨⟨Z599,(R (R Z4968 u87 87) u96 96),Z599,Z599⟩,⟨Z1823,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2519 113),Z6863,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3680⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z5108 u87 87) u106 106),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1969,Z5862,Z1969,Z1969⟩,⟨Z2754,(R (R Z7403 u16 16) u80 80),Z2754,Z2754⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1024 84),(R Z5114 u87 87),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1975,Z5960,Z1975,Z1975⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R Z7417 u16 16) u80 80),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z176,(R (R (R Z4358 u60 60) u86 86) u124 124),Z176,Z176⟩,⟨Z1380,Z5302,Z1380,Z1380⟩,⟨Z2231,(R (R Z6333 u16 16) u80 80),Z2231,Z2231⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7612,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z483,Z4619,Z483,Z483⟩,⟨Z1553,(R (R (R Z5529 u60 60) u87 87) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z6676,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3460,(R Z7811 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z611,(R Z4977 u87 87),Z611,Z611⟩,⟨Z1828,(R (R Z5677 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2525 49),Z6874,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3688⟩⟩,⟨⟨⟨Z35,(R Z4146 u96 96),Z35,Z35⟩,⟨(R Z1119 u24 24),(R (R (R Z5175 u60 60) u106 106) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z2031 39),Z6092,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u56 Z2841 56),(R (R Z7449 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z247,(R (R (R Z4411 u60 60) u87 87) u124 124),Z247,Z247⟩,⟨Z1419,(R (R (R Z5440 u60 60) u86 86) u124 124),Z1419,Z1419⟩,⟨Z2257,Z6424,Z2257,Z2257⟩,⟨Z3209,(R Z7711 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z518,Z4688,Z518,Z518⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5550 u87 87),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2409 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3527,(R Z7845 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R Z695 u16 16),(R Z5007 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1848,(R (R (R Z5722 u60 60) u96 96) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2557 113),Z6995,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4198 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1309,(R Z5220 u86 86),Z1309,Z1309⟩,⟨(R u109 Z2121 109),Z6244,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z314,Z4492,Z314,Z314⟩,⟨(R u29 Z1476 29),(R Z5471 u86 86),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2304 45),Z6537,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7746,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z551,(R Z4910 u96 96),Z551,Z551⟩,⟨Z1730,(R (R (R Z5585 u60 60) u87 87) u124 124),Z1730,Z1730⟩,⟨Z2469,Z6829,Z2469,Z2469⟩,Z3581⟩,⟨⟨(R Z771 u80 80),(R (R Z5048 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1868,Z5760,Z1868,Z1868⟩,⟨(R u113 Z2605 113),Z7152,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4315 u86 86) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1351,Z5257,Z1351,Z1351⟩,⟨Z2203,(R (R Z6312 u16 16) u80 80),Z2203,Z2203⟩,⟨(R Z3021 u60 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z406,(R (R Z4578 u60 60) u124 124),Z406,Z406⟩,⟨(R u93 Z1499 93),(R Z5501 u86 86),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z6611,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3351,(R Z7775 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z573,(R Z4954 u86 86),Z573,Z573⟩,⟨Z1800,(R Z5636 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2508 113),Z6850,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩,⟨⟨(R u84 Z924 84),(R (R Z5095 u86 86) u106 106),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1946,(R (R Z5815 u60 60) u124 124),Z1946,Z1946⟩,⟨(R u113 Z2713 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4096 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z5135 u60 60) u124 124),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u39 Z1984 39),Z5988,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2787,(R (R Z7436 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u84 Z183 84),(R Z4363 u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1389,(R (R Z5418 u86 86) u87 87),Z1389,Z1389⟩,⟨Z2237,(R (R Z6341 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7688,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z496,(R Z4656 u106 106),Z496,Z496⟩,⟨(R u29 Z1557 29),(R (R Z5533 u87 87) u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2365 109),Z6696,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3465,(R Z7817 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4988 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1832,(R (R Z5695 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2529 49),(R Z6880 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4155,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1170 u24 24),(R (R Z5180 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6144,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7454 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z266,Z4435,Z266,Z266⟩,⟨Z1442,(R Z5449 u86 86),Z1442,Z1442⟩,⟨Z2286,Z6436,Z2286,Z2286⟩,⟨(R Z3234 u64 64),Z7733,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z533,Z4703,Z533,Z533⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5558 u87 87),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2421 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3536,(R Z7852 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5018 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1852,(R (R (R (R Z5735 u60 60) u96 96) u106 106) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2577 49),Z7023,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4218,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1321,(R Z5230 u87 87),Z1321,Z1321⟩,⟨Z2150,Z6276,Z2150,Z2150⟩,⟨(R Z2968 u60 60),(R (R Z7472 u16 16) u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u72 Z328 72),Z4507,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1485 93),(R Z5476 u86 86),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z6548,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3317,Z7754,Z3317,Z3317⟩⟩,⟨⟨Z557,Z4919,Z557,Z557⟩,⟨Z1757,(R (R Z5601 u96 96) u106 106),Z1757,Z1757⟩,⟨Z2478,Z6834,Z2478,Z2478⟩,Z3591⟩,⟨⟨Z776,Z5056,Z776,Z776⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5786 u60 60) u124 124),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2615 113),Z7168,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4323 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1355,(R Z5262 u96 96),Z1355,Z1355⟩,⟨Z2212,(R (R Z6316 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3038,Z7548,Z3038,Z3038⟩⟩,⟨⟨(R u65 Z434 65),Z4584,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1503 29),(R Z5509 u87 87),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z6617,Z2329,Z2329⟩,⟨Z3359,Z7782,Z3359,Z3359⟩⟩,⟨⟨Z580,(R (R Z4959 u86 86) u106 106),Z580,Z580⟩,⟨Z1815,Z5646,Z1815,Z1815⟩,⟨(R u113 Z2512 113),Z6856,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3660⟩,⟨⟨Z954,(R Z5100 u86 86),Z954,Z954⟩,⟨Z1950,(R (R (R Z5844 u60 60) u106 106) u124 124),Z1950,Z1950⟩,⟨(R u113 Z2726 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4111 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),(R Z5143 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1990 39),Z6004,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7441 u16 16) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4374 u87 87),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1408,(R (R Z5425 u86 86) u87 87),Z1408,Z1408⟩,⟨Z2241,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2241,Z2241⟩,⟨(R Z3182 u64 64),Z7697,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z506,(R (R (R Z4664 u60 60) u106 106) u124 124),Z506,Z506⟩,⟨(R u29 Z1567 29),(R (R (R (R Z5539 u60 60) u87 87) u96 96) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2385 45),Z6725,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3491,Z7824,Z3491,Z3491⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4993,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1836,(R Z5708 u96 96),Z1836,Z1836⟩,⟨(R u113 Z2549 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4177 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1266 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u56 Z2044 56),Z6192,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u49 Z2895 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4457 u60 60) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1468 29),(R (R Z5455 u86 86) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6503,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3243,Z7737,Z3243,Z3243⟩⟩,⟨⟨Z542,(R (R Z4723 u60 60) u124 124),Z542,Z542⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5570 u87 87) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2456 u64 64),(R (R Z6788 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3543⟩,⟨⟨Z722,Z5027,Z722,Z722⟩,⟨Z1857,(R (R (R Z5740 u60 60) u96 96) u124 124),Z1857,Z1857⟩,⟨(R u49 Z2587 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4235,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1327,(R Z5236 u96 96),Z1327,Z1327⟩,⟨Z2157,(R (R Z6295 u16 16) u80 80),Z2157,Z2157⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7477 u16 16) u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4534 u96 96),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1489 93),(R (R Z5488 u86 86) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6564,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,Z7764,Z3323,Z3323⟩⟩,⟨⟨Z561,Z4924,Z561,Z561⟩,⟨(R Z1762 u106 106),(R Z5606 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2486 u80 80),Z6840,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5066 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1906 109),(R Z5797 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,(R (R Z7198 u16 16) u80 80),Z2628,Z2628⟩,Z3843⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4331 u86 86),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1359,(R Z5267 u96 96),Z1359,Z1359⟩,⟨Z2219,(R (R Z6321 u16 16) u80 80),Z2219,Z2219⟩,⟨(R Z3047 u124 124),Z7562,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4596 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1507 29),(R (R (R Z5518 u60 60) u87 87) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),Z6637,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3427,Z7792,Z3427,Z3427⟩⟩,⟨⟨Z593,(R Z4964 u86 86),Z593,Z593⟩,⟨Z1820,(R Z5654 u96 96),Z1820,Z1820⟩,⟨(R u113 Z2516 113),Z6860,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3675⟩,⟨⟨(R u84 Z970 84),(R (R Z5104 u87 87) u96 96),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1962,(R Z5852 u106 106),Z1962,Z1962⟩,⟨(R u56 Z2749 56),Z7374,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4123,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R (R Z5154 u60 60) u124 124),Z1105,Z1105⟩,⟨(R u39 Z2000 39),Z6020,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7445 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4402 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1412,(R (R Z5430 u86 86) u87 87),Z1412,Z1412⟩,⟨Z2246,Z6408,Z2246,Z2246⟩,⟨Z3199,Z7707,Z3199,Z3199⟩⟩,⟨⟨(R Z510 u106 106),(R Z4671 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1592 93),(R (R Z5544 u87 87) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2395 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3500,Z7834,Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5001,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1840,(R Z5716 u96 96),Z1840,Z1840⟩,⟨(R u113 Z2553 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4183,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1287 93),(R (R Z5211 u86 86) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2074 72),Z6212,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2921 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4472 u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u29 Z1472 29),(R (R (R (R Z5461 u60 60) u86 86) u96 96) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),Z6524,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3261,Z7742,Z3261,Z3261⟩⟩,⟨⟨Z546,(R (R Z4728 u60 60) u124 124),Z546,Z546⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5576 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6801,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3570⟩,⟨⟨(R Z746 u16 16),(R Z5041 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1861,(R Z5746 u96 96),Z1861,Z1861⟩,⟨(R u49 Z2591 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4246,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1345,Z5249,Z1345,Z1345⟩,⟨Z2189,(R (R Z6307 u16 16) u80 80),Z2189,Z2189⟩,⟨(R Z2997 u106 106),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z392 72),(R (R (R Z4544 u60 60) u96 96) u124 124),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1493 93),(R (R Z5493 u86 86) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6587,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,Z7771,Z3335,Z3335⟩⟩,⟨⟨Z565,(R (R Z4934 u60 60) u124 124),Z565,Z565⟩,⟨(R u39 Z1782 39),(R (R Z5622 u60 60) u124 124),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2497 49),Z6844,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5072,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1937,(R (R Z5804 u60 60) u124 124),Z1937,Z1937⟩,⟨(R (R Z2675 u120 120) u124 124),Z7267,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4343 u86 86) u106 106),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1368,Z5283,Z1368,Z1368⟩,⟨Z2224,(R (R Z6326 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3051,Z7592,Z3051,Z3051⟩⟩,⟨⟨Z471,(R (R Z4612 u60 60) u124 124),Z471,Z471⟩,⟨(R u93 Z1532 93),(R Z5523 u87 87),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),(R Z6670 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3454,Z7804,Z3454,Z3454⟩⟩,⟨⟨Z601,(R Z4970 u87 87),Z601,Z601⟩,⟨Z1824,(R Z5662 u96 96),Z1824,Z1824⟩,⟨(R u113 Z2521 113),Z6864,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3682⟩,⟨⟨(R u84 Z1019 84),(R Z5109 u87 87),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1971,(R (R Z5866 u60 60) u124 124),Z1971,Z1971⟩,⟨Z2759,(R (R Z7404 u16 16) u80 80),Z2759,Z2759⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4065 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z5124 u60 60) u124 124),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1976,Z5964,Z1976,Z1976⟩,⟨(R (R Z2784 u86 86) u120 120),(R (R Z7421 u16 16) u80 80),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z178 72),(R (R (R Z4359 u60 60) u86 86) u124 124),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1381,(R (R Z5304 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2232,(R (R Z6334 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7623,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z486,(R Z4651 u106 106),Z486,Z486⟩,⟨(R u29 Z1554 29),(R Z5530 u87 87),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),Z6680,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3462,Z7813,Z3462,Z3462⟩⟩,⟨⟨(R Z612 u80 80),(R Z4978 u87 87),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1829,Z5678,Z1829,Z1829⟩,⟨(R u49 Z2526 49),Z6875,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4147 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1160,(R Z5176 u106 106),Z1160,Z1160⟩,⟨(R u39 Z2032 39),Z6134,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 Z2843 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z255,(R (R (R Z4412 u60 60) u87 87) u124 124),Z255,Z255⟩,⟨Z1425,(R Z5441 u86 86),Z1425,Z1425⟩,⟨Z2273,Z6428,Z2273,Z2273⟩,⟨Z3211,Z7714,Z3211,Z3211⟩⟩,⟨⟨Z519,(R (R Z4699 u60 60) u124 124),Z519,Z519⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5553 u87 87),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2411 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3528,(R Z7847 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z696,(R (R (R Z5009 u60 60) u96 96) u124 124),Z696,Z696⟩,⟨Z1849,(R Z5724 u96 96),Z1849,Z1849⟩,⟨(R u113 Z2558 113),Z7011,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4203,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1311,(R Z5221 u86 86),Z1311,Z1311⟩,⟨(R u109 Z2122 109),Z6252,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R (R Z7469 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u39 Z315 39),Z4495,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1477 29),(R Z5472 u86 86),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z6540,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7748,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z554,Z4912,Z554,Z554⟩,⟨Z1735,(R Z5586 u87 87),Z1735,Z1735⟩,⟨Z2472,Z6830,Z2472,Z2472⟩,Z3582⟩,⟨⟨(R Z772 u80 80),Z5050,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1869,(R (R (R Z5771 u60 60) u106 106) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2612 113),Z7154,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4318 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1352,(R Z5258 u96 96),Z1352,Z1352⟩,⟨Z2209,(R (R Z6313 u16 16) u80 80),Z2209,Z2209⟩,⟨(R Z3022 u60 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4579 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1500,(R (R (R Z5506 u60 60) u86 86) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z6612,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,Z7776,Z3352,Z3352⟩⟩,⟨⟨Z574,(R (R Z4955 u86 86) u96 96),Z574,Z574⟩,⟨(R Z1812 u103 103),(R (R Z5640 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2509 113),Z6851,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3641⟩,⟨⟨(R Z934 u86 86),(R Z5096 u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1947,Z5816,Z1947,Z1947⟩,⟨(R u113 Z2714 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4100,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R Z5139 u96 96),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u39 Z1985 39),Z5992,(R u39 Z1985 39),(R u39 Z1985 39)⟩,⟨(R u56 Z2791 56),(R (R Z7437 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R Z4364 u86 86),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1396,(R (R Z5419 u86 86) u87 87),Z1396,Z1396⟩,⟨Z2238,(R (R Z6342 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3158,Z7689,Z3158,Z3158⟩⟩,⟨⟨Z497,(R (R (R Z4661 u60 60) u106 106) u124 124),Z497,Z497⟩,⟨(R u29 Z1564 29),(R (R (R Z5535 u87 87) u96 96) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,(R Z6697 u64 64),Z2382,Z2382⟩,⟨Z3467,Z7818,Z3467,Z3467⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4989,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1833,(R (R Z5699 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4156,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1172 u24 24),Z5182,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6154,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z267,(R Z4443 u106 106),Z267,Z267⟩,⟨(R u84 Z1447 84),(R (R (R Z5451 u60 60) u86 86) u124 124),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6440,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3235 u64 64),Z7734,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z536,Z4705,Z536,Z536⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5566 u87 87) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2424 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3538⟩,⟨⟨(R Z719 u80 80),(R Z5022 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1853,(R (R Z5736 u96 96) u106 106),Z1853,Z1853⟩,⟨(R u49 Z2578 49),Z7028,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4219,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1322,(R (R (R Z5232 u60 60) u87 87) u124 124),Z1322,Z1322⟩,⟨Z2151,Z6280,Z2151,Z2151⟩,⟨(R Z2970 u60 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4519 u96 96),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1486 93),(R (R (R Z5478 u60 60) u86 86) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6552,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,Z7755,Z3318,Z3318⟩⟩,⟨⟨Z558,Z4920,Z558,Z558⟩,⟨(R Z1759 u106 106),(R Z5602 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2483 u80 80),Z6835,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3594⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5059 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5787 u60 60) u124 124),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2616 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3829⟩⟩,⟨⟨⟨Z139,(R (R Z4326 u86 86) u96 96),Z139,Z139⟩,⟨Z1356,(R Z5263 u96 96),Z1356,Z1356⟩,⟨Z2215,(R (R Z6318 u16 16) u80 80),Z2215,Z2215⟩,⟨Z3043,Z7553,Z3043,Z3043⟩⟩,⟨⟨(R u65 Z440 65),Z4587,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1504 29),(R Z5511 u87 87),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),Z6619,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3372,Z7783,Z3372,Z3372⟩⟩,⟨⟨Z581,(R Z4960 u86 86),Z581,Z581⟩,⟨(R Z1817 u103 103),(R (R Z5650 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2513 113),Z6857,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3671⟩,⟨⟨(R Z957 u20 20),(R Z5101 u86 86),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1951,(R Z5846 u106 106),Z1951,Z1951⟩,⟨Z2734,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2734,Z2734⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4112 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1996 39),Z6008,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2801 39),(R (R Z7442 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4378 u87 87) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1409,(R (R Z5426 u86 86) u87 87),Z1409,Z1409⟩,⟨Z2242,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2242,Z2242⟩,⟨Z3183,Z7699,Z3183,Z3183⟩⟩,⟨⟨(R Z507 u106 106),(R Z4666 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1568 29),(R (R Z5540 u87 87) u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2386 45),Z6726,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3493,Z7828,Z3493,Z3493⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4995 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1837,(R Z5712 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4178 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1267 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2067,Z6200,Z2067,Z2067⟩,⟨(R u49 Z2901 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z282,(R (R Z4458 u60 60) u124 124),Z282,Z282⟩,⟨(R u29 Z1469 29),(R (R (R Z5457 u86 86) u96 96) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6512,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3246,Z7738,Z3246,Z3246⟩⟩,⟨⟨Z543,(R (R Z4724 u60 60) u124 124),Z543,Z543⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5571 u87 87) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2457 u16 16),(R (R Z6789 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3563⟩,⟨⟨Z724,Z5028,Z724,Z724⟩,⟨Z1858,(R Z5741 u96 96),Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4242 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1330,(R Z5240 u106 106),Z1330,Z1330⟩,⟨Z2158,(R (R Z6300 u16 16) u80 80),Z2158,Z2158⟩,⟨(R Z2994 u124 124),(R (R Z7479 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4535 u96 96),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u93 Z1490 93),(R (R Z5489 u86 86) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6580,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3325,(R Z7765 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z562,(R Z4926 u96 96),Z562,Z562⟩,⟨(R Z1763 u106 106),(R Z5607 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2487 u80 80),Z6841,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5067,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1920 u103 103),(R (R (R Z5799 u60 60) u106 106) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7200 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3850⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4334 u86 86),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1360,(R (R Z5274 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2220,(R (R Z6322 u16 16) u80 80),Z2220,Z2220⟩,⟨(R Z3048 u124 124),Z7580,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z455,Z4602,Z455,Z455⟩,⟨(R u29 Z1508 29),(R Z5520 u87 87),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),Z6648,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3434,(R Z7793 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z594,(R Z4965 u86 86),Z594,Z594⟩,⟨Z1821,(R (R Z5656 u96 96) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2517 113),Z6861,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3677⟩,⟨⟨(R u84 Z971 84),(R Z5105 u87 87),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1963,(R (R Z5860 u60 60) u124 124),Z1963,Z1963⟩,⟨(R u56 Z2750 56),(R Z7396 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4124,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R Z5162 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u39 Z2001 39),Z6024,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R Z7446 u16 16) u80 80),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4403 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1413,(R (R Z5432 u86 86) u96 96),Z1413,Z1413⟩,⟨Z2249,Z6412,Z2249,Z2249⟩,⟨Z3205,Z7708,Z3205,Z3205⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4683 u60 60) u124 124),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1595 93),(R Z5545 u87 87),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6766,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3503,(R Z7836 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z671,(R Z5003 u96 96),Z671,Z671⟩,⟨Z1845,(R (R Z5718 u96 96) u106 106),Z1845,Z1845⟩,⟨(R u113 Z2554 113),Z6988,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4187,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1293 93),(R Z5213 u86 86),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z6220,Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z291,Z4475,Z291,Z291⟩,⟨(R u29 Z1473 29),(R (R Z5462 u86 86) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2301 45),Z6528,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3263,Z7743,Z3263,Z3263⟩⟩,⟨⟨Z547,Z4731,Z547,Z547⟩,⟨Z1712,(R (R (R Z5578 u60 60) u87 87) u124 124),Z1712,Z1712⟩,⟨(R (R Z2461 u16 16) u64 64),Z6809,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3572⟩,⟨⟨(R Z747 u16 16),Z5042,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1865,(R (R (R Z5750 u60 60) u96 96) u124 124),Z1865,Z1865⟩,⟨(R u113 Z2602 113),Z7130,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4247,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1347,Z5253,Z1347,Z1347⟩,⟨Z2197,(R (R Z6309 u16 16) u80 80),Z2197,Z2197⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7484 u16 16) u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4547 u96 96),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u93 Z1494 93),(R (R (R Z5496 u60 60) u86 86) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z6588,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3337,Z7772,Z3337,Z3337⟩⟩,⟨⟨Z567,Z4935,Z567,Z567⟩,⟨(R u39 Z1783 39),Z5623,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2505 49),Z6845,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3618⟩,⟨⟨(R Z906 u20 20),(R Z5090 u86 86),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1940,(R (R Z5808 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u49 Z2682 49),(R Z7271 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4350 u86 86),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1369,(R (R (R Z5295 u60 60) u106 106) u124 124),Z1369,Z1369⟩,⟨Z2225,(R (R Z6328 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3105,Z7607,Z3105,Z3105⟩⟩,⟨⟨Z472,Z4614,Z472,Z472⟩,⟨(R u93 Z1533 93),(R (R Z5525 u87 87) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),(R Z6672 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3455,Z7806,Z3455,Z3455⟩⟩,⟨⟨Z605,(R Z4973 u87 87),Z605,Z605⟩,⟨Z1825,(R (R Z5669 u60 60) u124 124),Z1825,Z1825⟩,⟨Z2522,Z6865,Z2522,Z2522⟩,Z3683⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R Z5110 u87 87),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1972,(R (R Z5867 u60 60) u124 124),Z1972,Z1972⟩,⟨Z2768,(R (R Z7409 u16 16) u80 80),Z2768,Z2768⟩,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4066 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R Z5127 u96 96),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u39 Z1978 39),Z5968,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R Z2785 u86 86),(R (R Z7434 u16 16) u80 80),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u72 Z180 72),(R (R (R Z4360 u60 60) u86 86) u124 124),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1383,(R (R Z5310 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2235,(R (R Z6335 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7624,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z488,(R Z4654 u106 106),Z488,Z488⟩,⟨(R u29 Z1555 29),(R Z5531 u87 87),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),Z6692,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3463,(R Z7814 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R Z613 u80 80),(R Z4980 u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1830,(R Z5687 u106 106),Z1830,Z1830⟩,⟨(R u49 Z2527 49),(R Z6877 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4148 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,(R Z5177 u106 106),Z1167,Z1167⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6138,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 Z2846 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z256,(R Z4415 u87 87),Z256,Z256⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5442 u86 86),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2275,Z6432,Z2275,Z2275⟩,⟨(R Z3232 u64 64),Z7718,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z522,(R (R Z4700 u60 60) u124 124),Z522,Z522⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5556 u60 60) u87 87) u124 124),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2412 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3531,Z7849,Z3531,Z3531⟩⟩,⟨⟨Z714,(R Z5010 u96 96),Z714,Z714⟩,⟨Z1850,(R (R Z5732 u96 96) u106 106),Z1850,Z1850⟩,⟨Z2575,Z7016,Z2575,Z2575⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4215,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1316,(R (R Z5224 u87 87) u96 96),Z1316,Z1316⟩,⟨(R Z2133 u106 106),Z6260,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2946,(R (R Z7470 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z317,(R (R Z4503 u60 60) u124 124),Z317,Z317⟩,⟨(R u29 Z1483 29),(R (R Z5474 u86 86) u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2309 45),Z6541,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7749,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z555,Z4916,Z555,Z555⟩,⟨Z1736,(R (R Z5595 u60 60) u124 124),Z1736,Z1736⟩,⟨Z2473,Z6831,Z2473,Z2473⟩,Z3585⟩,⟨⟨(R Z773 u80 80),(R (R Z5054 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1870,(R (R Z5776 u60 60) u124 124),Z1870,Z1870⟩,⟨(R u113 Z2613 113),Z7159,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4319 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1353,(R Z5259 u96 96),Z1353,Z1353⟩,⟨Z2210,(R (R Z6314 u16 16) u80 80),Z2210,Z2210⟩,⟨(R Z3023 u60 60),Z7496,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4580 u60 60) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1501 29),(R (R (R Z5507 u60 60) u86 86) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z6613,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3355,Z7777,Z3355,Z3355⟩⟩,⟨⟨Z575,(R Z4956 u86 86),Z575,Z575⟩,⟨(R Z1813 u103 103),(R (R Z5644 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2510 113),Z6852,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3642⟩,⟨⟨Z936,(R Z5097 u86 86),Z936,Z936⟩,⟨Z1948,(R (R (R Z5840 u60 60) u106 106) u124 124),Z1948,Z1948⟩,⟨(R u113 Z2719 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5141 u96 96) u106 106),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u39 Z1987 39),Z5996,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7439 u16 16) u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4367 u86 86),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1406,(R (R (R Z5420 u86 86) u87 87) u96 96),Z1406,Z1406⟩,⟨Z2239,(R (R Z6343 u16 16) u80 80),Z2239,Z2239⟩,⟨(R Z3180 u64 64),Z7691,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z499,(R (R (R Z4662 u60 60) u106 106) u124 124),Z499,Z499⟩,⟨(R u29 Z1565 29),(R (R Z5536 u87 87) u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),(R Z6698 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3488,Z7819,Z3488,Z3488⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4990,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1834,(R (R Z5705 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2531 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4164 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,(R (R Z5184 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2041,Z6156,Z2041,Z2041⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7456 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z270 u8 8),Z4450,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u84 Z1453 84),(R Z5452 u86 86),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2290 u106 106),Z6444,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3237,Z7735,Z3237,Z3237⟩⟩,⟨⟨Z539,Z4707,Z539,Z539⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5567 u87 87) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2433 u103 103),(R (R Z6786 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3540⟩,⟨⟨(R Z720 u80 80),Z5023,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1855,(R (R Z5737 u96 96) u106 106),Z1855,Z1855⟩,⟨(R u49 Z2579 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4227 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1323,(R Z5233 u87 87),Z1323,Z1323⟩,⟨Z2152,Z6284,Z2152,Z2152⟩,⟨Z2979,(R (R Z7474 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4520 u96 96),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u93 Z1487 93),(R Z5479 u86 86),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6556,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3319,Z7760,Z3319,Z3319⟩⟩,⟨⟨Z559,(R Z4922 u86 86),Z559,Z559⟩,⟨(R Z1760 u106 106),(R Z5603 u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2484 u80 80),Z6837,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5061,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5788,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2617 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3830⟩⟩,⟨⟨⟨Z141,(R (R Z4327 u86 86) u96 96),Z141,Z141⟩,⟨Z1357,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1357,Z1357⟩,⟨Z2217,(R (R Z6319 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3044,Z7557,Z3044,Z3044⟩⟩,⟨⟨(R u65 Z441 65),Z4588,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1505 29),(R Z5515 u87 87),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z6620,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3417,Z7785,Z3417,Z3417⟩⟩,⟨⟨Z585,(R Z4961 u86 86),Z585,Z585⟩,⟨Z1818,(R (R Z5651 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2514 113),Z6858,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3672⟩,⟨⟨(R Z959 u20 20),(R Z5102 u87 87),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1960,(R (R (R Z5850 u60 60) u106 106) u124 124),Z1960,Z1960⟩,⟨Z2743,Z7323,Z2743,Z2743⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4116,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5146 u96 96),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u39 Z1998 39),Z6012,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u39 Z2804 39),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4387 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1410,(R (R (R (R Z5428 u60 60) u86 86) u87 87) u124 124),Z1410,Z1410⟩,⟨Z2243,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2243,Z2243⟩,⟨Z3195,Z7701,Z3195,Z3195⟩⟩,⟨⟨(R Z508 u106 106),(R Z4667 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1569 29),(R (R Z5541 u87 87) u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6733 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3495,(R Z7832 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4999 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1838,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2551 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4179 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),(R (R Z5208 u86 86) u87 87),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2069 72),Z6204,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u49 Z2902 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4459 u60 60) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1470 29),(R (R Z5458 u86 86) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),Z6516,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3258,(R Z7740 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z544,(R (R Z4726 u60 60) u124 124),Z544,Z544⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5574 u60 60) u87 87) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6791 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3564⟩,⟨⟨Z741,(R (R (R Z5039 u60 60) u106 106) u124 124),Z741,Z741⟩,⟨Z1859,(R Z5742 u96 96),Z1859,Z1859⟩,⟨(R u49 Z2589 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4243 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1341,Z5242,Z1341,Z1341⟩,⟨Z2159,(R (R Z6305 u16 16) u80 80),Z2159,Z2159⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z7480 u16 16) u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u93 Z1491 93),(R (R (R (R Z5491 u60 60) u86 86) u106 106) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6584,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3331,Z7769,Z3331,Z3331⟩⟩,⟨⟨Z563,(R Z4930 u106 106),Z563,Z563⟩,⟨Z1765,Z5612,Z1765,Z1765⟩,⟨(R u49 Z2490 49),Z6842,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5068,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1924,(R Z5800 u106 106),Z1924,Z1924⟩,⟨(R u84 Z2664 84),Z7211,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3854⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4335 u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1362,Z5280,Z1362,Z1362⟩,⟨Z2222,(R (R Z6323 u16 16) u80 80),Z2222,Z2222⟩,⟨(R Z3049 u124 124),Z7590,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z459,Z4603,Z459,Z459⟩,⟨(R u29 Z1509 29),(R (R Z5521 u87 87) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z6664,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3451,Z7797,Z3451,Z3451⟩⟩,⟨⟨Z595,(R Z4967 u87 87),Z595,Z595⟩,⟨Z1822,(R Z5658 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2518 113),(R Z6862 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3679⟩,⟨⟨(R Z988 u87 87),(R Z5106 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1966,(R (R Z5861 u60 60) u124 124),Z1966,Z1966⟩,⟨Z2751,(R (R Z7400 u16 16) u80 80),Z2751,Z2751⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4130 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1116 u24 24),Z5163,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z2002 39),Z6036,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R Z7447 u16 16) u80 80),(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4409 u60 60) u87 87) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1414,(R Z5434 u86 86),Z1414,Z1414⟩,⟨Z2253,Z6416,Z2253,Z2253⟩,⟨Z3207,Z7709,Z3207,Z3207⟩⟩,⟨⟨Z512,(R (R Z4684 u60 60) u124 124),Z512,Z512⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R (R Z5548 u60 60) u87 87) u124 124),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6770,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3505,Z7838,Z3505,Z3505⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5005 u96 96) u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1846,(R Z5719 u96 96),Z1846,Z1846⟩,⟨(R u113 Z2555 113),(R Z6991 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4194 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1304,(R Z5217 u86 86),Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z6228,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4479,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u29 Z1474 29),(R (R Z5466 u86 86) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),Z6533,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3293,Z7744,Z3293,Z3293⟩⟩,⟨⟨Z548,(R Z4906 u86 86),Z548,Z548⟩,⟨Z1723,(R Z5580 u87 87),Z1723,Z1723⟩,⟨Z2466,Z6810,Z2466,Z2466⟩,Z3574⟩,⟨⟨(R Z748 u16 16),(R (R Z5044 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1866,(R (R (R Z5751 u60 60) u96 96) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2603 113),Z7131,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4248,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1349,(R (R Z5255 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2198,(R (R Z6310 u16 16) u80 80),Z2198,Z2198⟩,⟨Z2999,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z4551 u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u93 Z1495 93),(R Z5497 u86 86),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6596,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,Z7773,Z3339,Z3339⟩⟩,⟨⟨Z568,(R (R Z4952 u86 86) u87 87),Z568,Z568⟩,⟨Z1789,(R Z5633 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2506 113),Z6848,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩,⟨⟨(R Z907 u20 20),(R (R Z5091 u86 86) u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1943,Z5809,Z1943,Z1943⟩,⟨Z2705,Z7283,Z2705,Z2705⟩,Z3868⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4351 u86 86),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1370,(R Z5296 u106 106),Z1370,Z1370⟩,⟨Z2229,(R (R Z6330 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7609,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z475,Z4615,Z475,Z475⟩,⟨(R u93 Z1536 93),(R Z5526 u87 87),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2339 45),Z6673,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3456,Z7808,Z3456,Z3456⟩⟩,⟨⟨Z606,(R Z4974 u87 87),Z606,Z606⟩,⟨Z1826,(R Z5673 u106 106),Z1826,Z1826⟩,⟨(R u49 Z2523 49),Z6869,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3684⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R (R Z5112 u60 60) u87 87) u124 124),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1973,(R (R Z5872 u60 60) u124 124),Z1973,Z1973⟩,⟨(R Z2781 u120 120),(R (R Z7412 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25191 ok25191)
