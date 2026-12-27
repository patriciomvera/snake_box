import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s20441 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371756724247253647390) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384971407) (lf 8781713111068560949270) (lf 131403384971407) (lf 131403384971407)) (lf 16980353237) (lf 3539291)) (node (node (lf 42332338626565) (lf 9297969755648862617644) (lf 42332338626565) (lf 42332338626565)) (lf 1414164371881738282) (lf 16577798375) (lf 10201096216)) (node (node (lf 117108257235091) (lf 1144019866924613686) (lf 117108257235091) (lf 117108257235091)) (lf 1026937276696404162) (lf 139104664330421) (lf 1144013272338382900)) (node (node (lf 10773348923200854310916) (lf 127552476479496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5839167571) (lf 3408159) (lf 95667175669776))) (node (node (node (lf 2483101701) (lf 10603823134) (lf 2483101701) (lf 2483101701)) (node (lf 97318524526737) (lf 1704016) (lf 97318524526737) (lf 97318524526737)) (lf 14967038111) (lf 3449251)) (node (node (lf 1140973575) (lf 123156845821996) (lf 1140973575) (lf 1140973575)) (lf 499757) (lf 15638012073) (lf 963877533244899358)) (node (node (lf 47832447049751) (lf 12885524544) (lf 47832447049751) (lf 47832447049751)) (lf 44535120453641) (lf 2023657) (lf 116559171977292)) (node (node (lf 1035920284480454790) (lf 114358605185036) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 102762974726246480931749908) (lf 3178801) (lf 7084261376612771282968))) (node (node (node (lf 2617368583) (lf 864786797241565230) (lf 2617368583) (lf 2617368583)) (node (lf 16308936883) (lf 129754184122416) (lf 16308936883) (lf 16308936883)) (lf 1925351) (lf 734170311808974864)) (node (node (lf 783713206245908614) (lf 11677564974) (lf 783713206245908614) (lf 783713206245908614)) (lf 4228309023) (lf 138554371817644) (lf 1376419)) (node (node (lf 1261021641035644936) (lf 139651399532616) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1044949476249747592) (lf 140204243271902) (lf 1144030864524427348)) (node (node (lf 11745468587) (lf 90169483231246) (lf 11745468587) (lf 11745468587)) (lf 103367511432038389123694614) (lf 3375425) (lf 105563317338136))) (node (node (node (lf 84122371432583) (lf 1144019869743693888) (lf 84122371432583) (lf 84122371432583)) (node (lf 11437512784544503578662) (lf 130857722298476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15638241477) (lf 1134996725959720976)) (node (node (lf 114908697043081) (lf 7822320306140008218676) (lf 114908697043081) (lf 114908697043081)) (lf 106115624304816) (lf 16443662515) (lf 1144008874291871788)) (node (node (lf 1288081174635470870) (lf 138553498501216) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 12322920481182422974478) (lf 3547567) (lf 17047249022)) (node (node (lf 8707709976289488486564) (lf 130851816718356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1827027) (lf 3375445) (lf 92369580376094)))) (node (node (node (node (lf 1335429) (lf 1008893184392478750) (lf 1335429) (lf 1335429)) (node (lf 8781442908838841073806) (lf 96768163708966) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 8523620447) (lf 3490145)) (node (node (lf 5167489029) (lf 8265006130714777223212) (lf 5167489029) (lf 5167489029)) (lf 1564851) (lf 16040911047) (lf 1144003925751349272)) (node (node (lf 810731505810817156) (lf 622646) (lf 810731505810817156) (lf 810731505810817156)) (lf 1026937276495052932) (lf 69826975031351) (lf 548918)) (node (node (lf 125906229502117) (lf 6493893502061884063756) (lf 125906229502117) (lf 125906229502117)) (lf 14295916691) (lf 3522847) (lf 9664118800))) (node (node (node (lf 9463472261) (lf 8265105202209998159902) (lf 9463472261) (lf 9463472261)) (node (lf 106114751766697) (lf 1998964) (lf 106114751766697) (lf 106114751766697)) (lf 123709958095056) (lf 3441021)) (node (node (lf 3154370575) (lf 864786790262161454) (lf 3154370575) (lf 3154370575)) (lf 12953559213) (lf 15906726059) (lf 1134993975838007326)) (node (node (lf 118208171548823) (lf 117660629778496) (lf 118208171548823) (lf 118208171548823)) (lf 12101424440460528091144) (lf 8389566573) (lf 622659)) (node (node (lf 128104447402121) (lf 107761535320076) (lf 128104447402121) (lf 128104447402121)) (lf 1098999269653364932) (lf 3424565) (lf 810740302104395800))) (node (node (node (lf 13355786375) (lf 12080971828) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 130855037943876) (lf 64324987412517) (lf 64324987412517)) (lf 1990891) (lf 92369916657680)) (node (node (lf 26939175854093) (lf 123156980039726) (lf 26939175854093) (lf 26939175854093)) (lf 8523341855) (lf 8523735143) (lf 139649252352126)) (node (node (lf 10268893333) (lf 15033172044) (lf 10268893333) (lf 10268893333)) (lf 44535388921925) (lf 1148553160883421374) (lf 1135024762163740739)) (node (node (lf 1417261) (lf 108861181181966) (lf 1417261) (lf 1417261)) (lf 1108007568553951382) (lf 3522881) (lf 9371846792941266337816))) (node (node (node (lf 92919001391241) (lf 1144024267790205000) (lf 92919001391241) (lf 92919001391241)) (lf 1482921) (lf 15906676901) (lf 92369916723224)) (node (node (lf 936828446616682632) (lf 963869282075770932) (lf 936828446616682632) (lf 936828446616682632)) (lf 680003) (lf 68727329169461) (lf 954858789453594670)) (node (node (lf 122056462221454) (lf 78074452492296) (lf 122056462221454) (lf 122056462221454)) (lf 5436448841) (lf 3375377) (lf 7379382255796850196496)) (node (node (lf 8707709976289488437388) (lf 114359142055956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6510321749) (lf 3539285) (lf 1134999475678314526)))) (node (node (node (node (lf 1335431) (lf 7896071241543333707806) (lf 1335431) (lf 1335431)) (node (lf 35737416622125) (lf 1441840) (lf 35737416622125) (lf 35737416622125)) (lf 6376054815) (lf 3309923)) (node (node (lf 774698310208405636) (lf 954857684640301100) (lf 774698310208405636) (lf 774698310208405636)) (lf 1548349) (lf 15503777959) (lf 810737553727979550)) (node (node (lf 954862087049461892) (lf 15033172022) (lf 954862087049461892) (lf 954862087049461892)) (lf 963880284776317062) (lf 17114783975) (lf 139646432993334)) (node (node (lf 1368103) (lf 6051198665889813790732) (lf 1368103) (lf 1368103)) (lf 1744981) (lf 3326251) (lf 9664299024))) (node (node (node (lf 10000375941) (lf 9371954882630858309662) (lf 10000375941) (lf 10000375941)) (node (lf 864788446912544936) (lf 108862657576996) (lf 864788446912544936) (lf 864788446912544936)) (lf 15101313232) (lf 3359103)) (node (node (lf 96216999387271) (lf 1144009971319881774) (lf 96216999387271) (lf 96216999387271)) (lf 16980091053) (lf 68726792478797) (lf 107214464679988)) (node (node (lf 711652314142883974) (lf 138551351017536) (lf 711652314142883974) (lf 711652314142883974)) (lf 128106595147913) (lf 139104597409980) (lf 139646433067075)) (node (node (lf 128104447385737) (lf 8781713105571002810380) (lf 128104447385737) (lf 128104447385737)) (lf 1098999269653250196) (lf 3408183) (lf 7822203197156533583896))) (node (node (node (lf 11208417415) (lf 138549740404790) (lf 11208417415) (lf 11208417415)) (node (lf 11363716796102272647188) (lf 129755660517446) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1990819) (lf 89619861782544)) (node (node (lf 10035389073414974177288) (lf 12080037940) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12819226783) (lf 139654017663206) (lf 864785697394393132)) (node (node (lf 156134677839884) (lf 123159530176596) (lf 156134677839884) (lf 156134677839884)) (lf 59928551661581) (lf 8389402689) (lf 15033983072)) (node (node (lf 26941055082509) (lf 82473304375316) (lf 26941055082509) (lf 26941055082509)) (lf 778333) (lf 3391821) (lf 116558433779736))) (node (node (node (lf 7379454313395251101828) (lf 15033761888) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1581209) (lf 9003074085041038983332) (lf 810737553325326360)) (node (node (lf 14161207443) (lf 123157382692916) (lf 14161207443) (lf 14161207443)) (lf 1728707) (lf 139104664576213) (lf 98966985687092)) (node (node (lf 303139) (lf 107761266884616) (lf 303139) (lf 303139)) (lf 5436416017) (lf 3424537) (lf 774711504548495376)) (node (node (lf 26941189316623) (lf 129752439291926) (lf 26941189316623) (lf 26941189316623)) (lf 6241820749) (lf 3473751) (lf 7084333437505344225310)))) (node (node (node (node (lf 1335443) (lf 7896107270340352737310) (lf 1335443) (lf 1335443)) (node (lf 1369129474381430828) (lf 1605700) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 15101321431) (lf 3342697)) (node (node (lf 94567463469188) (lf 1144008871808434220) (lf 94567463469188) (lf 94567463469188)) (lf 8389140541) (lf 1621353597059760200) (lf 86866519416862)) (node (node (lf 30238650343447) (lf 900825483691229248) (lf 30238650343447) (lf 30238650343447)) (lf 1646665) (lf 140204310323415) (lf 12885450816)) (node (node (lf 96218610196615) (lf 82472767504396) (lf 96218610196615) (lf 96218610196615)) (lf 64327135043605) (lf 3359023) (lf 123154966773776))) (node (node (node (lf 13221798021) (lf 864785697729937452) (lf 13221798021) (lf 13221798021)) (node (lf 864788446778294416) (lf 129753513033766) (lf 864788446778294416) (lf 864788446778294416)) (lf 1925349) (lf 3473791)) (node (node (lf 6420178585566483398790) (lf 109962840309806) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 4362592303) (lf 139104127590573) (lf 116559508168788)) (node (node (lf 963857191877664902) (lf 9298113886230101524552) (lf 963857191877664902) (lf 963857191877664902)) (lf 128107132035209) (lf 2089087) (lf 14227767363)) (node (node (lf 8560081976655523119240) (lf 114358739402766) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12618104422856248672326) (lf 3391803) (lf 1008889885857595416))) (node (node (node (lf 1122313) (lf 963875884648546368) (lf 1122313) (lf 1122313)) (node (lf 16443154597) (lf 129756331606096) (lf 16443154597) (lf 16443154597)) (lf 7047258149) (lf 963849490866397200)) (node (node (lf 97316511015049) (lf 7896071253637961613364) (lf 97316511015049) (lf 97316511015049)) (lf 4362575921) (lf 1144045712696983726) (lf 11544059948)) (node (node (lf 1279072875734794252) (lf 123159664394326) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 100344827939109294114947084) (lf 3326211) (lf 16912449603)) (node (node (lf 90671650296583557193433100) (lf 114359142055956) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 680011) (lf 3359055) (lf 9371954879332323426328))) (node (node (node (lf 909820592747806859) (lf 8264925065921484406828) (lf 909820592747806859) (lf 909820592747806859)) (lf 499763) (lf 7047274535) (lf 954852741401444376)) (node (node (lf 5704458261) (lf 105558217064502) (lf 5704458261) (lf 5704458261)) (lf 46734412128261) (lf 16443547861) (lf 12080930868)) (node (node (lf 1368227) (lf 129751499767816) (lf 1368227) (lf 1368227)) (lf 15034097864) (lf 3473693) (lf 11275468816)) (node (node (lf 61026049777679) (lf 114359276273686) (lf 61026049777679) (lf 61026049777679)) (lf 761933) (lf 3391835) (lf 9297942726354516951070))))) (node (node (node (node (node (lf 1106053) (lf 900806791724974110) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 96768029491236) (lf 131403384938639) (lf 131403384938639)) (lf 1826911) (lf 3318163)) (node (node (lf 3020038157) (lf 11543167020) (lf 3020038157) (lf 3020038157)) (lf 1564861) (lf 15638257863) (lf 13087473688)) (node (node (lf 99516071190661) (lf 963880277192015926) (lf 99516071190661) (lf 99516071190661)) (lf 954873085387358340) (lf 9298262528114529304756) (lf 10939367478)) (node (node (lf 99517413531813) (lf 129751499767816) (lf 99517413531813) (lf 99517413531813)) (lf 7718215763) (lf 3440927) (lf 9297942718657935556624))) (node (node (node (lf 4630585349) (lf 7896161313535881281566) (lf 4630585349) (lf 4630585349)) (node (lf 106114751783081) (lf 129756331606096) (lf 106114751783081) (lf 106114751783081)) (lf 17114587295) (lf 3187075)) (node (node (lf 25840603766799) (lf 138550008840236) (lf 25840603766799) (lf 25840603766799)) (lf 8389107757) (lf 1049465172316979368) (lf 10940039198)) (node (node (lf 87421443301523) (lf 1135012667535753280) (lf 87421443301523) (lf 87421443301523)) (lf 57729259986953) (lf 2007273) (lf 116553870311491)) (node (node (lf 1035923583015338118) (lf 1146892) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 134704470319301) (lf 3211569) (lf 7379409281792660979736))) (node (node (node (lf 9597689991) (lf 11678318638) (lf 9597689991) (lf 9597689991)) (node (lf 1089970077883973778) (lf 108864805060676) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1990887) (lf 684626312694005776)) (node (node (lf 783713206178758790) (lf 8265096203806836424750) (lf 783713206178758790) (lf 783713206178758790)) (lf 8523341879) (lf 1135037413930598572) (lf 1376323)) (node (node (lf 153933305790484) (lf 14227767372) (lf 153933305790484) (lf 153933305790484)) (lf 1044949476249731208) (lf 140204243271870) (lf 14362632278)) (node (node (lf 11611234443) (lf 96766553096206) (lf 11611234443) (lf 11611234443)) (lf 135804116066455) (lf 3408193) (lf 9371810764144247308312))) (node (node (node (lf 110511187370119) (lf 954873083440300104) (lf 110511187370119) (lf 110511187370119)) (lf 11437512784544503578646) (lf 15638241445) (lf 1134986279256612880)) (node (node (lf 114910844559501) (lf 109963242962996) (lf 114910844559501) (lf 114910844559501)) (lf 565315) (lf 16577880243) (lf 810743601377476654)) (node (node (lf 1288081174635470862) (lf 139653010145376) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 12322920488879407054862) (lf 3211529) (lf 1144052852273938499)) (node (node (lf 8707655931444491223180) (lf 134150351650836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1728715) (lf 3391829) (lf 864783498035593246)))) (node (node (node (node (lf 1597573) (lf 10603642910) (lf 1597573) (lf 1597573)) (node (lf 8781505959783715651726) (lf 129753513033766) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 6510338079) (lf 3514795)) (node (node (lf 5167751181) (lf 105564659515436) (lf 5167751181) (lf 5167751181)) (lf 1564843) (lf 16040911015) (lf 1143997876692082712)) (node (node (lf 954846693886673028) (lf 14227767350) (lf 954846693886673028) (lf 954846693886673028)) (lf 1630279) (lf 13798732086116386390102) (lf 1597494)) (node (node (lf 125905692565637) (lf 78074720927756) (lf 125905692565637) (lf 125905692565637)) (lf 16309215443) (lf 3178789) (lf 864770298393133072))) (node (node (node (lf 10000343173) (lf 117658348077086) (lf 10000343173) (lf 10000343173)) (node (lf 97318390276241) (lf 2015350) (lf 97318390276241) (lf 97318390276241)) (lf 123709958095056) (lf 3473789)) (node (node (lf 87420906365067) (lf 963865983540707374) (lf 87420906365067) (lf 87420906365067)) (lf 16980123837) (lf 16040943819) (lf 1144003926154002462)) (node (node (lf 118207768879239) (lf 9298122889031309770816) (lf 118207768879239) (lf 118207768879239)) (lf 114912455614661) (lf 14020088509751603462204) (lf 1597516)) (node (node (lf 11879653541) (lf 108861046964236) (lf 11879653541) (lf 11879653541)) (lf 990909030104334484) (lf 3473717) (lf 11275534360))) (node (node (node (lf 10134610055) (lf 1144013272673927220) (lf 10134610055) (lf 10134610055)) (node (lf 64324987297813) (lf 134153572876356) (lf 64324987297813) (lf 64324987297813)) (lf 1925315) (lf 774698305241579536)) (node (node (lf 26939175854089) (lf 138550143057966) (lf 26939175854089) (lf 26939175854089)) (lf 12953575599) (lf 8523735087) (lf 783720904101576748)) (node (node (lf 10268893321) (lf 16912449612) (lf 10268893321) (lf 10268893321)) (lf 44535388921869) (lf 8523849825) (lf 1144031961552699459)) (node (node (lf 26941055131685) (lf 127552879132686) (lf 26941055131685) (lf 26941055131685)) (lf 1108003719927611542) (lf 3547567) (lf 10201169944))) (node (node (node (lf 110511187435657) (lf 1376332) (lf 110511187435657) (lf 110511187435657)) (lf 1482905) (lf 16443547845) (lf 107213659242520)) (node (node (lf 936845489248256136) (lf 12080218164) (lf 936845489248256136) (lf 936845489248256136)) (lf 1614019) (lf 16980549875) (lf 11678277678)) (node (node (lf 122058542669974) (lf 78074452492296) (lf 122058542669974) (lf 122058542669974)) (lf 6510223437) (lf 3408145) (lf 7822104113566684741648)) (node (node (lf 1433647) (lf 130851816718356) (lf 1433647) (lf 1433647)) (lf 6510321741) (lf 3359063) (lf 774706000950558750)))) (node (node (node (node (lf 1597575) (lf 8265006123018195828766) (lf 1597575) (lf 1597575)) (node (lf 26941189365777) (lf 129754184122416) (lf 26941189365777) (lf 26941189365777)) (lf 1040479) (lf 3342691)) (node (node (lf 79174300680324) (lf 963864884029259820) (lf 79174300680324) (lf 79174300680324)) (lf 4362575925) (lf 9076870068535266164902) (lf 89620801306654)) (node (node (lf 954862087250813060) (lf 1144037459110920246) (lf 954862087250813060) (lf 954862087250813060)) (lf 1035937878814244998) (lf 17114783959) (lf 954868679756505152)) (node (node (lf 30239724199943) (lf 6493920523659648335884) (lf 30239724199943) (lf 30239724199943)) (lf 64327135158341) (lf 3391789) (lf 1143993478645645328))) (node (node (node (lf 11074117765) (lf 138549069316126) (lf 11074117765) (lf 11074117765)) (node (lf 797232803100295312) (lf 129753378816036) (lf 797232803100295312) (lf 797232803100295312)) (lf 15101296848) (lf 3383707)) (node (node (lf 96217938927759) (lf 8265006131814288850990) (lf 96217938927759) (lf 96217938927759)) (lf 1135012671898681516) (lf 68726792429645) (lf 11275624502)) (node (node (lf 7895918115861830975622) (lf 139650862661696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 128107132035269) (lf 139104597278908) (lf 963886874261880899)) (node (node (lf 11879653513) (lf 82472901722126) (lf 11879653513) (lf 11879653513)) (lf 1761367) (lf 3424567) (lf 95667712540696))) (node (node (node (lf 13355901063) (lf 139649252048950) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025196665124454420) (lf 130855172161606) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1597603) (lf 79169938022416)) (node (node (lf 10035389090457605750796) (lf 1144013269854765108) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 17114325167) (lf 131407344877742) (lf 94568939356204)) (node (node (lf 156136825323532) (lf 9371954912317672259668) (lf 156136825323532) (lf 156136825323532)) (lf 100344827939109294114947140) (lf 211114689265760) (lf 1135030262339436640)) (node (node (lf 59926672416805) (lf 96766955749396) (lf 59926672416805) (lf 59926672416805)) (lf 761931) (lf 3440973) (lf 8265105198911463276568))) (node (node (node (lf 7379454317793297612932) (lf 16912810108) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1384601) (lf 1892455) (lf 89620398653464)) (node (node (lf 945853788350218387) (lf 9371954894725486215220) (lf 945853788350218387) (lf 945853788350218387)) (lf 1613893) (lf 16980549861) (lf 98966985867316)) (node (node (lf 319523) (lf 108860778528776) (lf 319523) (lf 319523)) (lf 6510223377) (lf 3375389) (lf 783718703803252752)) (node (node (lf 61026184060967) (lf 8707601875600417259542) (lf 61026184060967) (lf 61026184060967)) (lf 8389369941) (lf 3490135) (lf 7895990176750040891422)))) (node (node (node (node (lf 1597587) (lf 109961766567966) (lf 1597587) (lf 1597587)) (node (lf 1369121227842879504) (lf 127556503011396) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 17114603743) (lf 3285391)) (node (node (lf 94567664820356) (lf 116559775957036) (lf 94567664820356) (lf 94567664820356)) (lf 4094074925) (lf 15638257865) (lf 954852741804097566)) (node (node (lf 47830836387863) (lf 7896107289032050409536) (lf 47830836387863) (lf 47830836387863)) (lf 57729259987013) (lf 1144050111280365782) (lf 13087801408)) (node (node (lf 127005338443943) (lf 8707538819708075819020) (lf 127005338443943) (lf 127005338443943)) (lf 12544308438262509879364) (lf 3408175) (lf 138548129792016))) (node (node (node (lf 1006706695) (lf 94569274900524) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 107763951239216) (lf 3691421747) (lf 3691421747)) (lf 1990885) (lf 3506559)) (node (node (lf 711647915559436422) (lf 9371846805035894243374) (lf 711647915559436422) (lf 711647915559436422)) (lf 4362592287) (lf 138554371817700) (lf 117659019796566)) (node (node (lf 963857191810515078) (lf 117661166649416) (lf 963857191810515078) (lf 963857191810515078)) (lf 1044949476249747652) (lf 8523800687) (lf 14228676692)) (node (node (lf 1400875) (lf 1163278) (lf 1400875) (lf 1400875)) (lf 12617996332616565440534) (lf 3506491) (lf 10200989720))) (node (node (node (lf 40133852274697) (lf 1008911880922333248) (lf 40133852274697) (lf 40133852274697)) (node (lf 16443154581) (lf 130855843250256) (lf 16443154581) (lf 16443154581)) (lf 6778560549) (lf 10939924496)) (node (node (lf 114908697059465) (lf 8265006135112823734324) (lf 114908697059465) (lf 114908697059465)) (lf 1441187619047702576) (lf 7986913395) (lf 11543273516)) (node (node (lf 1302559) (lf 138552827412566) (lf 1302559) (lf 1302559)) (lf 100344827939109294114897932) (lf 3449251) (lf 16913031292)) (node (node (lf 90673421238059478307651596) (lf 1212436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1558297154291384394) (lf 3408207) (lf 138548666662936))) (node (node (node (lf 1155085) (lf 95669054717996) (lf 1155085) (lf 1155085)) (lf 499755) (lf 7449927719) (lf 954846689523949592)) (node (node (lf 46732801155093) (lf 954868679756480566) (lf 46732801155093) (lf 46732801155093)) (lf 125908377215173) (lf 16443547829) (lf 12080144436)) (node (node (lf 1400995) (lf 96766150443016) (lf 1400995) (lf 1400995)) (lf 14027391120) (lf 3490077) (lf 7084324422609508073488)) (node (node (lf 91277957943850287122169870) (lf 8707800033984021921814) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1024093) (lf 3440987) (lf 7896017198347805163550))))) (node (node (node (node (node (lf 1138821) (lf 86866519310366) (lf 1138821) (lf 1138821)) (node (lf 7010555477762724118670) (lf 114360215797796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 6510338135) (lf 3375457)) (node (node (lf 5167521805) (lf 864785691555921964) (lf 5167521805) (lf 5167521805)) (lf 1548467) (lf 15638257831) (lf 1134996726496591896)) (node (node (lf 117108257235077) (lf 13422362678) (lf 117108257235077) (lf 117108257235077)) (lf 1026930679425286276) (lf 2023543) (lf 116559171977270)) (node (node (lf 125905692598437) (lf 5534662810227242549260) (lf 125905692598437) (lf 125905692598437)) (lf 5704933395) (lf 3473695) (lf 7822230214356251344912))) (node (node (node (lf 2483134469) (lf 116558836432926) (lf 2483134469) (lf 2483134469)) (node (lf 97318524493969) (lf 1900648) (lf 97318524493969) (lf 97318524493969)) (lf 1843297) (lf 3219847)) (node (node (lf 2080514063) (lf 139649520484396) (lf 2080514063) (lf 2080514063)) (lf 1024061) (lf 16040960235) (lf 10603749406)) (node (node (lf 118207768879251) (lf 7896161332227578953792) (lf 118207768879251) (lf 118207768879251)) (lf 57729259970569) (lf 16510779624) (lf 117653516156995)) (node (node (lf 11879653543) (lf 129751768203276) (lf 11879653543) (lf 11879653543)) (lf 134705007206597) (lf 3375413) (lf 8264852997332330070040))) (node (node (node (lf 10134560903) (lf 900818892795478068) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 8781541999571487998020) (lf 1482805) (lf 1482805)) (lf 1892547) (lf 734173610343907344)) (node (node (lf 1187857) (lf 116559910174766) (lf 1187857) (lf 1187857)) (lf 4228243487) (lf 138554371768492) (lf 1597608)) (node (node (lf 153933305774088) (lf 1144030862041055308) (lf 153933305774088) (lf 153933305774088)) (lf 630859) (lf 140204243140798) (lf 14362001475)) (node (node (lf 15772000427) (lf 107761669537806) (lf 15772000427) (lf 15772000427)) (lf 1108007568553951430) (lf 3440961) (lf 7822320290746845429784))) (node (node (node (lf 84122371432581) (lf 13423149128) (lf 84122371432581) (lf 84122371432581)) (lf 12953493673) (lf 16443613413) (lf 1143993478645571600)) (node (node (lf 114910844559497) (lf 9298059832039456702516) (lf 114910844559497) (lf 114910844559497)) (lf 581699) (lf 1108019665060905138) (lf 95668450803758)) (node (node (lf 10551960982613777367054) (lf 139654889193596) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 12322920488879407022094) (lf 3293449) (lf 6346364587667236257808)) (node (node (lf 8707709976289488486540) (lf 8781442893991406600212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 122060556353738) (lf 3424597) (lf 92369580556318)))) (node (node (node (node (lf 1138823) (lf 1144001175226859550) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715618958) (lf 130853024677926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 778327) (lf 3539297)) (node (node (lf 95117487743115) (lf 9298023798844391161900) (lf 95117487743115) (lf 95117487743115)) (lf 1466539) (lf 16577781959) (lf 107213659291678)) (node (node (lf 954862087250813074) (lf 1008923970718318646) (lf 954862087250813074) (lf 954862087250813074)) (lf 5839069255) (lf 17114783987) (lf 138549404860470)) (node (node (lf 8412526040113757855906) (lf 5534689831825006821388) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14430134419) (lf 3195173) (lf 105562780467216))) (node (node (node (lf 11074084997) (lf 9371909846634584522782) (lf 11074084997) (lf 11074084997)) (node (lf 106114751766673) (lf 129757942218856) (lf 106114751766673) (lf 106114751766673)) (lf 15101313244) (lf 3506557)) (node (node (lf 96216999387275) (lf 1008901980485500974) (lf 96216999387275) (lf 96216999387275)) (lf 12685058221) (lf 16040943787) (lf 1144001175226966046)) (node (node (lf 118208171532435) (lf 123158187999296) (lf 118208171532435) (lf 118208171532435)) (lf 128107132035271) (lf 139104664527069) (lf 138546787221571)) (node (node (lf 11342749833) (lf 9002947933666353479692) (lf 11342749833) (lf 11342749833)) (lf 1098999269653364884) (lf 3506485) (lf 94568200896536))) (node (node (node (lf 11208351879) (lf 105564391079990) (lf 11208351879) (lf 11208351879)) (node (lf 11363464594523139899412) (lf 114362497499206) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1925283) (lf 783705504496336912)) (node (node (lf 26939175837705) (lf 139649654702126) (lf 26939175837705) (lf 26939175837705)) (lf 12953575583) (lf 140203773485231) (lf 810742501865848876)) (node (node (lf 10268876937) (lf 17046683724) (lf 10268876937) (lf 10268876937)) (lf 42336231399437) (lf 8523849793) (lf 15033720928)) (node (node (lf 59926403964965) (lf 129751902421006) (lf 59926403964965) (lf 59926403964965)) (lf 1108007568553853078) (lf 3408201) (lf 1143997876692156440))) (node (node (node (lf 6198790635083801870468) (lf 14228455508) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12953395353) (lf 16443547813) (lf 774708756306296856)) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (lf 1630403) (lf 16443662549) (lf 11677491246)) (node (node (lf 122058542669966) (lf 8707538817509052563464) (lf 122058542669966) (lf 122058542669966)) (lf 5436448785) (lf 3457297) (lf 83572547584016)) (node (node (lf 26941189349415) (lf 90170020102166) (lf 26941189349415) (lf 26941189349415)) (lf 8389402717) (lf 3408215) (lf 94568603549726)))) (node (node (node (node (lf 1204363) (lf 105563719991326) (lf 1204363) (lf 1204363)) (node (lf 35737416622097) (lf 130853695766576) (lf 35737416622097) (lf 35737416622097)) (lf 778271) (lf 3260777)) (node (node (lf 774698310208405636) (lf 1008900880974053420) (lf 774698310208405636) (lf 774698310208405636)) (lf 4362575917) (lf 1908841) (lf 86865915330590)) (node (node (lf 1237015) (lf 16912449590) (lf 1237015) (lf 1237015)) (lf 8486466154191170060422) (lf 16577781975) (lf 12885426211)) (node (node (lf 56628540203047) (lf 7674512144379207122956) (lf 56628540203047) (lf 56628540203047)) (lf 46734814781461) (lf 3457325) (lf 116557896908816))) (node (node (node (lf 13221601413) (lf 139648580960286) (lf 13221601413) (lf 13221601413)) (node (lf 864788446912544912) (lf 107763280150566) (lf 864788446912544912) (lf 864788446912544912)) (lf 106994141370981130044981282) (lf 3408255)) (node (node (lf 96217938911371) (lf 105564793733166) (lf 96217938911371) (lf 96217938911371)) (lf 1564735) (lf 68726792233005) (lf 13087604790)) (node (node (lf 963857191877664914) (lf 13422395464) (lf 963857191877664914) (lf 963857191877664914)) (lf 114912455598217) (lf 139104060407996) (lf 1008922875703066708)) (node (node (lf 15637815465) (lf 91268994875406) (lf 15637815465) (lf 15637815465)) (lf 65426781003799) (lf 3506487) (lf 7379508360984463310872))) (node (node (node (lf 13356032135) (lf 105564391178304) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950764670996) (lf 9076870049835984470086) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 8929278100447367282850) (lf 954842291477438480)) (node (node (lf 79724190736521) (lf 864790089602433076) (lf 79724190736521) (lf 79724190736521)) (lf 17114325151) (lf 139654017663150) (lf 954857689941966892)) (node (node (lf 156136825651220) (lf 138552693194836) (lf 156136825651220) (lf 156136825651220)) (lf 100344237589254090412032012) (lf 3162371) (lf 1135030264486920288)) (node (node (lf 59926672416781) (lf 107762072190996) (lf 59926672416781) (lf 59926672416781)) (lf 778323) (lf 3457357) (lf 117657945423896))) (node (node (node (lf 9597722763) (lf 17047027838) (lf 9597722763) (lf 9597722763)) (lf 105565197238424) (lf 7449944167) (lf 83567380447256)) (node (node (lf 1220629) (lf 138550545711156) (lf 1220629) (lf 1220629)) (lf 46734412161093) (lf 16980549845) (lf 954862087988478004)) (node (node (lf 352291) (lf 1114120) (lf 352291) (lf 352291)) (lf 53331750395921) (lf 3391773) (lf 864783497096069136)) (node (node (lf 61026184060943) (lf 8707610882799672016918) (lf 61026184060943) (lf 61026184060943)) (lf 761941) (lf 3539287) (lf 8264925058224903012382)))) (node (node (node (node (lf 7158066364012550996100) (lf 954849988058906654) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524526761) (lf 1622086) (lf 97318524526761) (lf 97318524526761)) (lf 15101321375) (lf 3482023)) (node (node (lf 1171471) (lf 9371900847131911159852) (lf 1171471) (lf 1171471)) (lf 499765) (lf 15638241481) (lf 954849988058832926)) (node (node (lf 47830433718279) (lf 109964048269376) (lf 47830433718279) (lf 47830433718279)) (lf 40136939708425) (lf 16577896681) (lf 1144019866924638272)) (node (node (lf 1035923583082487970) (lf 90169349013516) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 12544200348022960848916) (lf 3457327) (lf 139647641436176))) (node (node (node (lf 2617319431) (lf 11544100908) (lf 2617319431) (lf 2617319431)) (node (lf 3691405331) (lf 108863462883376) (lf 3691405331) (lf 3691405331)) (lf 1876163) (lf 3539327)) (node (node (lf 783705509597364358) (lf 954858784151928878) (lf 783705509597364358) (lf 783705509597364358)) (lf 8523358271) (lf 1135037413930598572) (lf 117660831776854)) (node (node (lf 1253401) (lf 123158724870216) (lf 1253401) (lf 1253401)) (lf 936859236700815496) (lf 8523800671) (lf 1135023665269669972)) (node (node (lf 3154485291) (lf 129751902421006) (lf 3154485291) (lf 3154485291)) (lf 12618104422856248672278) (lf 3522875) (lf 864774696439644184))) (node (node (node (lf 9740205138888510980100) (lf 12886278208) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9002857884217955877012) (lf 135253889826896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15906709733) (lf 9664225296)) (node (node (lf 114910844559503) (lf 105565196386356) (lf 114910844559503) (lf 114910844559503)) (lf 12953575601) (lf 16577896691) (lf 13087637548)) (node (node (lf 1288063580368977934) (lf 139652339056726) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 12322920488879407054918) (lf 3482023) (lf 17046986878)) (node (node (lf 130304007577771) (lf 127553281785876) (lf 130304007577771) (lf 130304007577771)) (lf 1827037) (lf 3457359) (lf 139648178307096))) (node (node (node (lf 3020005387) (lf 7084360466799689891884) (lf 3020005387) (lf 3020005387)) (lf 516147) (lf 6912794663) (lf 954870333587488792)) (node (node (lf 5704687637) (lf 1008911876090232886) (lf 5704687637) (lf 5704687637)) (lf 117111478853765) (lf 16443416757) (lf 13087703092)) (node (node (lf 1466531) (lf 108860778528776) (lf 1466531) (lf 1466531)) (lf 15034097808) (lf 3522845) (lf 94567664025616)) (node (node (lf 97318524510351) (lf 130851950936086) (lf 97318524510351) (lf 97318524510351)) (lf 15101305045) (lf 3473755) (lf 8264952079822667284510))))) (node (node (node (node (node (lf 1204357) (lf 963857187447685150) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715651750) (lf 129753378816036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 794719) (lf 3408225)) (node (node (lf 42334217707533) (lf 7822284272944942678060) (lf 42334217707533) (lf 42334217707533)) (lf 1548459) (lf 16577847527) (lf 1134990677303123992)) (node (node (lf 117110136316053) (lf 117653516156982) (lf 117110136316053) (lf 117110136316053)) (lf 8412670170696942895236) (lf 69826975260727) (lf 1335350)) (node (node (lf 99517413499013) (lf 78074720927756) (lf 99517413499013) (lf 99517413499013)) (lf 14430150867) (lf 3490079) (lf 98965710602256))) (node (node (node (lf 4630814725) (lf 9371900839435329765406) (lf 4630814725) (lf 4630814725)) (node (lf 106114751783057) (lf 1949806) (lf 106114751783057) (lf 106114751783057)) (lf 1585320401457348688) (lf 3416479)) (node (node (lf 3154255887) (lf 98967723868206) (lf 3154255887) (lf 3154255887)) (lf 12953559221) (lf 15906726091) (lf 13087522846)) (node (node (lf 87421443301511) (lf 116561118134336) (lf 87421443301511) (lf 87421443301511)) (lf 57729796874249) (lf 2072701) (lf 1335372)) (node (node (lf 11342766217) (lf 96766418878476) (lf 11342766217) (lf 11342766217)) (lf 134704470204565) (lf 3391797) (lf 86871619387416))) (node (node (node (lf 11208302727) (lf 954862088324022324) (lf 11208302727) (lf 11208302727)) (node (lf 29140480991253) (lf 129755526299716) (lf 29140480991253) (lf 29140480991253)) (lf 1892515) (lf 711647910458277904)) (node (node (lf 9346855575561) (lf 117659421818926) (lf 9346855575561) (lf 9346855575561)) (lf 8523341871) (lf 1957999) (lf 138549740724348)) (node (node (lf 84122774184073) (lf 14362001484) (lf 84122774184073) (lf 84122774184073)) (lf 15772246155) (lf 140203706269886) (lf 14362894422)) (node (node (lf 8633859947400709554314) (lf 8781532962685419290638) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 999917328870719638) (lf 3506497) (lf 109961363914776))) (node (node (node (lf 110511187370117) (lf 1135017068535447624) (lf 110511187370117) (lf 110511187370117)) (lf 1581237) (lf 15906676933) (lf 711652308504789016)) (node (node (lf 792713258540826760) (lf 954862082686812212) (lf 792713258540826760) (lf 792713258540826760)) (lf 614467) (lf 2007157) (lf 95668450983982)) (node (node (lf 104464276177038) (lf 76974940848136) (lf 104464276177038) (lf 104464276177038)) (lf 1712209) (lf 3326217) (lf 6641512492847125954576)) (node (node (lf 8707709974640019669132) (lf 8781532965983954173972) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1810525) (lf 3490133) (lf 11275583518)))) (node (node (node (node (lf 1204359) (lf 7379562407478526738462) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 107763951239216) (lf 1450033) (lf 1450033)) (lf 8523604055) (lf 3195235)) (node (node (lf 95117487743109) (lf 109962706092076) (lf 95117487743109) (lf 95117487743109)) (lf 104466222563498) (lf 16577781927) (lf 774708756708950046)) (node (node (lf 7822230218758660702340) (lf 14362001462) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1035945575462789314) (lf 16577880279) (lf 139648916504630)) (node (node (lf 8412526037914533249156) (lf 81373255860236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8929188018558074372242) (lf 3162407) (lf 109960827043856))) (node (node (node (lf 13221568645) (lf 123155906297886) (lf 13221568645) (lf 13221568645)) (node (lf 106114751733905) (lf 130857722298476) (lf 106114751733905) (lf 106114751733905)) (lf 123709958095056) (lf 3539325)) (node (node (lf 87420906365063) (lf 11677384750) (lf 87420906365063) (lf 87420906365063)) (lf 16980091061) (lf 1941613) (lf 98967322124340)) (node (node (lf 118208171532423) (lf 9371954901322555981888) (lf 118208171532423) (lf 118208171532423)) (lf 114912455614601) (lf 139104597410012) (lf 139648916504652)) (node (node (lf 15637749925) (lf 135249326424076) (lf 15637749925) (lf 15637749925)) (lf 1098995421161226388) (lf 3359031) (lf 9371720692151699734552))) (node (node (node (lf 13355835527) (lf 1376310) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950764785684) (lf 127556637229126) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1990851) (lf 810737552788455440)) (node (node (lf 44531361882121) (lf 864790088797044788) (lf 44531361882121) (lf 44531361882121)) (lf 17114341567) (lf 140203773452463) (lf 94568939175980)) (node (node (lf 84122707067016) (lf 117661971955796) (lf 84122707067016) (lf 84122707067016)) (lf 44535388872717) (lf 8523620417) (lf 15033172035)) (node (node (lf 59926403964941) (lf 135249460641806) (lf 59926403964941) (lf 59926403964941)) (lf 9076798001593970114710) (lf 3375437) (lf 8265096191712208519192))) (node (node (node (lf 7379382255801213173892) (lf 14362673238) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1581225) (lf 15369543845) (lf 783715955561054232)) (node (node (lf 12013723795) (lf 117659824472116) (lf 12013723795) (lf 12013723795)) (lf 1663171) (lf 16443662517) (lf 1144009973803499566)) (node (node (lf 999903581552427150) (lf 96766150443016) (lf 999903581552427150) (lf 999903581552427150)) (lf 6510223433) (lf 3408153) (lf 86871082516496)) (node (node (lf 26941189349391) (lf 1228822) (lf 26941189349391) (lf 26941189349391)) (lf 794717) (lf 3424599) (lf 783713200205316126)))) (node (node (node (node (lf 1335435) (lf 7822320294045380313118) (lf 1335435) (lf 1335435)) (node (lf 35737416605713) (lf 108864805060676) (lf 35737416605713) (lf 35737416605713)) (lf 8523603999) (lf 3309929)) (node (node (lf 94567664820362) (lf 11543347244) (lf 94567664820362) (lf 94567664820362)) (lf 532541) (lf 1621353597059760200) (lf 900806791725080606)) (node (node (lf 47830433718291) (lf 17046683702) (lf 47830433718291) (lf 47830433718291)) (lf 1035945575395639430) (lf 140204310421719) (lf 12886237248)) (node (node (lf 10847144907794593103878) (lf 82472767504396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 64327135158293) (lf 3506477) (lf 117657408552976))) (node (node (node (lf 13221666949) (lf 783720904437121068) (lf 13221666949) (lf 13221666949)) (node (lf 864788446912512144) (lf 108862791794726) (lf 864788446912512144) (lf 864788446912512144)) (lf 1892581) (lf 3441023)) (node (node (lf 96217938911367) (lf 9371810776238875213870) (lf 96217938911367) (lf 96217938911367)) (lf 4362592311) (lf 139104127639725) (lf 109964250382408)) (node (node (lf 963853893275631750) (lf 116561655005256) (lf 963853893275631750) (lf 963853893275631750)) (lf 128106595131529) (lf 1139544861982818492) (lf 14228414548)) (node (node (lf 15637749897) (lf 96766553096206) (lf 15637749897) (lf 15637749897)) (lf 65426780905495) (lf 3359035) (lf 98966247473176))) (node (node (node (lf 7305658333200028598407) (lf 954868685393788992) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148170917) (lf 127557308317776) (lf 12148170917) (lf 12148170917)) (lf 7047258181) (lf 963859940119330832)) (node (node (lf 114908697059469) (lf 7822284277342989189172) (lf 114908697059469) (lf 114908697059469)) (lf 1581121) (lf 139654017630382) (lf 1008900885470511148)) (node (node (lf 156136825651212) (lf 139652204838996) (lf 156136825651212) (lf 156136825651212)) (lf 100344827885064449117683724) (lf 3293443) (lf 16912769148)) (node (node (lf 59926403915789) (lf 108861583835156) (lf 59926403915789) (lf 59926403915789)) (lf 778315) (lf 3539277) (lf 123155503644696))) (node (node (node (lf 11476787339) (lf 1144052855092527228) (lf 11476787339) (lf 11476787339)) (lf 516157) (lf 7047274567) (lf 83567984533528)) (node (node (lf 3556974613) (lf 139650057355316) (lf 3556974613) (lf 3556974613)) (lf 55531042086981) (lf 16980549813) (lf 1008905283517022260)) (node (node (lf 1351843) (lf 127552476479496) (lf 1351843) (lf 1351843)) (lf 123709085524113) (lf 3440925) (lf 92368641032208)) (node (node (lf 25841409253391) (lf 96767089967126) (lf 25841409253391) (lf 25841409253391)) (lf 8389369933) (lf 3359067) (lf 95668115193886)))) (node (node (node (node (lf 872488965) (lf 1008893184392658974) (lf 872488965) (lf 872488965)) (node (lf 106114751783085) (lf 127556637229126) (lf 106114751783085) (lf 106114751783085)) (lf 17114587351) (lf 3277175)) (node (node (lf 1140973579) (lf 117659287601196) (lf 1140973579) (lf 1140973579)) (lf 8389107765) (lf 15638241449) (lf 963857187447791646)) (node (node (lf 47832447000599) (lf 954868679756578880) (lf 47832447000599) (lf 47832447000599)) (lf 57729796874311) (lf 2023669) (lf 13423370312)) (node (node (lf 8486285992611741450374) (lf 96766418878476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12544308438262509879316) (lf 3506479) (lf 6420178589958019465240))) (node (node (node (lf 4764803079) (lf 1135001675372658732) (lf 4764803079) (lf 4764803079)) (node (lf 12148170899) (lf 127555160834096) (lf 12148170899) (lf 12148170899)) (lf 1876131) (lf 3178881)) (node (node (lf 783713206245908618) (lf 1008901980485681198) (lf 783713206245908618) (lf 783713206245908618)) (lf 4228309039) (lf 130307833233580) (lf 123156577935456)) (node (node (lf 13745439023113) (lf 138551887888456) (lf 13745439023113) (lf 13745439023113)) (lf 1044945627757707400) (lf 14093884494345342271550) (lf 1135023662652096579)) (node (node (lf 90068884478223274941366282) (lf 130851414065166) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12618104422856248573974) (lf 3350935) (lf 8265006119719660945432))) (node (node (node (lf 9740205143286557491204) (lf 1135012670488936512) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11437260579116744491030) (lf 129757942218856) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16443580645) (lf 13087408144)) (node (node (lf 97316510998665) (lf 9371810779537410097204) (lf 97316510998665) (lf 97316510998665)) (lf 12953559217) (lf 16443662547) (lf 1135001675037114412)) (node (node (lf 1288081172555022350) (lf 9372081014206750490710) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 12322848423588385046542) (lf 3514795) (lf 17046683715)) (node (node (lf 6936768500368374268044) (lf 129752305074196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1810643) (lf 3539279) (lf 810740302507048990))) (node (node (node (lf 5167489035) (lf 98967589650476) (lf 5167489035) (lf 5167489035)) (lf 516139) (lf 16040927463) (lf 10939990040)) (node (node (lf 99516071190675) (lf 12885426230) (lf 99516071190675) (lf 99516071190675)) (lf 125907571875973) (lf 139104664461525) (lf 1135006073083625524)) (node (node (lf 1351717) (lf 114358336749576) (lf 1351717) (lf 1351717)) (lf 1728595) (lf 3359007) (lf 9371720687753653223440)) (node (node (lf 131403519221903) (lf 8707908120375079010326) (lf 131403519221903) (lf 131403519221903)) (lf 16980386013) (lf 3490139) (lf 98966650126366))))))
set_option maxRecDepth 524288 in
private def p20441 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1262237c44315f90c1e2378306966710840b644e189c2090a598c36b0fad2c9e2f683b8961300d4181456788b22c9a23ac46f00720c220e3c4ad038d00ee011805e803f007c01d8b08860f00e418340cf803e11d4067856700b92cbe230833303f92cb61ac847b8baa17da1e6c47b07992cae0298ab0865b120c1964b298a460eba196c32d15c92c9e01281d103012c961cf85f98bca17e2591c3dd07912c8609280f288570f842154b1f88de063a58ec28b03c92bee0248afa963707fc05e4615802a04da0d1c2030916068a2fec5fd0c290e9e1d383089633110425d4aeb89fa0ea2561c47f15e529f61ff852e94cf16ec2b9490389122a6a401c3fd075518ce16a8627884605b2311c623103204644814623823e046c4014621805e1184182461f85a2059a30ec41d02d1186e0248310862b012418a4613884605ba308c45d0945182e23383048c130f841d6431589060c52078c2ef01e1180e1918aea8c030a8453343a582e20e922ffcac306b5172e1688a7c8b13172c2c4457d8b9615f22dcc60b0b71179e30586088b7f182c2f341bf8b7e06fa2acc5bf0ab1155e30185568bab18742ea456d8c3a15b22d4c6210b51164631385908aab189c2aa45d18c4e17422ddc6330b7516be31985ae8bfb186c30f40018c46000221ac613086917ee308843487b718041ed45f98bf60f6a2fbc5fd07b516ee2fb83da8b7317fc1ed45918bf20f6a140c5bb050115562dc8280837f16440df40018aaa00022abc557000115662ac800095cb0bb45724ac5882a2b1255dc2eb1575137616684dc956f0bac55b41c782f6071a0cfc179033d063e0bb818e831b05dc0c6430385d60c0a184c2eb06110c561768314848705f4121430585d60c12180c2eb06012c162468b0483bb05ec0ee4ab585d62ad258bc387078907a6091801c83c7078c14381e8962b012454d4b13891a2aba588c049161f12245574b0d894a12ea2bdc57b0502182c2dd4b0b808e06860bc848b0341137e3038426834f011c0d384de95730f7c1e24aa7826e005405e45e3883e2ae20cec179091e067226fc179154d12a631385e2871f2a0416d40f189be0f94078838e83bb12a40ee4b09818e01721e6c173079917be1ed85ef0c4217ea30cc04f1535159e2b38619092d2c1e30c8566960b0bb402983c306290c4e176804906252c0e23f84a28b1f163c10d4b01802a030a217c41b085d16de31985b70501065e0b9819695ff117457a4afd8892134a57dc2ed09060cc41894a9782f22a5a1d8c14700e50ebe1d783df07610c1e17583068b4310e4269458f8b42163a57cc287040907f61758035060907760fe81dd00ee071a312c50d08a9183e312860f08692bde0bc81a095eb129425f4af3894a134a578c5750b01065e0f8819695df0b54211816a879b07cc0cb43cb87960f841e64aa380aa2a8a576c38707912bae23b803f0c2e017c2b2c6030ac92ba6003800302612b9e0018132861f0bb41874ae5809e0c4a571c3fd15c310642154a9780aa2a5a440c12908420f2209cc29905260a5444041358272003c09a4adf81da0422262c3fd0855130626284390981165630e859495bb0db43e5447788ee126256dc28315b310740b646198b7e186253dc0750171025603a80948c7b29ec1f2443385d60ff4184443188660f7421845bd8c7a0a042e585bc8b6718842d94ad7883a10aa56ac07501252b4e0bd81c300392b460bc848b08a9168631185a0959f003c566c01501752b2e0e082048bcb18842f2418182e2060226fc4df07c9140628085328137108c16a8546812f025c002809a95930dd40694ac7858204640b04ac5858a02a40b144ff859e14342a244f189fe13c422a4ac3859e106c2a2848705560ffc29a84a502250d6e20d8ac086af0d5c1e9835a95830b3c2a34abf877a2af62ad858289bb0f740b641ad925a258c2a68960822714cc29a84dd08ca1152086c10d000e044a016c177005a11b412c81ad031d2aee01b8302862f014c18b45718c4215c218bc2ed0786123418b4ab985a6152255bc46106010e9622c818087470e8c1d283e4956b11bc01c83048b1b18942c64ab3865a2ac62418aae86230bb41884aaf85da0c4a554c4890922081a551c2ed155115fe551857e955b0d7c53ac55d0b09177653a85dc955712942684aa989220c4a553c48f0341068e0bc81a2954b03b40984aa38c661812550c101020a007254fc1c104152a762468a9b85da0c5a54cc2ab05c1176631985d8952f12440d045eb8c6617aa548ca910bd517ce2ba86068abb15742ee45938c4e164a2adc55b0bdd16d62f9860b0b692a562d486210aed2a4e2d486210c512a4631985a4951f07041034a8d888611242684a8b886e10e4268427984f2098a544c17b02fa0a3a543c1c103c92a1615b84d6950715742b680d29503170c2bac6270ae929fe0c182ad03bd29f605b816c94f703c40b545a78c4e169a177c2ef05e20f9253cc381077929de176848900a60c4a2e4c1c1055a0a3a2c5c3fb02a9135e11d826289ab162c311858e8183135422084d6817f02fc00680c08ac315842e44a758c3a18e22cec61d0b391666319859894e703b400e4a71870e0eb2537c5c114db18cc2bf4a6b8c76161e30585868c6318cc3184a69855a07822afc55f0af5299e041815714cb034c2ba86270ad5298e1f7829702a9) (ReplayFast.packedGroup 6 0x250c49b88c5104a0d140548b6316a6253a128c1cd05520ddc116825509ba05fe1b383570bfe0b8415a8a91129624fc4658833068a2d4c0548b6312b500b60e682a9045a0b8426e81cd055208b44fe837706ce0ad416582cd005a25345b58940805b0b3416581cd0552137412a837706ce05fc01688331042206c29a834505ea12bc1a985cf0bd618b45a9882a82ff0aa431585d30a6a12bc26588c1068a0bd41a985cf0bd618b45a988c6805b105c0e6822d055227f416580c1059a0a2c1c884dd04aa0ddc1b3802d00f6035c047830304a205fc0548b6482ff0d144e3836305ea176c49f85d10a6a12bc1ac402d882e077c0f284af005a05fc1a2825082ff0d8c2ed817f04a32d4c1b2402d813a2ce4073802d0a6505fe0bf85a70ba216441a982f5072a0e4c49f853304b2238c11d825089bb09540e682a9045a27f41bb836707ce0ff41ff84dd06ae0b844aa894b127e259441985d30516104c1a282f516720d8c2ed85d106a629141aa4255839a0aa411689fd06ee0d9c5a583e707fa13741ab82e101820a2c2d5826704aa23dc48b8957047618a212ac2a9082e2cec48488d1121622bc1a2829f09d203f426580a906c6176c2ba85a702b2095403d817f03bd2cee1548271021a2cec47688a70f6e132c07c89ea967708ec31488c516761f42314c29f09d203f412785ad0b52157c31481590a56291603d84af03c916ae060883510161fdc265826710420d14152881b104a0bd43ff823b09d203f412785ab0baa09c4522810d13cd2d2e13381cd055208b44fe837706ce0d5c2ff82e1056a2d2c4a68941122e2dae4668835068a02a45b18b5312b92d8e20a8121061a2ab40b24b4b85520b8415a89fd16c62d4c1b28b4b1016206c3fb882b061a0d1420984cb0a1218ee31d835c96970d9413884170f661eec3ea8345099602a40908b4b06c52d8e15482e1056a0fec5a98b630ffe0a7c07b841316d52d8e20b8b630b02160c2ba855b16da0a7c5b7c0f702a92db620b88e311a223bc08c830d0a120efa5b5c1550ae629b42f58b631016206c415830d0a12047c1df4b63958e058408d890e95272a4c1274b59870e0ea252ac28b03c129161798a45095e0d4a522c2f3156a0d5403d81e293fb0b3c170463b8bba14fa1b2c94d121224d4460894710420b0420984cb061a1424054853f0bba0d922ffc2cd05c2037456c44dd859a137406e82e0839b099c0e645d38996232a2dcc4f70a65073e2dc863a839b0ddc0e683ff055614cc29a8465097e112c2268441094a17fc0e783570ba6241448b88af099613d4485830105ea2d4c187890f061a29122e9c377039a0ffc15585330a6a119425f844b089a17fc0e784af06ce27f44a0834509ea139c4ab83f105ea2d4c1a9895d0ba60e042f2839a93fb07341ff842d083a0aac299853508ca12fc225844d0bfe11242208b5916a6146c1bb830f06ae073c25284af06ce09c452a850913f9295644f893b11de2d8c4a749fd96d604d452a862b0f8e188c4fe4b6b918a21ec45388b916c7022c5b14b59839a0aac1ff8a9189ea14ca2dec5bd0a7d2956265830d14a918ae26588b886af089c136c2cb05c1073e273890911d6225c4a6823b04da16942d7862b085907361bb8b511522073448488eb1296253411d829b05860d5c13685a50b5a16a42d7855f0c5218ac5aa894307e614ac5ac85b7039e0562316c413061a14241c083b88c570b0c20e84191042251c284812104c50d5e27384e912860ff45aa83e108320ea41d68037060a10ec21b84610a3614920e6ca9116a20d141ab88f512ca104c48a82c305360ddc1b383f9011618b44aa83fd0c560d641aa82f3039a15cc0ac80f504a70eac1f0842c839b0ff448a82c3053608ec2dd85b706fe07341d583a901ea139c0ac8a9504a518ae1fe829b122a08ec1bb85cf0bae29b42dd85b70afa0dfc0de8159119603d407b82270fb60eb41d5846b03fa0c1403280e7029e0274059811502ca20ca1abc34515222d441b383f7096a0a8c5b588f70826022c1ac85cf0bae17542dd857d0c560dfc0ac852b072e139c47683fd06ad2dae15184b507ee0d141bb83670c5a2dac295862b0baa022c1ac4b6b868a139c15184b507ee022c1ac85d70afa056407b82710fa20ff45aa83e106ad092612485b696d30ff45aa83e107512d9e11d85b696cb09bc4214b53883210b21abc3a9075a0bcc07a8b5306ad2d8e17a8b5f168a0d5a548c2cf083615142828b5106ee0d9c2898b5515222d8c137886c96c70d141f8862d11c623d447782f5096a10341c0847b06a518b61f8829b16c612d4274852b0c5a157c5af4b6387e224fc17a808b16be2d865a2835496bf0a6c1f8808b16bb03f40ac4a91921224d4475894b128e08ec186840d128613a41c0826d15220ee25adc0b315b12d6607e8b5792862d561fe842c84db0a8412780f70f9609b44354b53968a05625a8c26f10792d3e059820a969b2a2c5814b4b94ea05925a4c56f02812d1e1ac8b458baa15e25a1c48d062511b6236818c8adf15d42b74b4183be071425d4b3f875a0ea459ec0370c152cee07b84cb13c12ce605488ca9593014c1884331810e028c1098163159215b42c2431586620c52539c04b14e52cde02681a29603012c580813a966b166c0fd4afd8836151230bc04f161d159623f8463094512662b2861708f2)) (q (ReplayFast.packedGroup 6 0x8541098888832b30840ed4193832a064c5a54c6b884205ba634c40d0bb217ac1b183d9077929ee53d800301292dc616380a716e1319e10988a098cb0b14163883098c715cc1638a6d18013186134887098bb0db405380d28adf070410e81e0828b15bc0a24c4587ea3172014cc510052311262fc3f5052e317607c815498b7010c023820485df2f2404d8423090e0bba62cc0f916fd315e1848475006a077a62ac08502a5314e1528bc098230a942c544ef8716143c2778c10957f0e0455f4bf5808a2fd250ac16b009605b20fcca09136e07e450a4c51805201b2627c28d03bd2d261528b490b1531362d785729897011409b4c49800e04da585c20b16160812623c04715ed31160068092899f0b4c2674c4385a21722620c11904c530fe20b8ac6987b0abc2dc4c09852e02146048bc098170e3c0a8427b84f60b6a604cc090af1133e26784cd181530ee5788bc085df0bbc0894beb852e2faa61cc2b7071e2f0261bc08514c930d614581e698670a5c16d4c31852e2f02617c3df078d30b62e08a6d17e530ae15d8bf2985305f46064c27838a0a3a600c417180107a609381e880e3010c038462785aa02743134a8395061612612c2c502c5308e11f85c8901302dc4044b7996f230862ca8578983f02743094c1d830e2b5260dc16d00ea2fe25f4c3f7096a2fa260cc589182f0e045e34c1585720aec3fa4c13826e05aa486ca6d1589168621b85a08fa71f4c09087a4901302d400e463d82d618f409b47b98f72243408d8808982309042724c0f8ea21d3422a4b1586fa2c522f1c5130bc5303611f801c98170ab42e48a89048211522c3cac5058a161a604c5d516b5301e2ba8be4809b081c026820a980b0aec15b880890f3085410b887898070ae4601404d809a2bda601c2b711592a7e1698a9e9803028c0b14bff824205725f1cbe304b92ff61478a89038a11525fdc0a7014a1fd25fcc16b02da012c05e4bf794de0b6a553c42305aa2f240b5816d0a26012c5534bf58086184a58ac343162a0cea5f5cbeb12212fce052841502c52fc610b88a097df2f245d8809a8a93108c16a854897db133c22a4beb856e0b6c2e18575178225225f4c08716b70db45ad4be7824210440b04be587f62e025f1c28d03cd0cc6162833086930f4c1a44b8b85422e2a0d1c05103452f86235830097bf0b345e54bdd880a29e25cfc215173d057e208815e96df0a745b74b1b81ba2c6a0dfc0ef026d065e020819682eb05d40df419b843a066a5edc2a117252f161578bc497870a945e14bd987fe18b25b6c2cd15b1060623581808c430aac5b64337866e18825ebc2cd1705066e16984cf03362a3a5c9c3f917252f561fc838f17252f4e20e842c97a30fcc07c82a502a92f3e14a821705b52f061fc8bc0957f2afc0b04bcd8822046c0b0427984f20b6a5e5c22d05c12f2621182d50a892f1e1a283f107b52f1627b8530876b081c105807507692f0e1fd8156978302140ab4bbf882a15142a082b5098e0d940b146258a2218923c7c2150f1d184e16a8612977b0adc16d4b85856e180e10882da88b710341c08b8507750e9e01084590c05060601b83a6828f01140768147026d009e013845b03011d9e07e80f90ecd2eee195860a977312242694bb784d604d25dac14700d92ece28f83c89763121c2694baf86160cfa5d6c0e1005201c25cac1ff017d163e20b81628acf000c06140cf864e1164067421b8ace2e5410d43cd83e6163c1e64bab869a16ea5d4c51307892e9e233802f066a0c123bbc77701161dc25d2c4eb09c92e8e275853297431e043c68b9f84221df25cec46715e92e6e01b8ade95a312945684b99888212fa5cbc18703bd11de18d8476972b16342d1415f8236057a280c401055e14025c9c08b02ad2e2e1b583eb0116055c5a28b8a8b8b16cc2e243e589560f925c8c17b02f208125c7c3ef16dd2e3620483ef0b212e2e1f58b5a867b0d0c19e848315352e261f78b80970f10840948168970b0d7c2f8c55d0be12e0e210812902d52e06150808302ad2dfe1c0839e96f30a541088b7886930f641a4839c96fb139c1cf4b7b85a60836289841f0a890826106828b04112de60de81da968f0d145a34b77870216ea5bac41b16e70b4c2a34b71899607ea5b6c3ff0a692dae274824e8ba70aac1ff85d30a652d8e155853482cb105c164850902c918be1508b5f09d215f43178b6294d7072c1264165824214fc53581648b0f161c0fd45b188d206322cfc5550b62097a2c3c5870b3d165e1fe8b5282b3165c2af815896cb088c1704b63896a0fdc2954b5b868a0d625a5c5570bf52cee1a285ba9673023c046801c954b0ac4522c3ff0a65271e1a283528c5b106c216462b84c618a62d985828bff15f42f445d3859e106c28f854484db0aa410f826c8ba30e1c1e345bd805a10c22d5c3ff16a513761a28362876b013400e439580a62a921b2ca7506c50956284823b0b7909461688b5a839b1234187417f8152105426583630bb6177c2ae85910b1218e40b283b50a7d00b61b381cd055208b44fe84dd005a242448b834508260fe41ab85ff05c222bc40582b50152132c1b185db0bbe15742c885890c72059429f83b516a6243a016c1cd05521374016825104aa08b41bb817e84a30fe41fa8942805b073415484dd045a0ddc1b3802d06ae17fc17082b504a2) (q (ReplayFast.packedGroup 6 0xfac1f488bc847f0e3411f4b2180722e42420c2c5108108fe11f8b20960b152416a8b04819f00f40674b05960a05aa52bc2ad17f90a8e1518b92949b293452b832312fd259e23383008193032c0648966974715fc0b04b91855a00d401b8be28ee70a34143825c8ee31dc43b9492387da0fac4914a0d94da2b1a3baca89181a0a3a0fac1f503e228323b9c8410ee620e23b8cb910ee1098615b82608ee7084c3ba47718ee21dca5c8c217042a20da5aec4050771185600686148ee308443b84b49990e2c565788be6959b003c001811083ef0b140fb44ed89da31f242dc40110b52a7e07e8c91190d2a4e16782a917952a06414816e94f703f46428c8683ef29b42d785b702ba07dc12f47d38476080a3dcc7d30f710876160821c8267012c09948298f7e0a3a3e9c8290fa529d616a820d026d26de47e84e28b8b0adc2e2496f80962b3409d41c78086071c05d48f3933e25bc06389b691b7001460f4879859e02da3e7c4b909e614c23dfc0ef09c7138c121462984760b0431447a5853a0fd45ae475588020ea23a9c7a505b51d3616188f28b6329d40ec446d88da16c4298415184760542315c2ab0b25166e149824e8adf139c2b74095952602522b7c5050a4907b60f6825e8a5703ec5bf421d8b0616cc0cd4203837a0a6c2aa419b8476310204ac29f0a5501be4b08c71114100564388879012a1f3c647806f0029061661d8bf2802b0b4c062819b043a080c00a856f0a8a0f743a8818512c2162e1588ba28adf1d442868184802b0b4c2a1850d0029080e00b8011172106165f6818512c20ac425c856e802b0314169821d0382318454f8a8f033202ec00a8243051e0ac44b0419b83360a641698c610b3615142a188f10e9a1d4441783e107ba0aec5f989110b0208ec2ba8a910b16080c4a8459b85a608342828c0518c223c4417895912222fcc11d81210c55066e2cd819a840703d464483ac83370fec63088db04e61efa037c879012a1f3c63080c516920b4c3a9809b099a2f24211819b043a070410687550c6605ac3128203030a127c0dc82731896001c0378a8108ce2c523a9ca8905621d4a3aac75514f62fc6158828e9693318404a87cf10f2026c5e488f10e9a1d442668423043a0b4c3128185093e18cc0b58203022a06e4139805916921f5a5f5c1df094a11a425d4be5881a07620a8c29d02a2321a05cc017002202e2177c2d515120bbc29a44e189c223f600a800f0179204e2898aec8f7f204c47e82c118f21efc0ae8af116dd0bbe25b82ee96e301ec0ef4b67857e2d9a5b2c5790ada317254aca9516dd2cd6018810895230a746438a9516d51f3e438809504de318413981ad0562164c08688f104e61f3c4ed4a81830a2b540f144f987560eb427c830494f7113c00d8242925f005400380929227005404948f3881e31b243cc8c90fb208545f547d9991e24b23d2ca81190d164e2008a9083b30d141b6836282a303f464140b785520b8204ac8a110e2164c0a887a50b2607641398bf105a2020c06287d9133e18cc211820d012a02dc624816a8f4b164c43c8151925a30144888c7f04e6020c1508bcf0b82170c53685751842054407b87a490f307642c981ff041e09cc3ecc0830542318443c891311e624bc3ec82b701ee2f3c540815090f33184478892d10f21f5c2e180f70aea054243cc2bd18651ff61be89a08b370294409415f814a057a0ffc09b03fe18ca2ccc3f916b5164e5f281d9055621c411ac2cb16c9076645088c90b32164c062823510f203140de8c610106267c53d89b701461ff44098c1503b2170c5e745998b32319c464459998c223c44648593166a1664162882e8b332fec0de85990b361604263882f1582100c0b14b3592c606f42c98c650b321604600882e8b27164c450485b89ea14ba2cdc1bd0b322cd22c9cc6111e2164c4644599810607622c9c5990b2621e42cd82b9057e23f22cdc09b098e06f404181d90b36189c0fd459998c223c42c988791192324c0de8083053616640a880f703b21f5c2e18bcf04e6216a2cccc93037a15cc2ba85990b862f3c5b8892e99270ae4163892e8f9f03dc07e87ce8b272f9415582cd05c203141378232848f08ec2bd8b9283b30a842ba85930aaa054412381d897cb25844508c9317ca15cc536882f18422442444c8890aed324e4388c8f18c20acc1398c930359325615b8bce99270b542118633013608340b58a15040304dc077828f00ef080403b4c918ae615dc2db85a914d5072e0e585b6991f09bc4384c8d83960a02645c2c917e52d2607b8b48950b118c0f145c58b8a2a125b5c0fd16d5322627c84ed17d917162e282da990f0a741fa80fd02a92f9e1608be6963f00e458f4c858aee16a4126462982421044131862902c1320e54a824e9903001c007806c98ff31844784c7d89f2115263dc0170012024a63cc8130f7e046447e4bed899a2fb263bc003021531d620b82c902c1163e164858e98e70c3450e45f58afa17d2616cc2d05b531c625a894897e32fc44964829823e0464414420782f605e41034c6f8c52097a5c8c0bb172131b6284853e83430684028820498430b045f941a1841606841024c1f800602f20e3c00500d901de03b81c697eb045460f423d847a16da037cbf500dd22ce2c188898ae2050a43cc879111222ca55fc411157d2d2e015810a9113) (ReplayFast.packedGroup 6 0x2ce6438885d0aa221ca573c2b10b161f3c29a84b708a9044e2438535094a044a569c04f06212b46252848908a92b2e20c8b168c1318245aa4ac188162e8c2134a7388d614da005c00b14e5295e0058a569543002c614477580161dd2276c00b09d907a600581e894bb002c5f64a5b80163222404c00b1011133e00584ce840f002c1034625801618923d4c00b15a11d860058aa08eb7002c59c475580162b4a278c00b09e1044e005811288ab002c22a401d801600723a8c41f0a26150239dc0db00e11cae01783028e3f2d0c1e3470b91ea21fc25a88ea8dfb12140d48c4680bb00f402e42038406170a0a9c0f902a5086e0e8821a85d703dc3d44013800e2b9a005c2eb00161d440098cac8d6f0704110820a8d4f03e45f1468385a22d3a225c42102d90cee20d854083eb02740fa42eb8e56112c00587510d4e102c35b82eb0ec209c4341870b197e30fa175c2eb15260cea35bc00b07de1d42225c33b171e0baa222c42315810cee225827100161d4419d862b07de111433ec57509a3181c24bc407084d112e005871f0ea107d60fa81f885d7002c3a882eb0c560cea175c00b0ea2004c175443d85423112175c00b0ea2101c225843d097e0fbc13882eb06ce109c303857519522f1437e83b5190e19f219dc01319510bc61648bcc85db06fc14742eb8d6e0bac176833b089610f425f872b05e2134451142f180161d443958013089610f425f82f11866147452d849714b91cae0058bb50ea10d261c080f9069216ea38dc5b117e51b765fb88f28cbf0214229416d816605b2268c6dd0eb51116341873b0e56197c07c8bfe85e3112c22282f109a1113e10f8aca85e3002c0098750803702cc319401397520bc416a8423089e006c0098c1285e3113c17886a7080e1a0c38586fd0d4303dc642466b87de3302178c44f0cd61a0c38d8013089e006c09882f10d421d54280873b079f0a5c64942f185da0bc420f8513079d1d562a8875a8e8f0a74649466b84ce09bc22782cf041a19aa227cba9089e1d1c3ad840507de1d5439d8bb5084e181c2ba8c8704d61bf2666cc3b190d051662280f9028931e653a8c7899970c341ae46bd997e23ca35ac2970be7109c2f98c448d6303f44ed468d85aa0832335c68d07de1ad433586bd058230543584cc9997e2b12663c3ef0c01331605381d8998703ec6424cc1884e17cc1da4cbf8afe109a65ec2c51829050e07b814299772b141a280a906d60d921e6c633079a026a65cc08b131d17fe64385ff073d32de17a89d4996b13a44f14587837a02a42c34cb395e2321a658c11913a1310616a8b8292ef0c744bb4c1983b217642b9444f889e09c438d4b07896a2e2a38fc3730cbd113e005844b088a10f42278551181d114e07c8c40879b02cc269400b88a6002c225844f087a2c1c38f84a10799299e20c83c4801732c40058c190e36197c395875b07ee0d1414c854d0ec2106c5d48b550e8e1cec206838114ce2f0260cccb100161c6c32f872b17b21d8420982bd07fe10b420c841d0eaa1d1c353873b18322fca658c2ed05d61adc1bb833a8dbb1cac25a86dc8017002c21846b7960e1c7a005c2ed0026002c17586b7067e0ddc138826f00d91ade583826f0d6d2cce1668b32836306c42514acb85962b2a653c2d117052c1e5838a25194e06dc6584999876e2662583ccb306362c1a659c2ed143932c61768a1d0632111421e84a305d632be512831b143132b638d854f0ec11a863858119023e1a82655c52117911d5627a875499531d842a5875a8eab0bac17887549753107c5d44ca785da0bac50c8a1d063a25d20b6c2d102d9329607c89da99472d846294ca186ee10c264fc2d102d53276115818303c52ea617682f117512d860428b60990715dc2f2839c99030a9c1704bb586d61caa5ccc57d178d2c1e1758a18908f10dc5cc47a9908e03e43d44867942225d406589ba90c70ffc64e4045808a2ed2422c4cb10e91b16433886309d22112087cc81021d13560038003026d125e29d8760879b126c3628454808301041e6447d892e2c1c641403b864a00ea0cbc5150789009e23e819709aa009a64ec2ab0a65326e2358c2499331e6c25a879088ef115c23b4c9785760a4c11d82db03ee1702649c0f9111231122dcc2af07fe16e2648c2cf0a89323e20e82cd02d5321608c88b3158d0ec61d7838707620ea41ee85d08763011401583b080bb008402e4c83807a01722f7c5ef078131f6551820498f30b540b54c7784a2134a638c54f11ed31b644d84b51285319e20c85d098cb1f2c04587ac833f011c0cf4c55801e31da525ca4b0a52291a624c3fd16b131060a98c3b8be6109a619c2ab0a6130961fe8a70983f304460ecaf102c130565b78af11799150e1698542981b120c1874c0581520d92600c29d02a92ffe1fc8c54847f0a5c11f47cf85621f3a5fec2c117fd2f7e1fe8bd2971f0aa45ef43b5853a2e3a103c20707690956161825482ff0b240bf4bd585422f52454c2c311512fee506860491630af415c82b7116122361508156847f0a8444640ff81fe08fa4b4c4090816101441648f385762f32066c0a31849032647980c912d203344c3447189f611c2590cb21060511c60c4847097c70a840aa4b9182ee2e425e5c2ad03c230740f2488d854a22325c9c29702ad2e460bd81e0917b0fac1f4891e871b)))) (q (q (ReplayFast.packedGroup 6 0x106464444578492144c62387568867020c04286d28493136420d8433097a1514282864516aa092433f86a30e86115c39b44bd85ae19cc135828305ae19cc20d8009003205f40bb84bd0a3e09745aa810a897b106c644443389b20b5422882d70ce610fc223817d14ae026c3ab83fb089a002400b8c77097a024404c865b013610fc0048011002e18cc04e862d086210cc1b38b1b0c02283c509899f06a21b4a324c3810bfd191616b826b0ce5136616b867304d21b1c2a686c8898730144d281d783ae26740e9899e849f102c563424985760adc34942478a9e1d72084c2d51511026638b8ca90cb501b6133806d02120b3c124875c80db042416686a300da0424167875c80db026408482cb00da1b2c13882cb0dca1b8c3378119048e160463a424785961b9411d829b0b4e072e07b824e80db072c2ba8109056a091c261827100d9130e36f87d30dfd01b603685750c56130c37b8c870e69130e2ba8109056a130c26c87d30de913661f486450d4e19c2123c70d0de218ac64387048397042415a84170b02058c16582cf089a111c0bc84d903e9059626580a902c9026604c87570396042416582cf056a091c20582490e021b8438786ef053e06f411d85550b0209c456386888af7102c06642498a96072a123c1cb02120b3c166854b0d55072e03680c88133139c004801702120a0c299809907ce18ac16582cf059a0ad426181cb0e021c3c377872f0e820a6c11d81bd0af62d7a0e5c019001204440e586910de21bcc045888d0ae629b41388c3f0ce1072e14d81cb0dd21c1439081bd048d072e14d817703961b9438181bd16be022c07e8573049226420e5c29b02ee08ec32286e7190e03f404585731322072c4c9464584760a6c0de85b70c8315cc64344c382120b3c16686e10d9a1a3c36786d5190e15cc5368c3f04e219b2153c377098904260bd817d02120aac1474109951209bc15380090022006435786c700da09c435f81090cd21acc2a580f70d92083409b86bb023e274216ec2cd05562a22064c44d088e10fc2288c0e80db19cc036826f17663064004801902120b74064866885bb328421f800907fa2d541f083050755032600c8009021210fc22885030d8e1ae465a86ae80db00645d980090212191460c844d087e1144036841d17c62d542618685019219c433c80fd0d35032665286f501ee1a6a036c67305ba0b7c0088bb30ce619140048017012209bc03686490c8202ec06446498ce609bc00c8bb3001204242cb86b90d5e32fc33442dd8c8a19cc5d9800902f600440be801701220a3c16682cb017209bc16e864900da0322322c6730552306437c844d087e05ec0bb8c7b0976079a320cbb31832193c32086510c891be633982a91832113421f822d172119ce33987168d37277c4f184e917fe12d436a4673995a2ecc60c843f0012006422881090e7a140c33986f901ee004400c89e309d2326463c81310e0a32c434d473d87fa18b46238cac8d0b306437f8bb30d0a1cf465fc0fb13b532d607d8cb48ce72ecc3398678991311342238c8898f3004400c841d18f132262a28c890a8132b660c8756972312ec5c84ca9842e1b625d9c2730d8129c61fe862c8cc30ff41c38bb314e1195e32d80a30dd51946330865707f63054160865099331cf42a687409923142426b4a9184762a42644c2d309a5311e2a6875c8ce73064338868509d205443394c298822046c4594c1998320ffc5a9874298330ffc5a98bd30c5a111c228851b0032004409d8a9b1827287451583b713dd204e20f8812980b075c50381d11425075e0eb81d514052ffe37984e90e412fb6241861897cb32643be4b3186e61db23d4c42516621f2a105c20b0f520812006c00d0006024a176c88918210776166841d142a323c5b682ab0c422a640ee82ec97c72d542814ba387e6164205bc8ff0aa202dc488439185a22b62132cc19178102de47f880b016e243c208841b16aa2e8c4858589182e242205bc41b0a260994316843117b202dc1ef89150aea0f141e4890918a6014c1c88b0e921b24342b94bc7857a0ae448b801b115d2eee16880b302cd2ebe1a2836d0ada17542ae80d106aa0d7c02c82f3175d2cee48a854d122d14661c08b3a8a2f146428b8454976b14044854195810606545c44ba9815222ba05bc5db17b2245420d842d08620ff44858909176a23fc1ad82cf005a1e2405b880b18a615f45d48411182d02de2638633016e02745c18be5121d2ed6484843106ce176c2c08ba310160b54319809b013a131c1a28363081a2ea6106890e97472ea45d1890e9753106c216890907fa242c20888f307021eec5e3857d190e09ac4684ba3841a0b4c56288ae97370c341dd4b5988363242317c3ad17360ea22e5c41d0b950e461bb878884cb107c2a040b78f762b6404e83f10722031404280f902a615e42b685d5016e22bc1b68b5b01a612bc107884f04ca23fc10b888303822f2c08689da84cb099454c826d11a224543178882816f2d641078215042623fc05b888296b30fc43dd808516ca054a5a7c3ff085917461ff84190852216c27a8c2516b2174401b8bba91670aec0b0c8b302c12d0e20d83ff0a8a044c2a34abf980a2b122ffc3f501fa17fa22bc11b157d019e42e88750a9a21ca031c06700c6007201ec53307ba151454486248077115c01e84990075) (ReplayFast.packedGroup 6 0xd7e263850506bd077608a809d08b505ee1b8817b03ba1c74538871286e3077439c8a7106e209c4345437187b61d2c5aa862b080610743b186ad07f6046c1b0435f85d20b94173840d06ba17c41dc432985d20b9433c41dd8cfe09c433f83db06521ccc33d840f06be1a7464781dd022a163c1b0435f881e0b2432d8bcc86530f6c3158b55083a0ca434f86670d520fec23d811f0d290ca6218836706be16f419483fb0cc50d7e16480c506520fec312432987b60d7c17182e905ca0b9c321869f0d2e199c323840f00b616442e683710651190e1ed82e905ce105c16485910b02322c32c8bcd0c8511ee207836087b705ec38c85e708f6194c05c83db08320ba417386570b7a191c3328417059216ec2b9864d17b609b4325465388322f5c5a785970862195c34082e305d200b4331865517a203e4641447b81720f6c20c8b4f0cae194c20982e305d20b9c042847a8ca71d8c17182e719450f6e1ed80b90e610f6e20c8b4f085a1cb42cb872307ce0ba417385bd0ca6104c2e283db0b0215f46458bd10d322f5c33b467f82f61c6232bc3e708590d8617482e506c104263198617021117de0908be7157a0eea2f0c4f50c5d05ee0bd872886a70c3c188843700060c120bdc35307fa18b40bd435387f205ec17182e905ce1ce45ec84310eb20d9c32b8745081a17dc2dd85d50bc20d4a32bc17b0e120adc346820d0d4a0b4c32b86ec8c9b195c326417b8ebe10c434283670cfe05ec17482e70d4a105c2c9885b056212bc36d83f901162cb2312c6250d511a1620e8b5502f705ec20e8b4f0cff1d7c2a68758873722041e3851515c905ee3af835f05c60ba417387390d4a0fc420b85bb0ae617841cd84e7190e2f6c37d86db02f62862312c0a50c490d4e1a98529073519e62e28b268ce71a1c3a486010d5117e62fc839c8ce319b439c46018822180455e88f28cbb0a5c1c78b6e8caf02a4312435f86be10c41b386570cba1ca21a1c1b503660d0a336c2e305d218861fa80f91906317a1afc35f0cae10c22c7c3fb07ea1cfa1b0c5c50bda0eea1afc4310b1e0d9c1b0835f0e321884257866f0d3219b4356466f87fe2f4a336c4130cd90d7e38c872905c60b9417386a516da02741fc808506aa173c2eb85d90afa0d7c2098c530ec50d86337871906b6131c1b3858f05ca0b9c33886990e5a2db404e83fb06c2176c2ba85c5081a1c945eb85970cee2f44391467186b6131c16783670b1e0b8c17282e707f202141aa85cf0bb20d841ae809d081a2db4106869e8cdf174c38c465d85c60b9c61883f916c1189617282e7082a2ab40b1458f8b1e18945ec875e8b1f10c42c7865786ee19722c7c0c5082e0b941738657014a0d7c2ef85890b1d11ee23d83548cdb0ba417383f9010a2cb2312c43106ee0d9c3ac84150c4919a62ba8c5e8cb7160c2ad86008caf1ca41b6865c8ca301ac0a7464f857618f614b81848c4b0fec17482e70bee157417282e706be029432e460185d20b9408d83ba8bcf0d9c21845c7814e02943fb43d3880e17042e385d90bce0d8c1e984268bc72dbc62684d68b8b0b9c17485908b370ffc29b45498062244c085451784ce18ac08644a7894e03dc07e87c4894f1ed407c88e081ab0354628406388ca129c17740098012018a278c00915a113b600485168227002408944d380122b9a22bc0091685002e004800a88ab002427641e9801207a2228c00914b911360048a5a888f0024404443f80121892219c0090ec10f36004875a8757002427842ef8012115200ec00900390926289854880131b04137824900120bba124c71718320922048c29301210bbe2268447087e11441778c0e8663022c5bc8bda85df115c38b42dd85a22fc20c3c187154109561fb834507b5091e22f845d0a5d07e61b9865082a70fd40a941f588160cc2022c02b008907461978b1083270a8454f417382e6064a0cdca150c7905f6207825482f7259c5904179852617120bbc2a516d504262118b0481930b040cd40c385620bba05cc2cf041900661c483aa802f0aec420401183ea07e44df81f313690026004871704de1b02004c44d088e10fc22880091832303a004c2d7048e002405c86a302f2004400b80c90e0e006437580c3158a02a453689b5137e17040f986c103f208ac36c82951709006616985e30031032600480b9089a111c26982d3041a00663a183ef052e1a8c0bd8011003205f40bb813b0e0e2f9c090858113da15d4147815705621b640e880908173113422383cc81230aec5fb8be68013002432d406d8476166a004c0c50012005c0bd80b901920b440be828f0562024416e8c1900da195c0ff8669133d032606486a305760a5c0c2872681930b7438b40b9818a032405c8c7b0c9e19b2064c0c9018a0b7460c806d0c0219bc08486330562027466384328cdf032416e824681933064064443388661b5c36586d30da20dd410a8a6518610b7616e82ab05962a2216ec2dd0d460b7437580c50172028c63d866d930e19a604287268af702142bd4657848e0052328c213014e331a123c2470e2d193e32b86a28c8b0a745e04099986e30c2036c009002e024c0bd8177041e01b404c82b103bd01b60bd81770556077c036460186ea1c9a2bdc57b01462a0a26cc29707f2055225ec0f705d9115e2a887568493115c12482d70eae19cc134854d0d92)) (q (ReplayFast.packedGroup 6 0xf12234c1e508d2077a340c42506e61a02353c3ed07d6252a349c90d190d1a461f78ccc839708ec0e545f387de17ca114c2290f1a153c3c8879d083e1a345bd85130ede1e043428679868a02a45df46558d5a153c2a889648453195433c8229084a09e4356868d16f6197e1be86a68cab15442a7822904f21a4c4b242298452195413588bd06e6249c49087c1080e197a32ac229117a0dcc46e840718761a42114c5510a9e1a4c32a894d12ca08a45e284af181108a62a78693129a23dc1498229106a1abe15d81848453153c3498407129a255c32a8373045202142298ca70fb91a4e212837d06e61a345bd86928d5b24cc2a58930845323dc4ab88cd052608a464346ab870e2baa354c6070aea249c4988bd10f811a9e05f89b90d4b029405387f08d4719945e2469f870e0f140298aec8d3b08544214681817e0df4340469b857a0adc4064699928a03e43e646978aea30c4475469587920f140958b0e8d2702fc3404307860e078a1cdc12908420e6a16ec1c105b91a463228c0101fa247a347c2fd067d1a2e345868f063625da347ca1f064a25ca345ca1714360c8c4b84689805e00dc0a74537856213cc29b40c7818e26ea343c7670ed603dc3c240c7818e268a342c36b0f211a062e389b88cff08543d9467b823222ca33cc375124119de1ef8b228ceb096c2924673857a0b1c45446719546185c547465587d21952331c3e907d6250a32cc3e907d6207232ac3eb1289192e41a854b106517be1b587928b3b1e742a5879a8a831f742a587da848703340698271048618ac3cb84250a820fbc32587d512ba253c204845284871e5c212854106fa090c069879704da195405f89b88487034c16780cd055619b42118bc9013613fc32b82e7095a090a087c02b021d15062f7895886cb03dc60540d3925203341b283ff0f2e251c1b6808518620fe42bc856d0baa2d6c25785350562196406980a517a620aa13cc2b10b2507ee15c811904f205742c28a6d0a0a16742e081fb0a81195e3e7843e86cb25641b2864f8cc624a21b2c0cd0f2e0d941b989290c9e196444f8cc7013a0294319882a8c9f19b432743658cae24a44638365128d19b63e7809b0cce2f222c5c7cf09a6162c22885110a85199e28684508c9f20ac32789468ccb12e425b82ee8cc7153c4ae46598cb2227a066c0cd0cb709cc4374659842e24a232bc8c7042a24a22bdc3750af517ee17a83548aaf155c2fd4655814a029c3f9465395e22e22323cc6318a50336066895a88e3106c5b984c7014a105438d41fb898e07ea13cc2bb023205742c18a6d0b66170413c4365986202145b240cd8faa0d940668797128e227c5f4890f0bae158464a43658c8e033413d847106ca05ea326c2bd057620b21b2c79708362dcc4a3882b098e029420a834506da0aec1b28bf28b1f0aec2c7447184f6191c066817b05a210743cb8afd16e6251c286845107f630c4042834506da243c29085790aee17542d48b5b06aa12bc29482f308e21934477417b8a9a25720b9c17b02e515660bd8558800305ec00045fb82f617ea307c17b0c1d10d60bd84348aaf05ec2ab464d81ee01b2323c0cd0f2e0a644a388c7186208a615c8215071d03363ea8929019a09ec11489470f2e314c2b98a6d0c8e20ac4ae8c3f121d191e152835b098e191c4154229859609ec3cb841d16da323c1338b5504da08a404280831125033632689470f2e314c2b98a6d105610540668ac7115519363cb827b083a0b345b68c8f04ce2d54114864b810a251a114c10d0452130404b89a5131e03dc385422985520b8426a822915aa0434175898e8c8f105405282648c870b0408c862581f2307a300ca651785111e1fd8b6e84f7111c4ac41fb84f607ea223c4470bef256c2f8c5511251090e6138a8111fa090a2f7c375128d17361da88ee8b8b152c4ae458f856e201a223c26f10dd0f0608c8ac08757152c4ad436185a20e440b58123088d0d7e1678a9886530b2c54c41ed8b02160c2aa85b303d90ba6204836b068a2b1405484cb06c9087610e8ac6826f03bc028813685cf121c5798bc485cb123417242e385620c044b3846b0a61077620083ab0a5d05ee0bd81dd0a960b8c3ac41dd83ba1d7a171c2e70c561ce40ee875f05ce05ec20482e304e203e434042e783ba0ca40bd858f0e390b9654d8317009e184a0eec709065205ec1f782e905ca0b9c38c80b90e8a10141af850506c21a940ee85ee86c305ec20282e905ca0f021afc17b06521c6405c8745080a1c245e483610d490ca60bd85510a9e0ca434082730d850ca633685c50ce21d7c09e817b07de0d7c3a484050ce60ca45e4435f82f60ba417285010e8a1bec30083b50d4a15cc1af8bc88b8b1d7c10682830eb2164c39c4537897214da1e0c12117ce2af41e0458f8a9e1c6223dc58117cd116e1b6835487b70dac2134371815e02ac00e436185d20b942fb42e385c60ba417383e90bf10d7e2f5850516b905ee0bd874e83bb0454577417b86e20f6c0ee835f082205ec090871082f705ec1fa836086bf10440bd83f50cfe2d64194c505065107761ed85e70cfe0d7c2f3867f02f60b941738b6d03ba323a1afc6ad06b60d7c5ac43db8cfe05ec1b8840f07ea0f6c23d8329022a1424647869487b70b241b8840f02f60fd42e28581179a19fc23d812104e219d21b8c3db0e89) (q (ReplayFast.packedGroup 6 0x18ac155823504ce0dd420586ec8447145c1cf8229032a1aec11182cb1902102c137868710ee214c175884a8d0f102c1f5854b107e21445638af11701145e1cf85170f1a153c3ce459d81161dec2a7877e8a2f0e7c114877d0b3a18ac04b82670a2e1a1c65c46698fda12d441940b196f60652056c0ad016200721ebc2f5138d0e7e1eb819516f60e7c1edc8150a9e20d21cfc19516f6102c1ed86690a9e22941cf8bda8cd3102c4458bdb0cd215ca1edcb7b084a06b420583db0a9e0dac35143db88161a641f583da8d33102c302866994da2b1c47f43d7832a089c16583d701723204334883508121ae43ff46698596089c64080b90d3218ac350840b05921a9c47688d101f219a2353c40b0d711a66165840b190223d41da857314da2b1c48a45f386d6137a2f7c09d09b90796302860714da15d456381e487d3102c335842717f623421ebc195044e0b2c05c854b106a3204350439f8ae629b4563891685d7046416084d0832f18143038a6d0aea2b1c5b788d2832b065c05c8195118206540cb82eb119a18ac1f587b3118a0e7c1098780873f1ecc204862b073e1fdc5c7826704de0f561b586ec873f102431588c50f66099c4538cc3115d0bae0ca88cd0a96232a0cac19507d20fac0cb82eb0c56250a175c6a7032b065c05c819484270dd404281f581f21b4c0a983d707aa15e42bb85d50bca0d64375839e832b07d417582290bde22643c986df032e1b6c0de8213170206542bb8575095e17943038b631866109c20084e707aa251434c839e8bdf07d43ee819703ea1b7c17585ef0de208a4370862b0dee06f45ed82a1032a255c2bb85f3095e03e42f283d516fa30ca37bc62b045217bc3d7889d0dc6101c36946f183ea0bac3ce46df83ea2534175822903ea167437088a5037a065436bc4b512c90bae36f82eb03ea2532334c11902c10bae0cb80b90dee07d40cb866906d61f74133862b021a18ac15586f1059a1b5c13782eb13b11bc637888008cd30dac33446a1881623dc35089168dd712bc37546f7832e1bd605c86f384de1aea378c4070cd51bbe1b58c3a8d730dac33542e9881632ea0fac1f50a9614e40cb87cb129618ac4a182670996030407c810d13c108ce13388ea83eb065c137819705d21ae41148409046607d4166862b19021eac37683750ef11bb643684530cd621fa0fac2e90452065c35c86ed0eda1e9c0fa87ac8ddb18ac28b86ed194a2092376cca50f2a07d444d46b984de1ae2174c19704de065c35c82ab05d20b3436b836b14410ba617487e68dd7139c61946e981722532373c4cb106907965ed888283170f3433281e503c607143aa818b05dd17be1ba85ee8dcb2f6c3f646e38f3a021c45246e18426229236fc0b9032d189e31384dc8daf0b8406e8b328dab324c4a146c986e61b52363c2b10d91198620c86608d7b1b5c34dc0c50d8d13761b584dc83970a740e5468586e61a1228bc2710a2d19661618658835b19540d6424385761a6a06ac2290485010e02180d48cb3047c648460987fa18220cac2a103290bae09e82ea8783104435e438d85720aec3fb42d9856e2f1a0cbc3c1071a065c0fdc5511295065e1c68197078219642a787a9104223044a680a9083e083448482830232164c0fd894305b2324a36dc3730bdd19661e0838d0d1a155e2a7894c89a303dc60f43c186d6065a1c6c19705f30dac490419785f20f042a888cb0782153c17c88cd07820be40cb820d05060ad42c9838d0f66155c3fb43c1916a0be60cb82f9078219541e085511066144c20f867912950f062a783c1106a1f744a684d104f2216c45284af066113461f5840b04910f061e0865909a119a62058cc88cb3083414185930572198c2abc40b1582109c08c86070cd2242a268c513083e19e43e543c18f4e083414185930cb208341418593104a19a426842f985f219540cb841f0a26205433c892085f324842ab82f905d224ca17cc557058a065c17c820d0506164c45e86db078223e236dc513083e19e22abc19710290be63d087bd05f20ba43e142f9883e1e84289867885ef0be417b85568db31024229c3eb08a5065e0cb868d0ca91aa610887ac832f065c346854f119a065c2a7868d129a065c346854f0d521b6420383eb114a09245c584af10b51b6615c87af0d6b08445ea46a98a9e101c351c3eb04f21f74124c6b512ad065e0cb89211246195420384270c0a17641a284210a260924263835d06162c5c3548426832f24840cb88b489df0a842f944538116114a0cbc7c107d6101c0cb888b1716022c257845310b6249a0cbc7c10d1a1b6420383eb084e330430288dd09de30f435183df032d1b662658932832f17641a2840708420d741858196870b03e446b4173870a05ca36bc8b50426222a36ac36b0f151b1e5cf821710f500ee192803a845308a413886d50d8e08a405c862b0b391b5636382290172167411486c7084a0df4342879504ce1d9c28b89d889bb101c26e446588ca0972369c3ef08a51b4622e8a848d9f21cc629886a88d3079423484ba8d972ba400686ca8d9b1eec3e881510f6d1b2628786c88d97244c09846c98a2a147c33285308d8f10941be837314410f0e1e185248d8710dc58c46c193b628a41ccc39914311afe6578a1c8d7721d435cc54b10e51ace5a081e28d5b27a44bf813f13f10e561ef8677072a) (ReplayFast.packedGroup 6 0x10341c082550afa0e7c6438a570f6d055e3e5815709821eb425a87ad03062dec19887b28307056c3dd834b0fa9055e3dd82b70f960a640ab876d08e219fc15b8c2c82af1eec3e583f705320d343d98ac5056e160453685750b82055c0aa807b01ea0b6c3d581830f6e08ec64381ed0fa2045409088130fa90d363dd841b05a607041108b7b16ea13342a287d5087e14145f386290b021edc2ba82ad03122dc40ab434b826a04844f842e788c609720c1c2ad0456060c53f8c9d0d660a34232427b8a260cea124c7dd0f8215343ed403d838a054c04382e7128e0fbc0fd824905aa2f24282803d052e242408f8229069500f61f788f9023e08a446a8501007a247c4428bdd0bea10f2124c15305ce07ec04383ef128e09ec1148249052e0d2e47585010da907ee0fd892086930d2421342e784ce0b9c0e28aef022a0fbc0a9834a85cf099c173434b845223aa173c08702a6251c1f788eb04f608a61148b6e84f7047c08d8804846703dc07c88e6838b054c4a68153038a08ca124c153124108ce2a78920838b021c0a9894707de242408f82c30a12178c11941979042054e0438153049215440cb82d504f60b9c0e28501007a0d2c20283eb0ddd0d2e62f8bdb1135071621282d703890b9e5e4850507d60b9c1b58297080a19ac1a688d104f2047c64988ec85cf23d448a82b70aad09ee04381530492065c5e485050136131c16b80d3121e0b6424583eb0b9a23bc2b985e30bb204542f78612832f054c043855104f60b9c2a8827b07d6065c41942e786d60fac1e083bc84f7256c415840b075614044a7890f01f219ea124c2d70c9e101416b8425035a153c1f5827b11ee14041b5824884f7101435c427794de088e14a82b90c05065e1b583c082a7054c0cb83eb010e24a4445840506e9065633682d501362f2457782e717621efc613415384ee0ac40cb8195010e24a4202815305aa00f446e82f90cd5054e20283eb1266164c493838101f2088c303842704f6054c1a7834b0bf10dd65ed85750c0e07921a4cc690c0909de0cb808704ed0a8e2b985eb17b909de21288ff09be24c408f84bd11ba07161348b38832f021c13b8197032a0804109809b1792121c21182ab059a00f432b866d15e607146138c3309c22a02109cb8f0401065e0438277032e18ac133826f042610141ea421392ba227c4a7836b0db1065e13b8195171e03543158267080a0a8c1ba83eb042619ac0cb42a3880a0fac3c38795076a19ac13dc573069215da13bc6f3032a021c13b827b06d610141f584270c0a176428c809a84f7256c583889e84ef06545c78685084a021c0ca8b8f04f610141f584270c0e15d413786cf0cd6099c3c341e585f2109a0cac1950546079440a808712520be420583eb084e19ac30288dd0a02112a0f2c0870952021c13b836b08160fac0f2842689df1bbc5ed427784ee12a6415836b077b10141f584270cd6181430387ff0aea12a428084ee84ef17141f5836b0236102c2138ac10c0e09dc1608575077a324c5da45c595260352151c1950546205404381950546137c08d83eb05f22b0416088fe89bf17c449543e98dde1b921a6c3eb084e181c2ba866b17b621fa151c0870546099c1a688330ffe1674405434d87d60dac1a643bd96de23421a6c26707d10a8e167882b077a0d344ad82a3113d0d362b98a6d06990ef641580cd045a32041d5c34d15e217321a6c40b158e243a127c5ed07790656043834d06d60652114c0f7111106564b483eb049e06541ed862b0756209c21386050c0e15d4254822887570fac412822309bd06561f5811b15820b24160890104ce0652127c969084e1814536890f049e20aa1a6c087075625a4325811b07d617141b584271582181c164857506991716325811b084a06b41f5836b15820b1416485c5043e23322e2cac1056a32040cacac1059206521d5c3ab0b8a257a313c36b199116d62da8a78869317941a4452b89d214aa2cec11f0979155e08f85e2832b06542134519898e189a28bc2150f3513de35e8ba089df08a4412448b84d221ba229c2771781112e20283eb0a32249a222cc6d12a9080621182d5142a2bbc31982ab04021112210c22b10b900f615684f7178a1f3c25b803c84530e040a980f90451102610a88cc869b2f6c452422997560e72111c4a90aea0fac1c080f902a62e341a6839c832f18ac47641958c0e15d45b781971001062e05981a11775021e043819516f6155c0438921010e1f2c0438195031602e44a6844b045210242a58897129618ac4a1868509dd062e04386e9010e20842048087016215cc1da8232816329b45638908810f021c0588421032a05b4342412f8fba153c3e04087810e0654058842102da08a41f5867d073d021e212818b025e08a40ca837d16f60bac04b89a1010e16720fac68d0359062e0ca80b1084205b4114842506fa02e437a862b012e114c11183eb031610240fa44538efa1e7420484530f29088e04389a083eb0214369889a83171b8c0fa889c825f02c4210816d032904b62458c6b025a04bc1588a8d031502c605882230fba088c0ca854f0a821f0415582350f550e7e5ed87ac87170e2c5d24223832a2dec11183db0446065432582ab046a1f9a111c19516f60e7c11484250a2e0dd411182eb010e025c3fe42eb914a153c44542238a2e0e7c11481950446))))) (q (q (q (ReplayFast.packedGroup 6 0xc84527439b842e20f20aac2a107de05521c9c22103820ab45cb4379887610dc28d435f922a152c48b412f825e1f0200ec065003906960d2826b068700f43ea432983f61d4426382e885df20542a88832834b09ac043415f834a229a096c15f0afe04b216fc27111b90b7647b854b11e908be284884e82db05b411182731091088e0b681ef807a1eda0d5c55111e90696135803d0f6505b61358137807a09a43d5412f8aa21f6a081c1c5025d03fe07f810301fe04a4032814e825b0dcc24b40df823207b40ae81f103de167a06cc2bb0db901de1fd865c80df0aec225405d824231bc5fe401f80ba007c03681ac80c3001c001813a803f007c1168222803f036400f80cf00c22bbc03b80df036a01ba067c0dd0c6501be5e4806d00de0c5c067407795de0b5416f86331792026c03b882881bf007c211816d04610366036812d098208b409b406181b218ca00fc01f00bb08bc438401f826e06d409b81ab00da04dc096822b00de018409e801f01be038c06281a500ba083415a820f05b90176177805c803f007c0da8136803f007c111c22b026d06ce01b8304819f0d04067893c803f018409e801f044a09d2012c46f0b42140a00fc231044606940d581b3004a0374036806f06f20c644de8a2d140e25e44d28a0b0652007a02ec7b9026a27d44f9896d13fe0174194c45909310b7649688a117aa2522067ca5906d22522012c231036606ac0d2806d00de018409e8223041e033c263846f004a24f416e836914b10bbe3dc813513f627fc193896c804b06940d581b3019e01b4062831905de1ee409a89f513fe266c4f9896d08b211e4012847c85df06cc289841f068614941a0846b09120bbc28184ab0745033e3a887b9026a27ec4fa89ff133627cc50080cf12d90b7644a881f0b0e22fa14ac0050acd088e036812d026f018409e8274825b08ac260406d90e209a4111806d045a0ca4111806d045a01845c7813d0c56043447889110c5603dc1af80c112c604b43fa88c3196630fa096c29d105e0b0c11d8119082e30fc10e81ed0a762792059c4d515bd01b64788061044601b421e8221038204f414a868301660b4416e8205025a04dc5dd4295922204f413c810d01ee0e6c3638a2b052a14f4642882e852b20c44a981190e8d01b6036892c83cf259c0f3406d91e2300c030822300da20bc0ca80c112c62324149813d0562252448883f90476104c1a284cb01ee2dbc32e85730aee083c13c87cf0b6e16ec2d4810d12a206ec0e5839318ae279a036c061027a088c158815b052a14e42c9810d01ee1f3c1cd806d04ea1b1c1d9820d0ea2139c1158a2b05120a2c23785310a66315c26d83d509e22b0c4ea847313ae277423b85fd0a150a560308c03027a088c13c827504560a5446482931222258c11d811903da30fa036c471115a01b420a8a0d0b4911c61498911047601b408c81f70b490a6e1d58b4505c103fe5c380ff06e10a36265828c82fb0a6c0de817c88cb103c32c8509023e16d222bc29b0b4e29ac2aa439b8f7204d44e84295821a03dc4e9422384461f62126c3870c5d088e4a4806111420e6c1118963057a2444438824d04d223c2126c29501ee0932111c06117b615d42e185730b5e088c5e4891105b22564282811f09ae31fa1cdc8a117b615d42e1857314da20bc15d8bcd12b2088c4b18c3f1221088e5bd822311910a363a685dd06e909061cd8b8684170a2414682410415073e1a284cb039d11361a283b482fb132c0be427784ee2b12093c2210382049a0e7c381039e1d32225c2970ea509361fc808b111a15dc2d4855f047609346468bd4840f0ac40e081e1150e0b4c6118189099e081a030c06101dd049e5dd82d10166048c093818b079a10fa030c27310e10076030801c887b0b4c21e43cb879619dc2788534832b0ac40ca443f80d20894073443d8b160f745b98545099a195a1f8caff0a490f561ef84b70cca14b432b84e487832c545ed43bd97321e921b1c5db06c50ed62068b7687570fc41a283690bf50e7e35487c0855f0abc22b4375881a0d141b48cca86ab2d7c1c08b98869f0a740c2430b8586104c1ae874d0a7e0c2c069850507890d361fe83ac86970f340f14265881a0992198c4e90bfd093e5d1824e82af055c18742038a1218a20c9c2b90476080c11140ef8fae03bc0c9862b0fa216e43db83ff16a61eec3ea866f04932d243d3419381de09243e587c10f5a064c3dd82b7073e2f542b98217042229b43b687b304a22dec3d38be70fa9064e3d687c10f961f741cf85730aea170c0c982230f65064e53682bd03262f3c3b64193857a09443d38c75022a2f543dd85b90f6e2f9c11d87d5032617443e842e187f22e4a124c0ef05620ffc29984e70b72164c36641e788ea079a0abcad309122a8c10440ef8fae1f2c077815709821f6c3d684b504921eb425a802d144632841b487c68493025c4d2808501161d920abc7cb0fb616f43b682a9010a055c3d382cd16da0274170820f0307179c30041578b7a1db43ed8c530ae629b41368ac50f6503be12487d70fb61f040ab87a70f9603bc3b68c310af217542b6857d010a1a343ea809b030619fc62e87b283071f2c04283f715ba0d14206825506aa0dfc1c082f30fa20ff422683a881df2f2428685110d1a1f5404d82d5083631dc0b58a1516aa10e453a87d101de) (ReplayFast.packedGroup 6 0xfbc3428407054609140938155025d04b60a980b900ba0334138815f07da07ec0968be70422160460387ac825b04b43dd415f8fb6084448a4155880a33320a9c05d04e21db40a98790826f0a745c481bd16ce15ca093c90f113e194c61040a98d920fbc20384270c0e15d40aa409182f22fd41e9808785262ef202ec05d0122021a02ec05d0686024613881370a9e024423c8102812302a402e8b7b0ea21a340d284c70122057c3ff82e911d5024604880a9041a0a0c2c9813716f61a341c68751098e049c08a818b0916250c17488c48317164c410882506d6101c3484137826e01740d288dc826f04dc081827310b904de0548091024e045410682830b260ad434688150916249a093c20d05120e2c14185130ea20f2c33b84f30a6502a602e80a9034a23ba054c05d0c9e02440548947024e231c21e801b113e163c4878b8b047612bc5ea885b03a6133c4a74127824e227c0ca827910561a4c4a7412785721ad2054c05d1251024621281ad00ba17dc5bd80a90aa2024446540a9884a06b402e85f716f622d4048c1f506520bba02ec05d01520b2c1138c8104e207bc02e80a9024e09c404881370c56079209bc19303f6321c5a485730f76098448b41278596089c1378357050e062a054c09102060244054826b18e22372054c0910152195413c885b095e0bac093854f17162532093c0910152195413c885b095e0bac5c589208153024405483db024e153c4ab81f3122d049e4938b4911fd02a6048805d024e0bac20280a90a9e04844a640a982422482048c05d01220b4c054822704e232040f740a981220174111801b04d604dc3ff843d015104de0d588dc82430fbc277409180ba04dc048801b024218ac19e412180360482109c03d0f961f6c58387ac824307ec09087bb122a03dc08d82ec82430fbc10881210582125c56041fb8f4e0844405413784e2024602e801b07de09142028091087a04dc1f4812f190e2d242ba85f3121104de21e84f510b612bc09b81fb0a0a18a44418b8b121107ee21e83f10a8504de3f68b8b104104be1f7840512160fa444d83c11285024602e801b070a017400d82ef03f6048416083ef06d62b0202ec16d00ba04dc315803d012204bc02e87bb0f661f743e88249171e136a09bc12f012204dc16e812f012207962a0821106bd04be0978091026e01741378848825f0174048812f03ca22bc0be862b04221e7c5a487b084230fbc27841e5825e0174048826f03370fbc3d58cbd0fcd04be02e82cf01220ecc10984231792026c5778bef04de141408a84ab033604bc0cbc8af02fb1ecc2ce88ca825f0f9c09782290f7504be15f85e30f550246138805d80ba04bc0be813703ca09e41b7809107de1ecc45784f102bd024613c829701221edc3ff887f04220362048c279007a065c3dd839f01210dbe16c803d0f660e7c3d68bd50f950cf601e84d7032d07961f7840502da064c64385750c0e109c01e849683270fbc3e884f112150176097817d0a9e0174466819303c907ce5a4826b18e1064e2a7850104f231c41758193122d079602e817d0a9e255c1c083ef080a0ecc0b68245190e03f42bb85750bca181c1ce842705e60d9c1b7894100d60cf456689da815323ac46883c110fd01760be812f080a0174200827909ea216c2c98471108e0a0c1c68af30a8e0f841d6827301ea298c2b98a6d0fce2f9c5d4816280bb05f4097840507de079417c826b07d201741f588ea80bb101402e8b4907d6242202ec90b1286024411d80a905d207cc02e43e9904a208428587fe85f31fdc457815f16922312151c3ef07d220820f2c16d17922bbc0ca8505022a0a8c462890b0326226a0bec8ff080a05f440a8be714da18141f781e482fb0fbc45a812f02da0be40be42a38546321a0bec933099605f43a682eb0c6a09e42ba847685f32f2404d863315de1414263809d022a0be2097c3ef069204dc09784dd11ea13c448a44dd87de154446e84f111fd0d26212827316710be617c8348870b10940d682f1816e2452130ca6d05e1059e07b8384809f0c44564804f02cd07b65f381210526024411d81ec83e3109c15c86050c1a17642d7856109ba09840f882da8a171bbc64344f1823e08a2198c38106610d26202834885cb0b945e443ab968a0eaa272c61b0622138602780e6832f065c3d344df89d22c921f5c3eb0c4d0f661ec835c87af0d141da85cf07ad136e0be87ac89af04dc0f787bb16921f421e6c6e70fed0bf64ab80fd11ed07a625789c6821310cc17e8b290d1d02be33988b7057e2402055c4cb116900e63198aef021202bc055812303d2052c1e6868b0072078a25cc0e703c601a4032818e8417144c34a8750840f088416983931846081c05684b90416172202ec2c100b9133e14e8a7a83cf2c240f3420184e2080225ec415157d12a61fa8c58894b0fcc2954499966203ba24bc7a901dd0b1615d82c48727023c1c9438b8a1e0e2a0e2c13d038900f609e803c83db0afc0f6439587ba0e52245c40b183a321a23ec2b90ff111e61398874858b0b2416288b682ab05544438c8710f905565ed8155123e03f446a4477990e249a125c995049626b2239c4b5126111c604d8bef094a216a075c36701d511be5c380af015610cc0948651087511665ed88ea88770e1c1204133959e04ca1eac03d025d0e8e55486188643)) (q (ReplayFast.packedGroup 6 0xa3c3ba8187011e05520b1c6c30c2105561428c4e807b05540b188f507fe00f45e987fe82c705540b1803d17be1ffa0b1c8ed034a058c3db41a585be00f43ff81a5046a23ba0d2c1fb0f0e08e447683f311d630c40d28572847300f43ff8bdf02a907ee0fd88dd007a1ffc09182359882153447b41fb8b7a05520f4c4110236189201ec0a30f0e00f446e81e90d2e16020f4c0a30f0e00f461588dc814700f446e82bb02aa028c3db81e911de104408d8bcd0b0216142c185750aba156c62f88ed07fa10c421683770836238c47588f7061a0dd429d83be83d31edc0aa859711da058e0868ca48147028c43f803d11ba055409184190b2e23b4218842d11d60fd41b3837707fe10541a288e311ea0bd414d807b046a13640fd82550b7616242e781e902c507ee1cb8a1917c228a20b1c415007a237415d8ac502c6229c04e81fa846b10541b3803d11ba0aec2b9857914da17545628163138e229c04e84af03f708840fd40a3807a23740aa80a30f6e048c2cb88ed086223ac1bb808b17b60eac47140a382aa04f405188ef0b2e23b408688eb01f2022c4c78ca111d623b44718b09196d028e01e88dd05762f342c0857508b100f60aa80a30b7a1e1a00fc03d003d01b601e806c81df00f40774229807a154a113c03d12b1088e01e87d6830700f44a4416d807a2442051c03d11e205b447b85d311ea088c43f887904da083c45380a3007a23c42e988f511d602140c1422387f62e042bc85d517d223aa0b6c2c9044623bc5f985810aea116443f826d02d9088e01e88f1018a10645a788f511d6021432388a704da025c260870b134905b60b688a6843f249c2a68954842724fc48e854d128108460e08beb150d04ce4f7813313750806206853f0c6e18e42ad855d07b20ee20fdc1ab038210fc58580e683f3117458641f387fe10a20f2c1e5094232843bc41f1852e0e3c62f41e58936128424e81b1018a07940f881d307fe174c11c8771012e07cc35280bf03de26220f9cbc901361474561852e83e332ac24e81b103e61fdc0f981f103ca031424e81b1116a0d6c05c84c7019a230405284110b622ff20f9c1e509421f9c435885d06da0d141ad84c7097907c60f288ff0a422d620f7c083010a20ea0f2c2d7018a12740d884a110d6210c05381e50d1a026c06984c7052e09920f2c843014e1a7406282d7046e02fc4e141b18362073a0e9c3ff09a5073e1698afc8363199c5ba41ab85062c720cbc40d07022e6a0adc4630361048e01c80fd84e604da01cc1270c5a0ff45ec8039129623ac4a18a91121100e609380390c5a0ff41f38bd902b60d1407e403988620ddc5ec825105aa2bbc5e4809b019e2fbc091851109c62bcc256828f056609cc290803910c903f6419882b104a1ffc206838101fa137a0adc1270c5a0ff45ec8273032e0d140ad419792b623bc4a78a91121d056e20a815b10da065c5a482f0832f0e0447a88d1174611ea093c127032e0ffc218842d06ee0f8420181c5032610c41bb81ab128e24ec4a7808b07562f6a0d5c1ab18e624d20d5c3f917b615cc13981a506aa21b20d2c44d11d9065e23c854d032d049e093865a83272b24188861b159a053a093c12707fe10c4216837707c207140d28957114a25340c98940834b0ffc2188377085a0f840e281a50356225c1fc834511360ed432041c589ea2cfc42d41ab88620ddc1b383ff0cde09e41588535095e06ac4108203121106ae1fc81ab07f207141eb82031215071649b8b49120906ae40d83d710490696475887f11c609e4476819385c60bd450c4127832606944a6896511ee0fe4206834517be0bf40938956834b0944207854d17a62f7c4a588cb122a0f9c0e78954833709cc435419388f2064c2a68833040624520cbc27310e5065628b87828327153447a418b883a0d820bec03d114105b60b288d082bf00f44b04155807a23c20a9c03d18c104de01e887080bf0c6402f412f8a9a20d2096c03d105d049e1c084de820700f43cc40d5807a2322054c03d0f32005601e8014812300f4496405d857611f201ec16d007a01740818273007a017443a854f10b90176137803d038a09c43d5403d81aa00f402e842501222dec21e80d3012e1a141be80a9134204860428083112d02a6202805d0efa04843c8409180ba04bc04d84c71792141406a82d50846049c054824517de12b434281370d360244096412f824e0174340412781520a4c01e805d024e1e2411d805d0d1a034c202878907de026c2638bc90a0a1e043c8868503e1049e02e876f08160174054878101aa00f45628a6d0c0a049c13c86630d0a109a093c781158a29b42e082b9052613dc16d40a981aa00f4122812700ba04bc16a809b1792108c5f78471095a02a409bc2b117e226dc540412f86e60174212865e824f00f402e878c81ab00f41ea8349007b09c402e803d01aa09bc3d58211109d00f61388127084613fc04d824500ba10940978451026e0aac31584f3046a043401e809709320df42368a0518ca092a09bc271042504be09380b9040209c405c805d019a04bc096817d042204dc3d6412f80ba1db41088788825b220c0fc88ae824f054c02e8127055203544fe820f043e04b431583ef0d0a101412282f907d215ec0aa8942825b049c02e82a913fa087c06a826f04e2066c0cb412782a602e402e812d0c56) (q (ReplayFast.packedGroup 6 0x60c0f3822b10c9079e192897483072c0c512401f803e10c2055c0ab126500de1ef842a803f0ddc07281c3045608b400f806f006e2aec59e8305086e10e41fe842d03ba106c033401f86ee060c00f8ae90606165c09a4183803e107421880e301ba0ddc56c816915b62ad4145818303ce182c2cb84d48387007c0774183850630d200bc1830fc6215c42c8931002e07a20c1c2970fce0364437413f85320362037c9db12ea04fc4f7401f8306328411684210306007c0e1822b044208b4107826b024600f420c826516a60f7c1ff81ed0256080c1e2852100de1a2c18085a10ea2019a037c93700de206a101cab1155e110c21b8503078507b60a783c9078e2b3458941cd825e20ca0e2cab11656003c001814f04d604420b2c46b0b3503a61ff85b916a6048a01cc8b5102a0594494401f807204140808107003e05240cd8221045a03a409188b5125220541fe862d02cb24cc0b288fe83370dc430e40e98072041c2cb801e807300e4071819a807300e40e18221030605f41bb814f15c62c040744039845a07340e280070006060c0e1814f044200e42cb813a807310ec56b80cf018600e445a891d125224cc14688fe839b0ff40c141c5830610b41f084f8838703940cdc4310305065e33b8ae0830709ac00f41038386023403c834708d1030e0cb8183033603bc06180b112420454647882102322422061c0c3129602c449082ab03060ffc01e815f129a066c0778b530b2624244a384651285030e0af894d0186208401e8183038a31d42c185b30206057c4a6819b01de196448441c582be253420b82c9033603bc0c183fd0466307a061c03d030619bc4a5841d0185057e0cb803d016224840c185d31296106c061c19b01de111c2bb85a91212072c2748b568163060c06180b10b56252a05bc5b907fe0e1c12540b18186066c0c180b1007a15344a68249016e250a058c0b100fe057c2b98a6d038a30ac41041c581861a342a6894c82bf030c0cd80ef0306304462f80f5050a250a061c19b01de060c4a380c310420aec20888f30236057c2c0894b0aea07a42238c1f128600f407a817989fa1822061c0c3129a0af40af854d1295057e4a3819b01de02c403f81830b7200f40bc88970106085c0af4179830616e401e8279154a250c27386488187251c14b819b01de02c403f81831792242428282b7023e324c4a183fd032e00f42f1817907f6085c4a580c3112d065e134886a816307344a681830162208412888c10996030451340b1839a2534209819b01de065c0588942832f07344a6818303da0ddc0cb8597128d065e49a8413033603bc0c1811b11e60c342c1854d0ab6252c0cb83bb07fe250c1bf81c483db10c40c140b198be02c42b941cd830607340f6894307fa106c13d8513085e1a7c5658377161d07b60cd80ef03da20840e68b7b1182243462f41ed8d1a07360cd80ef128e242408f81cd079e250a0e6ca71030505ce2dc803c82bf0a5c1b2410396a6251a04ac30f039a122419d408980da057a03fc10300fe1e6c1ff81ed17a61dba03fc1030862040c0f6876f00fe1e342a6879d0f221a343cb841d16aa1e541c08633013a0b542a384c706ce10341a28ba306c501fe3c48267007a040c0f6876f17be1e5427482710eda03dc15283fb191e045429380950476072c2d285ad0b5e16fc2af84a50f4a1e5c346879d05861e445f2826304be12c42598351011201fc1368507074205cc3c041ed853e1db4138810304ee1e6c1ff829b03da1e743c48203046909de0f6879d0a9a1e320f6c78d0536040c20d81ed0f2e2dec13d851304ee0a8c3cd80b70f2a0ff41c38b1707ca2ee2151c103041a0a0c5bd878108360ffc0f985350a6e0d9c15141ed83da1e3213bc77d0f1a09dc3c041ed820607b414d429f8536040c153879b053e1e5c159878d0a9a1e740f6c7890c5207b428281cf0f010ace14f879708220a6c08182b30f3a2d64282821d0f110ace14f8797054e1e6c14d82c907f6305214fc78902320b0414f878d054e1e6c14d810307f603dc2f18c1f0a0a105c5ac879c853f1e2414d82bb054e1e6c14f823b0a9a1e745bd87810473037c11c42a782060ffc5a98789053608ec07b82a70f1a0aec149879711e6036415985810562115c3be42b3854e1e3414d80fb0b261e52153c1030ba61e7420b829b0c561e54643857314da2b1c3c442a38206106c25b879109da19e214dc03d04d21de2142c4fd184902de16b8a910a9a245c34680b6840314241004265970e090406e83df15ad00e6237826b007109564b3830682fb1074153417782ee2d44445417782ee1fb444f888302fa10742168b5507fe226c4518a91007a095414b8261823e324a12ac26b0f5905de44f817d08222d4444582bb04aa1eb408d88f302ee160401e85750b72317c451889b07f6307c1fe84fd01ea0eb41bf8591068a225a12ac2731079092e2f085d084930e1c20c83fd0a2609ec4098acb091218bc1f2845482ef09240be87ed02ee0ff431688a50592165c44f8c1507f2225a0bbc17d04921fb444d8c870ae615dc53685a9110608ec61f8177114a2f64451424982fa10745a78b551136228c54888828473046464b40fb81f630a20acc2a102b2076a11acb530f2d07ee45286d7129906963348820830f046c08f880a812b08ec274809482ab048c13a408f855a) (ReplayFast.packedGroup 6 0x6d618d8050808b328402241ad9612095204ac0250129048e16b8122815f22c40574163888210dc0b1806d097d05ee0bd895a82db11840d940c981a618ac06640b99056009448780c91251009600a8b7b04f602e4289859716a610c40c4867700a62acc29285ab004902e600a841f0a261a3405c867503ca05b4214803704160e520b6c513017219d40f2816d06f502e628980b916f60834144828303860a2c13d85b9036a09a40e9852509f606b45868a6902da13da0e9c1e508fe128c27d82e6838709a40ddc231002e08da0dac20d05160a0c144827b0b7206d412e84fb04d22c3453481ed148106d613d8513035b09a412c852503ca15920b6c27b0a262d4c0c48ca114ee19da064c0c90232005453883cf10d9032600a841b02da2d54064416d802a046416081cf0a0a1484134803d02da0f4410e40c9835a231406480e8835b04641e7413181a62d8c06640ed84e62bda059c1c105520b2c1474045835a02cc1378044816702cc0768181067d03b6076805304e2099c0988bdf021902ce1388267016506b613882670a4602ce08680b307fa09320c4c419038505960f681ef1349016e02d805080db01b40c48377035a05942d5861a82cb01b40c481ad04060ac4299837702ca014429186be82cb00bc0b241ad80da2a941588593040601b40c483770562079c0d6841900a216e4291868b06222b240c980df98aa037a0d6c06d040610b20ccc14f01bd0646003800f00e50626218806c82cb182c0b2830482f30ffc00a4173861a01420b6c01b0ade178a00fc341003e01420afc0531205054e3458050825b0bd402840c984760aec149823881230e041a2840d049d01460288015025a19bc064827104ce2f7c04884a7190e304449c412d802a09c4096815302be0ffc315810d16a608aa0afc12d007a054c0648447127d04b6096815d8b720052096c12d019224fc0a98bd1126d054e13887c6825b032409680f51822140449f412d82f20052064c267007a15cc5368015019204b40ae81530b7a03320aec27101de04b400a80c90aee179440d8bdf127624fc2528936825b03242bb85e50ae629b400a827110c619bc31584e7025a1e8c40c84a9102d04b600a85d3128219bc63a8623002a19bc2e98271014604b2064c905002a09142bb85a904e202e407781cb09ce218c064881b17be09bc36240c98aee16a40e584e7053a08ec2b985af14da157c08c82c1019230fc0fb825f0502057428288bb032206ec04e8525059608140da8868825b1e8c3e48c8b0ed1040e042859881f724bc59a40b185820612028c0511239028e2de801480a302c44a0801514e2014400a812d117203ec49d868d014503ee49b8905052e098408187c680a304b402880fb0116057a07dc12d01f60fe40af40fb80a222342bc85d5002a022407d8367025a0b4c20d893f02be0ffc157834506b2151c2a2803d095e121c266852f03ba139c49b8151120903ee0448367025a01441fd815f096a2f6c0458b4680a303ec40d80b11282014400a841b05a6151c26380a5185610542c2855d03b2057a0a9cbe71209014609680fb1036223c169801508361514282807f00a22dec471893b0c52241209bca71002904b6058894081f70054128837b011103a6134803c81630b5c0588539042502c600a83ff01d203bc5a980b081d303f40b9866f126e16ac40d80fb127502c613883ff17a604b407480b1103504b613883ff17a6203c07e8937025a321c0b9412d882e15f41388919182e246a058c0b100fd03ae180896701d5020e04280831121037e03780ee816302c42dc803d05261aba051c90505720a5c08180ef025a04dc40d886501be08ec13480a2826f040c077841b16aa0b5c0e9412d81de106c3c782d706f613140e9410384e6219207ec4f510b6182459e8b6881d713cc53e40d5968a060a056c30519360c0a048c4a718222392047c41900290226218801480f7094400a4051802a0e4c1698c23015a070400b8207055a040c0478c5b0d6e084403d805101860d1404883fb178615e42ea80eb06b10146103894b0112081c00a85bd1262106c16981c1002e0e4c61180ad040a0ab4081808f00a2015435b821100f60b842b98a6d122a2f9c4ad80a9985e2d4a048c4af03c206240d84089855a081c00b82d30726308c05681c1040a040c04780510c2606643f340778352082200dca950395005600a826f026d00560d6807701aa005403f801b002a01fc0448153012205b415b80fd044604b408c841509a101de04880a9025a01dc0d640a982a60a4c0b682b701fa088c11d823880ef05b404882b702a603f41118077042a01fc036808903ea2f241138505023e0fec2f14077812202a40b682b702a603f41118077011106b6054806d0359054e0a9803c83070d1422d401f949a007c0c1897c845b0c14181846b0c1108ae09a84a70c462742110c3fd04a5085e5aa810c84070ffc03641ed818620f425a887281ef03dc01e41e9935629441a88a4283cf0c044b38a7283a7241448e8937056e07c20e1cab90859060e18f8980803f0c9c1904017802e08ac09b4017803e08ac1108017098e026c0c14017803e08ac110801707fa18b40c14017844208ac00f8183003e131c0e1822b044208b4107827b067614440e9801683072114421401f803e28642188a2706ee08842d080e50456)))) (q (q (ReplayFast.packedGroup 6 0x1a4011813f01b2038c00e80a3058a033c00e84d100b9038e00e813d00c6028c09b8135021a059c4e840d9841e005c051801d000201a401182a501c60364051801d02ce046c2088c1f18220b24160857700ba179425288fa81c7083c00b80a3003a00040348023054a0364112820f002e028c00e800100d2008c08d8411026e00740518861019f0b24268803c80d30054034885b1942039203ec0ab018227aa034c00100d20b24026801d02361044051816702c101a600a83ff0c5a0134051893280bb0074051801710fa237c1508137119e235c5638af118890136000801d041e0a5c06c4023926204e406c4001803a018c000815d00d2008c07c8825026e20cc031812e8047005c051823f041e013415b82db0b8615d4011404d80c6202a011c063182220ca000c0630146205403180cf104a017400e804d007a0fd400e8c5f0aee15c42bc85950702188414b826101c612bc2938063002e083c32e8143028a09fc13e82bd022e047401184cf02e21fac0ed807d000218fc114405d80d200f400e83f500c6083c32e833100ba08943f440e387ea007400a83ff14fa14d4273829116fe17a42be8c44819f033c07140e5802a005c07e84c081c7007409e80a304e9033e112813700c6005c06780c1098206941e68a60819f00541d980fd09ea005409b8017094207dc292406980c6028c40a403780d200da030c1530c16022a00ec0151942005403085ab00c2005407780a304e600742cb80cf0a4207140c440cf802a165c139802504d6028c00e80170982018c10780cf017601d4385824308961112067c0a3003a005c26083030602000c21b8aaf015f07b4045ca5f14a2074c4c1406181de03c406780150112022c1a98017098209cc0728063014609ac0aa807501c60184057818101d101860a78061045903a653885250c120de40d940e38a4605b43048ab68117005c04484c1014609cc072826b02aa01d405d8c0d0115033e0788015019e037607e80ea819f005407780f10112039413980cf07fe054c29182470946058c29740cf84d603f40c940bb9306291c0288a5e815f2aec045c983148e070c528406380f6028c0dd806300cb09cc07740638186028c03d81bb002a005c107806501c6037406780c10c3a2b6c05780e9111602ac04580bb00c60422074c0c307f2197407440658186005420e820f098a052c0f9806505b22f52032c0c301160fe403d80a3041e22d44938075037a01920a5c07b0146005c10781771116226c01288b103e1042600b84c100f6030405180ab00ea26c2078cca10029018e20e83ff0b2614d4299884709d6018c07840bb802e00542d584c1145e01d6051801700b3222c23980c2809b03e4412404b87f22f6c5a2805880870a0c57c4031802a04240a581c1041e00c40b2841d02dd00c6084814b0382062c1078275055a00c40ef825718860592018c20f018a062c077814b021209d4021804b00ea01bc0188092809701d40ae81c10096068405d8bcb004a0b443618aab009907764e789b3076e27220d0c135009606fc621416f85a206840b7418b801209c40b2417b895e040a0b2c85d0186213c3f382b70c7902c63f1885f109a215415280b082b3029440a414d84e600da004c00904e209cc0844127810a030a084c69d10b9002600a82730011013e261817680130e4405a82d1083a05ac5c1818b0b960314138866f01a6002402781270211052e1cd885c824f148451581cf045e21d2084c271018a00741bd801e80130314107810900122a6c1d186c30382025c0b24009800e0024138833f05fe06c40334109800e00245f6810910da0524291843106661b0208fc5230c120052079c377002902f605f80bd0096323a053c173040101c60bd892880d7047c05387ee80cb03e40ac4059811612d41ac403784e2007600a814b029a019400e861d01e60774038401d80ca0164017830304d6007400a814b029a198430d80370422304a01bc0370191016600a814d0442019402c819704d6007400a814b029a01ac21881d1104a1b0428f833b00f2034c093881080f319dc5a9406b80ca01640cb826b0766064a032c01d002a052c0a6806b0416034c2188335065e0884609851f14520194412839913b50196577866f00cd016600a8059067210c202cc01d002a052c0a6826b0a4201642168677062a304c06980f3006d016620e8419181a304c069803782aa204200ec0590426053400a801d006e081a00ec05906f60164109802f0e762e9c0328015029a0384072872b060a2ad40f184c3040611ac1f18389003a01e43b981231071084e10980650296053418a8523075e09ac2908c1301a6048c49286b111b1084e03280590c36065e1098a2480cb052c00a80a9152e01242d5826b00b2065c5878313175a10dc1bd86c300ca039406d84b9031e082400884c3106d02b601780ac843b05cc50e4213943a06d450c42118a3e182202cc06b00fe01640618085014a0db406885690ad629b42ba820d88a62fca105c419086210b41978c2e815310640544207805e0c0c101c3fd09f107de1bc851f14fa211c25f81f58892146a0f3c3df16a5065e20c80370e3e065a0f0c1cd102907760a6814b002a03cc20e816b05a2236c30e40f3883a05ac144861d00ca036c1b8803701e50146192805083b30da402841d3864601420e1c31d00a1) (q (ReplayFast.packedGroup 6 0xb403e8815082a0d9c0618345000e131c079892902e60d742ef858917ce23fa003c0c3005a01041a2807d102a004c0038011003e03cc55a807906ce000406280dd12620fdc0278023026e24a4499817302fe00cc51e404f81e600040d6872b12ce016404540418026001c008801f01e62ad40168079000203740208023004a06b439589670116011e26181fb0a9a228a020c0dd156a01040d68967009d010609b821d00e100ce5188a4f043626aa00fc0070022004c00c401180f203cc05c40078022123c0798aa3086e004c00f800700320c040d9830502c200bc046401981e6065a003c0f300222a8c009848f086e001c1808196800f03cc551801f02c2001c06c81b300a20c12003c10901e203cc06d8169028e312c00383050031004600080410066036c0084033802601040f58033086e03cc023802b01b1014626a8198808f01e4000843701e6139400980f300a2008c1804033886e01e40798001003e00dc27280e7006603fc14a830500a10106009804100f20004079801f09ca09ac019404181c6004c03c80f30002010406d80d7156a06e40f184c310790106000820900f203cc023804109ca12340b6805711990106000820901c610dc061807901e6031418088c5025a27145238a35149226a451d81d50081015e01688b5016e153446540478026124c000820901c6030c03c80f3018a1454463817303d229444e48a53146e28f455a81d70081004e00980e3090a120424180c300f203cc000804701b60cdc104801103d205cc0c488c6808f004c241843701e6007418081b3023d004e023800100f203cc25184610026039c196801c802703cc02384a308be000403c86d108c61184009819f15f6036c07980e900f2000401b819100ae0ec402740579696004402b4047836e019409e80790002039c196849f01e60074015c30103660c140cc802309a9004e00080f30056011c053807b00ca127c09e801d060206cc18281990046004a023c00101b601da015c00101e6029c251846101c2000410480f30946117c03c86d108c6118407480e7008e01e40798001006e01cc01584c3075e1b0444d40e181e6036c00e40df882a05cc5568bfc80f301e407080f301ca042400e805115622cac0e280de81cb04bc072807901c203cc606801c81cb01e407080d781e6014203cc0f301ae038403c8b2f1449035e584802306a502ee079801e815f01b457a81790a69025651f897b03a628f2046c013033101464ba8a2500a2286203cc97503a62872030c5c700fd015e36088c480a714740c4404d8206173c2eb8a6d0afa083201cc0c306da01fa01ac387034100ce01a80230252049400f8053006e000401c8aa3155e10dc0718273031e063401980e70356018c14a403980022a8c55781b9086e038c18080bb007201a40f6403980020d2a01ac035003e2abc2468078806b04ac0728acd003e03940008107020204140c0802302ae048c13880950071007e139801f006e037406c401f815e007c000803701b206b409f802300c2001c001813b0d11007e000803701b202bc0d6811d01fa0f8455a801f095e078c02680d703fa00d4046846b151606940da86b70292015c0ce8524815f00dc26080ae836b10cc0d24017924e04b40614015802e005206ec0dd002902b60568014815302a400a41b198ce005203cc0790029069610180148343200c00a40bd817a0052022c0450029066e1428014832b0d3400a4193948a00520c4c1890029062e10b8014812b025400a40b7816e00520c0c19b002905f60f2801482e306c400a416f839e00520b6c33b0029059e5a7801482cb29f400a416396ea00520b0cacb002905561c8801482a7312400a414b991e00520a2c8630029050e5b68014827f2f7c00a4139954a0052097cb53002904765aa8014805b00b400a4117898a0052084c3fd002903f620d801481e3107400a40eb885a0052074c0e30c21039601b814e81c7211c03686c2814f120c5518ae504110246533801480fb024400a807d0b2e038c03ec0151942029c00a807d01de079c120407d802a328403e40e3925200540be8933081e01ec45a82c7083a131447f80c306ce14240558173068a18ea053c92900f622d449982c711fe030c05581d9014d01f649380f900f6030c09680c1015601f455d8a488123038c49880250121038e5ec8014812300545778115125229c45e489270a0a024406140d9867e054a067c48901732abc000804909c1028e042899680eb065410a88ca80c707043388204802f11fc2518b4d0a42005a013c0630dfa0ce423f815b03a2038406d80011482130c013406383a203cc5238a5f036a2942026c28314a9009e5238a3314a227340138a38803b25d450c81c31439005e19d81cf0b41000600e813700c6000402680750c9a005c1078bd5018501760ae803c802f01340008017113d0076000805d00c60074000804d014602e4000804d129e013403180010c9a007410781f080eb000402ec0a31252013602680a30046249c0318815004a24cc20b80691262007432188fe809b00940318069039a008c00e805d009901a62d5801480bb0aec0118025003a083c2a681f112ad013615d820f03e22552011c5970029000601183b300c6007409e813502ba000408d80170982013403a89f080470074000811b08220ecc0518017041e) (ReplayFast.packedGroup 6 0x860638050800f001c010402f805e0142042c09900a1020e0938050806300c4028400980120142040c0b100a100ae015805080b7016c028407f8206014203ec18300a101d600380748027004c003830a80f7001c5534079998a014203bc00701a501ce300805080e3001c2a4406f830a0142006c007001901b65d7805080d7219c028406998620142032cc5300a1018e003801317f101860038b9480bf2f04028405d810a014202cc0d100a1015e06580508073014404f8175047a014404f80a105ee15640408182806f001c02880c307f2021440a8039006e015c49982c9030a0d3c02e803e80af001c0288345082a009406988ff17fa037c2c2817d175d00a6003896e802b001c0098169193e23f400a802904d604740884055814a0142026c01301d5011600380388087102402840338026059a015c11b00d500a60a6814e8047004c003827104ce00ac011814302960b3450a818b0c2a13540df80bd01260114059804c8047004c08e827104ce0434015813501de01bc0098167000e008c061802b019a09bc13881c7005204d4077818700a2018404289848047001c01181a7005603341378271038e00a4133810d026a03bc2278187008603dc4c64023800e00ac066808900020cbc1378271038e00a409a81dd0046018413680428057001c138826700560434019804504da025c026c043131d01161388267003100ce138826701de03dc009800704e200cc1668c1b04ce00ac0868051024e263a019c00700c2001c05f827100661b2c02880c3010a262a019c00704e2099c015810d04de030c03f8085131600a401980a9000209c4133802b021a03bc197806e8057004c000811700562bb40d8851f0656054a015c013070e045c0848267000209c4022862f006a147c0154047800e0182021c007024201fa020c11d0027001c0478055019a0574064804109ce03c400988230ff605444034013800e01540478013008603340ae83dd026212bc02084e70f2e011c1648bf3009a16042d388e90396241a02ac00700fe0004003808f0026010c13880f104de099c09a805500ae043c0c380f713a1015e078801304e2023c09a8043021a01ba02ac00701e2004c138808f026a099c044804300aa030c02b806f01f6028a02bc0f1002609c4047813507ba0f8419a832f00be0ea202ac0f10026061c0214047811e03f44ae80510026010c07880fd106a046c0528007002609c404780f10265004e061800701e2004c07e81e102ba00f4047881500fe034c20180851862011c2bc88250baa05ec42d404787020ef2009c047002603f423c4047800e01fc1648bf30b0215d4023815d007a19140614047807e06140614033800e03bc01c86ac8027023c07881350066011c00083dd07c2022419583a9008e023c07880fd09ea004a023c0f100ae011c01980ef011e00045db805518aa2a6c54e8058808f015c01980ef011e03c45db804704b601ba02bc03301de023c02b4047811e011a02cc49b0a49015e078810d026a0156047806f008f011c30d4033800e03bc04780d301e2015c019808900b205740318165027204340378ba70d82209402a80970236265a031c007011e034c02b805f8a3e304a02cc057011e03c407e8013802627ba019c0fd0066057413480668067001c00083e107ba023c06980571826147c1d482fb032a03f407d805904f2216c019884703e90166003808f01e203f403f80c30026028a02bc08f01e204d202ac00703260ac4041807e80a7001c05f4051800e01fa027c0f5033500fe14b803e808f0cbc044404384e203ba020c0d3028a033201fc2a5126100ee0a680d8806f09c40ac4033897609e425f402180fe09c4135885d007a213c1498c38803f001c138807f0186008400f885c804300740198021027a00ec504403380aa12440764021829a25ea00ec14d092a036400e826b163d0076501814d092a0254003813d12f628f4010803f00be158c2c683a50392025c00e89a6805f1f7c3f080870b8615d461887e4805b03c464f402b86560242013c21f12ad008e4d789991355007e1fc808501aa30c200ec1ef0eed006607b80ee802f061c48781191055004e0098070802b05a40b582d111b5004e077811b03c10006044800106f5004608486aa800f0224000c011000e03cc000802f0e560c1409b8a8a800300540038013002e03cc04580790002039c0088ab503c603740f68b3703710056008800701e6005419b846104e600aa008c01f004600640798007002a127c23f8171002e004403c8001003a036c01381a902b6010c0f180af008d008e00380c1003e006401180f3000e007c00c802502ee11fc00b8079000200740ad84c28047001c0798015002e01e400081af03c5007e0098006802f001c079800101c62bcc55582d302de005c57f84c1173a05e408982870032185c63e401781e6001c0718af315560b4c000806d03f22c3423380191546018a008c02d0186001c0798017125205cc009801100f2006423f801f155607a200fc015093e11fc0b9817115e607a200bc02d0022001c009802301e6005c00c806900a607e45258930802701e407980ce802303cc008801300462aea009c0f3000e0044009801f156a00b403c8001015a039c0cc81a30372217200fc33708c200aa009c07901e6000401b80e70c2e02ec13980148023))) (q (ReplayFast.packedGroup 4 0x54035401d829a0142009c9ef003a004c077401d800205f401d800102fa008c0448273066a00c400a801b803a28fa00ac023000200140b8846b04e600c40be826b08ce059417d8475027a058c030801b010201540174013830e0042002c041000205f400980d9002a026c16a85a106120014031401b9392272c4e083a712d5004e0098014802f00441d980171365005602980471375004e0a6807a802300cc0118077004a004400a80450186004c01a803f00ba0fe4034808500be15e4018856d00b22cec02d84a100da104c4b2852904d2006c01e4035813a01540f0861f1676045402e83f900d215e42bb85750baa15c42e1807d00ea0bcc02b814101ea03e401a8026802700440118077004a010c06180690aea170c03a8b3a8023008c03b8025126224cc20980c3002222d405580790026176a008c045004601dc00a81eb0021004e2ba80648023008c49880c307ee0d14012893308261c54041803f006e012c02f85730af212c425985290c6217642dd85d506fe01f417988ff0586006c009803d0992004401383830c1e10d42d18039043201ca01bc023088e2f44608803d009e087a00ac0ef004601dc012801503c2030c01f8037048601ba00ac02300ee04a400a4075852e2ef2021c0430a9a01d202fc05f168a01fa028c0250269) (q (ReplayFast.packedGroup 3 0x14077827300cd00160bc80010046042465280268007000c061805d021201c44d140038186008c1398031000d000600280110766003454e80490006003c005800104e60022006c0050016000400883b305ca09cc0b7805301de011c00b400b80220ecc0af831702d90006011803100220ecc00282e5000205f4005817100a606ec51f89f71386007c01580ee8017001400883b3086e186454d8049001a00844ba40098082042c0cc400580020014009800900220ecc0aa802d03fe02d426a800b002a09a400c89da802b008c0188a10801305f400481ff04e6006a009c013003a00441d9801300520144000817d01b2) (ReplayFast.packedGroup 0 0x9a008c00081790006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20441 : (runProg 6 (evenMask 217) (s20441,get4 s20441 0) p20441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h44 h56 h80 h91 h92 h102 h103 h108 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u64 := (R (R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108) u128 128)
  have good : Claims4 f s20441 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5246,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1190,Z7388,Z1190,Z1190⟩,(R u109 Z2361 109),Z3741⟩,⟨⟨Z260,Z5441,Z260,Z260⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u113 Z2603 113),(R (R Z4107 u56 56) u120 120)⟩,⟨⟨Z489,(R Z5662 u91 91),Z489,Z489⟩,(R Z1759 u102 102),Z2991,Z4466⟩,⟨⟨(R Z906 u20 20),(R (R Z6863 u44 44) u108 108),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u45 Z2084 45),Z3462,(R (R Z4822 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1230,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z1230,Z1230⟩,(R u109 Z2421 109),Z3861⟩,⟨⟨(R u39 Z307 39),(R (R Z5499 u56 56) u120 120),(R u39 Z307 39),(R u39 Z307 39)⟩,(R u29 (R u14 Z1508 14) 29),(R u124 Z2674 124),Z4232⟩,⟨⟨Z531,(R (R (R Z5721 u56 56) u102 102) u120 120),Z531,Z531⟩,Z1825,(R u124 (R u92 Z3087 92) 124),(R Z4594 u102 102)⟩,⟨⟨(R Z986 u91 91),(R (R Z6938 u16 16) u80 80),(R Z986 u91 91),(R Z986 u91 91)⟩,Z2161,Z3545,Z4926⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5329 u20 20),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),(R (R Z7668 u44 44) u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2511 113),Z3974⟩,⟨⟨(R Z351 u103 103),(R (R (R Z5555 u56 56) u102 102) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,(R u29 Z1565 29),(R (R Z2784 u102 102) u120 120),(R (R (R Z4298 u20 20) u56 56) u120 120)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5785 u56 56) u120 120),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R Z1869 u108 108),(R (R Z3258 u125 125) u128 128),Z4670⟩,⟨⟨(R u93 Z1070 93),(R (R Z7088 u44 44) u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2215,Z3614,(R (R Z5008 u56 56) u120 120)⟩⟩,⟨⟨⟨Z172,(R Z5372 u20 20),Z172,Z172⟩,⟨(R Z1382 u28 28),(R (R Z7823 u44 44) u108 108),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2551 113),Z4042⟩,⟨⟨Z392,Z5610,Z392,Z392⟩,(R (R Z1656 u80 80) u128 128),(R u113 Z2928 113),Z4366⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5864 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R u39 Z2000 39),Z3339,(R (R Z4720 u56 56) u120 120)⟩,⟨⟨Z1143,(R (R Z7198 u16 16) u80 80),Z1143,Z1143⟩,(R u109 Z2318 109),Z3707,(R (R Z5196 u20 20) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5253 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1197,(R (R Z7411 u16 16) u80 80),Z1197,Z1197⟩,(R u45 Z2385 45),Z3762⟩,⟨⟨(R u14 Z265 14),Z5459,(R u14 Z265 14),(R u14 Z265 14)⟩,(R u93 Z1489 93),(R u113 Z2613 113),Z4118⟩,⟨⟨(R Z506 u78 78),(R (R (R (R Z5676 u56 56) u91 91) u102 102) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,(R Z1763 u102 102),Z3018,(R (R (R Z4499 u56 56) u91 91) u120 120)⟩,⟨⟨Z927,Z6889,Z927,Z927⟩,(R u109 Z2116 109),Z3467,(R (R (R Z4845 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5298,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1238,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z1238,Z1238⟩,(R (R Z2482 u108 108) u128 128),Z3876⟩,⟨⟨(R u39 Z320 39),(R Z5521 u91 91),(R u39 Z320 39),(R u39 Z320 39)⟩,(R u93 Z1528 93),(R u113 Z2714 113),Z4247⟩,⟨⟨Z545,(R (R Z5739 u56 56) u120 120),Z545,Z545⟩,(R Z1840 u44 44),(R u64 Z3169 64),(R (R (R Z4607 u56 56) u102 102) u120 120)⟩,⟨⟨Z1025,(R (R Z6994 u44 44) u108 108),Z1025,Z1025⟩,(R Z2183 u108 108),Z3566,(R Z4939 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,(R (R Z7750 u44 44) u108 108),Z1316,Z1316⟩,(R u113 Z2515 113),(R Z3986 u20 20)⟩,⟨⟨Z356,(R (R Z5577 u56 56) u120 120),Z356,Z356⟩,(R u29 Z1569 29),(R u39 Z2804 39),(R Z4310 u20 20)⟩,⟨⟨(R u92 Z594 92),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u92 Z594 92),(R u92 Z594 92)⟩,Z1925,(R Z3263 u125 125),Z4687⟩,⟨⟨Z1095,(R (R Z7138 u44 44) u108 108),Z1095,Z1095⟩,(R Z2238 u108 108),Z3619,Z5020⟩⟩,⟨⟨⟨Z184,(R Z5381 u20 20),Z184,Z184⟩,(R u124 (R u92 Z1454 92) 124),(R u113 Z2555 113),(R Z4058 u20 20)⟩,⟨⟨(R Z401 u80 80),(R Z5619 u102 102),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u49 (R u1 Z1679 1) 49),Z2965,Z4394⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z6733 u16 16) u80 80),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u39 Z2031 39),Z3392,Z4741⟩,⟨⟨Z1147,(R (R Z7265 u44 44) u108 108),Z1147,Z1147⟩,(R u45 Z2330 45),Z3715,(R Z5206 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5262,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1203,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z1203,Z1203⟩,(R u45 Z2395 45),Z3773⟩,⟨⟨(R Z294 u78 78),(R Z5474 u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1500,(R u113 Z2617 113),Z4202⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5698 u56 56) u91 91) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,(R Z1813 u103 103),(R u124 Z3030 124),(R Z4511 u91 91)⟩,⟨⟨Z936,Z6903,Z936,Z936⟩,Z2136,Z3525,(R (R (R Z4872 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5306,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1249 u120 120),(R (R Z7532 u44 44) u108 108),(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3880⟩,⟨⟨Z332,(R Z5531 u91 91),Z332,Z332⟩,(R u93 Z1535 93),Z2742,(R Z4264 u20 20)⟩,⟨⟨(R Z559 u91 91),(R (R Z5748 u56 56) u120 120),(R Z559 u91 91),(R Z559 u91 91)⟩,Z1854,(R (R Z3206 u125 125) u128 128),(R Z4619 u102 102)⟩,⟨⟨Z1031,Z7027,Z1031,Z1031⟩,(R Z2188 u108 108),Z3574,Z4972⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5361 u20 20) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1331 u28 28),(R (R Z7777 u44 44) u108 108),(R Z1331 u28 28),(R Z1331 u28 28)⟩,(R u113 Z2519 113),(R Z4002 u91 91)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z5594 u56 56) u91 91) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u93 Z1593 93),(R (R Z2834 u103 103) u120 120),Z4326⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5843 u56 56) u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,Z1943,(R u64 Z3280 64),(R (R Z4696 u56 56) u120 120)⟩,⟨⟨Z1107,(R (R Z7173 u16 16) u80 80),Z1107,Z1107⟩,(R u45 Z2297 45),Z3672,(R (R Z5038 u56 56) u120 120)⟩⟩,⟨⟨⟨Z190,(R (R (R Z5408 u20 20) u56 56) u120 120),Z190,Z190⟩,(R u124 (R u92 Z1458 92) 124),Z2574,Z4070⟩,⟨⟨(R u65 Z447 65),(R (R Z5643 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u113 (R u65 Z1705 65) 113),Z2978,(R Z4422 u91 91)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6783 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u39 Z2037 39),Z3434,(R Z4784 u20 20)⟩,⟨⟨Z1154,(R (R Z7302 u16 16) u80 80),Z1154,Z1154⟩,(R u45 Z2334 45),Z3721,Z5224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5271,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,(R u109 Z2409 109),Z3800⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z5480 u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,(R u29 Z1504 29),(R (R Z2652 u20 20) u60 60),(R Z4219 u102 102)⟩,⟨⟨Z518,(R Z5708 u102 102),Z518,Z518⟩,Z1818,Z3042,(R (R Z4539 u56 56) u120 120)⟩,⟨⟨Z968,(R (R Z6925 u44 44) u108 108),Z968,Z968⟩,Z2156,Z3536,(R (R Z4894 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5316 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1253 u120 120),(R (R Z7613 u44 44) u108 108),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u113 Z2507 113),Z3884⟩,⟨⟨Z347,(R (R Z5547 u56 56) u120 120),Z347,Z347⟩,(R u29 Z1555 29),Z2778,(R Z4286 u20 20)⟩,⟨⟨(R Z563 u91 91),Z5772,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1863,Z3211,(R (R Z4659 u56 56) u120 120)⟩,⟨⟨Z1038,(R (R Z7074 u16 16) u80 80),Z1038,Z1038⟩,(R Z2210 u44 44),Z3591,(R Z4997 u91 91)⟩⟩,⟨⟨⟨Z141,(R Z5367 u20 20),Z141,Z141⟩,⟨(R u92 Z1348 92),(R (R Z7798 u44 44) u108 108),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u49 Z2526 49),Z4027⟩,⟨⟨Z385,Z5602,Z385,Z385⟩,(R u64 Z1621 64),(R Z2839 u103 103),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5853 u56 56) u120 120),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,Z1948,Z3327,(R (R Z4715 u56 56) u120 120)⟩,⟨⟨Z1116,(R (R Z7194 u16 16) u80 80),Z1116,Z1116⟩,(R u45 Z2306 45),Z3680,Z5050⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5426,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u29 Z1469 29),(R u49 Z2579 49),Z4094⟩,⟨⟨(R u14 Z472 14),(R (R Z5654 u91 91) u102 102),(R u14 Z472 14),(R u14 Z472 14)⟩,Z1730,(R u124 Z2986 124),(R (R Z4454 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6788 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R (R Z2077 u102 102) u103 103) u120 120),Z3455,(R (R (R Z4795 u20 20) u56 56) u120 120)⟩,⟨⟨Z1167,(R (R Z7370 u44 44) u108 108),Z1167,Z1167⟩,(R u45 (R u14 Z2338 14) 45),Z3735,Z5233⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5248 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1193,(R (R Z7399 u16 16) u80 80),Z1193,Z1193⟩,Z2382,Z3756⟩,⟨⟨(R u14 Z261 14),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,(R u93 Z1484 93),(R u113 Z2604 113),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨Z499,(R Z5666 u91 91),Z499,Z499⟩,(R Z1760 u102 102),Z2997,(R (R Z4478 u91 91) u102 102)⟩,⟨⟨Z920,(R (R Z6864 u44 44) u108 108),Z920,Z920⟩,(R u45 Z2089 45),Z3463,Z4824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5292,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1232,(R (R Z7463 u16 16) u80 80),Z1232,Z1232⟩,(R u109 Z2424 109),Z3866⟩,⟨⟨Z308,(R (R Z5504 u56 56) u120 120),Z308,Z308⟩,(R u29 Z1509 29),(R Z2677 u120 120),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z539,(R Z5723 u102 102),Z539,Z539⟩,Z1828,(R u124 (R u92 Z3093 92) 124),(R Z4595 u102 102)⟩,⟨⟨(R Z988 u91 91),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R Z988 u91 91),(R Z988 u91 91)⟩,Z2170,Z3546,Z4927⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1304 u91 91),(R (R Z7734 u44 44) u108 108),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u113 Z2512 113),Z3975⟩,⟨⟨(R Z352 u103 103),Z5567,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u29 Z1566 29),(R Z2785 u102 102),(R (R (R Z4299 u20 20) u56 56) u120 120)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z5798 u56 56) u102 102) u120 120),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R Z1870 u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z4678 u56 56) u120 120)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7111 u44 44) u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2235,Z3615,Z5011⟩⟩,⟨⟨⟨Z176,(R Z5375 u20 20),Z176,Z176⟩,(R Z1383 u28 28),(R u113 Z2552 113),Z4043⟩,⟨⟨Z395,(R (R Z5613 u56 56) u120 120),Z395,Z395⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2934 113),Z4370⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5865 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u39 Z2001 39),Z3352,Z4731⟩,⟨⟨Z1144,(R (R Z7199 u16 16) u80 80),Z1144,Z1144⟩,(R u109 Z2322 109),Z3708,(R Z5197 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5254 u56 56) u91 91) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1198,(R (R Z7418 u16 16) u80 80),Z1198,Z1198⟩,(R u45 Z2386 45),Z3763⟩,⟨⟨(R u14 Z267 14),(R (R Z5460 u56 56) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,(R u93 Z1490 93),(R u113 Z2614 113),Z4119⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5689 u56 56) u91 91) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1765,(R Z3020 u60 60),(R (R (R Z4500 u56 56) u91 91) u120 120)⟩,⟨⟨Z928,(R (R Z6894 u44 44) u108 108),Z928,Z928⟩,(R u109 Z2121 109),Z3488,(R Z4850 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5299 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1239,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z1239,Z1239⟩,(R (R Z2483 u80 80) u108 108),Z3877⟩,⟨⟨Z328,(R Z5526 u91 91),Z328,Z328⟩,(R u93 Z1530 93),(R u113 Z2719 113),Z4250⟩,⟨⟨Z547,Z5741,Z547,Z547⟩,Z1845,(R Z3183 u61 61),(R (R (R Z4608 u56 56) u102 102) u120 120)⟩,⟨⟨(R u92 Z1026 92),(R (R Z7002 u44 44) u108 108),(R u92 Z1026 92),(R u92 Z1026 92)⟩,(R Z2184 u108 108),Z3568,(R (R (R Z4948 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5351 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1327,(R (R Z7751 u44 44) u108 108),Z1327,Z1327⟩,(R u113 Z2516 113),Z3991⟩,⟨⟨Z359,(R (R Z5582 u56 56) u120 120),Z359,Z359⟩,(R u93 Z1581 93),(R u39 Z2807 39),Z4314⟩,⟨⟨(R u92 Z599 92),(R (R (R Z5812 u56 56) u102 102) u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,Z1928,(R u64 Z3267 64),Z4691⟩,⟨⟨Z1096,(R (R Z7152 u44 44) u108 108),Z1096,Z1096⟩,(R Z2239 u108 108),Z3620,(R (R (R Z5025 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨Z185,(R (R (R (R Z5386 u20 20) u56 56) u102 102) u120 120),Z185,Z185⟩,(R u124 (R u92 Z1455 92) 124),(R u113 Z2556 113),(R Z4060 u20 20)⟩,⟨⟨(R Z404 u80 80),(R (R (R Z5621 u56 56) u102 102) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u113 (R u65 Z1695 65) 113),(R u124 Z2973 124),(R (R Z4406 u56 56) u120 120)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z6741 u44 44) u108 108),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u39 Z2032 39),Z3393,Z4744⟩,⟨⟨Z1148,(R (R Z7274 u44 44) u108 108),Z1148,Z1148⟩,(R u45 Z2331 45),Z3716,(R Z5210 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5263,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1204,(R (R Z7429 u16 16) u80 80),Z1204,Z1204⟩,(R u45 (R u39 Z2396 39) 45),Z3774⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z5475 u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,(R u29 Z1501 29),Z2626,(R Z4206 u91 91)⟩,⟨⟨(R Z511 u78 78),(R Z5701 u91 91),(R Z511 u78 78),(R Z511 u78 78)⟩,(R Z1814 u103 103),(R u124 Z3031 124),Z4527⟩,⟨⟨Z953,Z6905,Z953,Z953⟩,Z2144,Z3528,(R Z4875 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5308 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1250 u120 120),(R (R Z7547 u44 44) u108 108),(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3881⟩,⟨⟨Z334,Z5537,Z334,Z334⟩,(R Z1552 u78 78),Z2751,(R (R Z4266 u20 20) u91 91)⟩,⟨⟨Z560,(R (R Z5749 u56 56) u120 120),Z560,Z560⟩,Z1856,(R (R Z3207 u125 125) u128 128),Z4651⟩,⟨⟨(R u92 Z1032 92),(R (R Z7061 u44 44) u108 108),(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z2189,Z3575,(R (R Z4975 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5362 u20 20) u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1332,(R (R Z7778 u44 44) u108 108),Z1332,Z1332⟩,(R u113 Z2520 113),(R Z4015 u102 102)⟩,⟨⟨(R Z377 u16 16),(R Z5597 u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u93 Z1594 93),(R (R Z2836 u103 103) u120 120),(R Z4334 u102 102)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5846,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,Z1945,(R u64 (R (R Z3285 u56 56) u60 60) 64),Z4702⟩,⟨⟨Z1108,(R (R Z7190 u16 16) u80 80),Z1108,Z1108⟩,(R u45 Z2299 45),Z3674,Z5042⟩⟩,⟨⟨⟨Z191,(R (R (R Z5413 u20 20) u56 56) u120 120),Z191,Z191⟩,(R u124 (R u92 Z1459 92) 124),Z2575,(R Z4074 u91 91)⟩,⟨⟨(R Z455 u77 77),Z5646,(R Z455 u77 77),(R Z455 u77 77)⟩,Z1712,(R u124 Z2983 124),(R Z4434 u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6784 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u39 Z2039 39),Z3451,(R Z4785 u20 20)⟩,⟨⟨Z1155,Z7315,Z1155,Z1155⟩,(R u45 Z2335 45),Z3722,Z5229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5273 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z7447 u16 16) u80 80),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R u109 Z2411 109),Z3823⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z5490 u56 56) u120 120),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,(R u29 Z1505 29),(R u124 Z2662 124),Z4226⟩,⟨⟨Z519,Z5711,Z519,Z519⟩,Z1821,(R Z3051 u91 91),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨Z969,Z6927,Z969,Z969⟩,(R Z2157 u44 44),Z3538,(R (R Z4899 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5318 u20 20) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),(R (R Z7645 u44 44) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2508 113),Z3885⟩,⟨⟨(R Z348 u103 103),Z5550,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u29 Z1556 29),(R (R Z2781 u102 102) u120 120),(R Z4290 u20 20)⟩,⟨⟨(R Z564 u91 91),(R (R Z5775 u56 56) u120 120),(R Z564 u91 91),(R Z564 u91 91)⟩,(R Z1865 u108 108),(R u64 Z3216 64),(R (R Z4660 u56 56) u120 120)⟩,⟨⟨Z1042,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1042,Z1042⟩,(R Z2211 u44 44),Z3595,(R (R (R Z4998 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨Z159,(R Z5368 u20 20),Z159,Z159⟩,⟨(R u92 Z1349 92),(R (R Z7799 u44 44) u108 108),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u49 Z2532 49),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨Z386,Z5603,Z386,Z386⟩,(R (R Z1627 u16 16) u28 28),(R u49 Z2895 49),(R (R Z4355 u56 56) u120 120)⟩,⟨⟨Z724,(R (R Z5858 u56 56) u120 120),Z724,Z724⟩,Z1950,Z3333,(R (R Z4716 u56 56) u120 120)⟩,⟨⟨Z1119,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z1119,Z1119⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3682,(R (R Z5052 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z5427 u56 56) u120 120),Z247,Z247⟩,(R u29 Z1470 29),(R u49 Z2588 49),Z4095⟩,⟨⟨Z475,(R Z5656 u91 91),Z475,Z475⟩,Z1752,(R u124 Z2987 124),(R (R Z4455 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6822 u44 44) u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R (R Z2079 u102 102) u103 103) u120 120),Z3456,Z4802⟩,⟨⟨Z1172,Z7372,Z1172,Z1172⟩,(R u45 (R u14 Z2339 14) 45),Z3737,Z5241⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5249 u91 91) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1195,(R (R Z7403 u16 16) u80 80),Z1195,Z1195⟩,(R u45 Z2383 45),Z3758⟩,⟨⟨(R u14 Z262 14),(R Z5455 u102 102),(R u14 Z262 14),(R u14 Z262 14)⟩,(R u93 Z1485 93),(R u113 Z2605 113),Z4114⟩,⟨⟨Z500,(R (R (R Z5668 u56 56) u91 91) u120 120),Z500,Z500⟩,(R Z1761 u102 102),Z2999,(R Z4486 u91 91)⟩,⟨⟨Z922,Z6885,Z922,Z922⟩,(R u45 Z2090 45),Z3464,Z4831⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5294 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1233,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z1233,Z1233⟩,Z2435,Z3868⟩,⟨⟨(R u39 Z309 39),(R (R Z5505 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u29 (R u14 Z1510 14) 29),(R u113 Z2708 113),(R (R Z4239 u56 56) u120 120)⟩,⟨⟨Z542,Z5732,Z542,Z542⟩,Z1834,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z4599 u102 102)⟩,⟨⟨(R u92 Z1020 92),(R (R Z6941 u16 16) u80 80),(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z2179,Z3563,Z4932⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5342 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,Z7737,Z1307,Z1307⟩,(R u113 Z2513 113),Z3982⟩,⟨⟨Z353,(R (R Z5568 u56 56) u120 120),Z353,Z353⟩,(R u29 Z1567 29),(R (R Z2786 u102 102) u120 120),(R (R (R Z4300 u20 20) u56 56) u120 120)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z5801 u102 102),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u45 (R u39 Z1873 39) 45),(R (R Z3260 u125 125) u128 128),(R (R Z4679 u56 56) u120 120)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7130 u44 44) u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z2236 u108 108),Z3616,Z5014⟩⟩,⟨⟨⟨Z178,(R (R (R Z5378 u20 20) u56 56) u120 120),Z178,Z178⟩,(R u92 Z1450 92),(R u113 Z2553 113),Z4047⟩,⟨⟨Z398,Z5615,Z398,Z398⟩,(R u49 (R u1 Z1675 1) 49),(R Z2942 u125 125),(R Z4374 u91 91)⟩,⟨⟨(R Z750 u13 13),(R (R Z5871 u56 56) u120 120),(R Z750 u13 13),(R Z750 u13 13)⟩,(R u39 Z2002 39),Z3357,Z4736⟩,⟨⟨Z1145,Z7234,Z1145,Z1145⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3710,(R (R Z5199 u20 20) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5257 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1199,(R (R Z7419 u16 16) u80 80),Z1199,Z1199⟩,(R u45 (R u39 Z2393 39) 45),Z3764⟩,⟨⟨Z276,Z5462,Z276,Z276⟩,(R u93 Z1493 93),(R u113 Z2615 113),(R Z4192 u20 20)⟩,⟨⟨(R Z508 u78 78),(R Z5693 u91 91),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u39 Z1770 39),(R u124 Z3026 124),(R Z4506 u91 91)⟩,⟨⟨Z931,Z6901,Z931,Z931⟩,(R u109 Z2122 109),Z3489,(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5302,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1241,(R (R Z7474 u16 16) u80 80),Z1241,Z1241⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3878⟩,⟨⟨Z329,(R Z5527 u91 91),Z329,Z329⟩,(R u93 Z1531 93),(R u113 Z2720 113),Z4251⟩,⟨⟨Z551,(R (R Z5743 u56 56) u120 120),Z551,Z551⟩,Z1850,Z3201,(R Z4615 u102 102)⟩,⟨⟨(R u92 Z1029 92),Z7013,(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R Z2185 u108 108),Z3569,(R (R Z4962 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5352 u20 20) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1328 u28 28),(R (R Z7769 u44 44) u108 108),(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u113 Z2517 113),Z3995⟩,⟨⟨Z365,(R (R Z5583 u56 56) u120 120),Z365,Z365⟩,(R u93 Z1582 93),Z2828,Z4318⟩,⟨⟨(R u92 Z605 92),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,Z1931,(R u64 Z3268 64),(R (R Z4694 u56 56) u120 120)⟩,⟨⟨Z1102,(R (R Z7153 u44 44) u108 108),Z1102,Z1102⟩,(R Z2240 u108 108),Z3653,(R Z5028 u102 102)⟩⟩,⟨⟨⟨Z188,(R (R (R Z5399 u20 20) u56 56) u120 120),Z188,Z188⟩,(R u92 Z1456 92),(R u113 Z2557 113),Z4062⟩,⟨⟨(R u65 Z434 65),(R (R Z5634 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u113 (R u65 Z1701 65) 113),(R u124 Z2975 124),(R (R Z4407 u56 56) u120 120)⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z6774,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u39 Z2034 39),Z3395,(R (R Z4747 u56 56) u120 120)⟩,⟨⟨Z1149,(R (R Z7293 u16 16) u80 80),Z1149,Z1149⟩,(R u45 Z2332 45),Z3718,(R (R Z5218 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5264 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1209,(R (R Z7430 u16 16) u80 80),Z1209,Z1209⟩,(R u45 (R u39 Z2397 39) 45),Z3797⟩,⟨⟨(R Z296 u102 102),(R Z5476 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,(R u29 Z1502 29),Z2628,(R Z4207 u91 91)⟩,⟨⟨Z512,(R (R (R Z5703 u56 56) u91 91) u120 120),Z512,Z512⟩,Z1815,(R u124 Z3033 124),(R (R Z4537 u56 56) u120 120)⟩,⟨⟨Z954,Z6909,Z954,Z954⟩,Z2145,Z3531,(R (R Z4885 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5309 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1251 u120 120),(R (R Z7590 u44 44) u108 108),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u49 Z2505 49),Z3882⟩,⟨⟨Z340,(R (R Z5538 u56 56) u120 120),Z340,Z340⟩,Z1553,Z2754,(R (R Z4268 u20 20) u91 91)⟩,⟨⟨(R Z561 u91 91),(R (R (R Z5757 u56 56) u102 102) u120 120),(R Z561 u91 91),(R Z561 u91 91)⟩,Z1857,(R (R Z3208 u125 125) u128 128),Z4654⟩,⟨⟨(R u92 Z1033 92),(R (R Z7069 u16 16) u80 80),(R u92 Z1033 92),(R u92 Z1033 92)⟩,Z2205,Z3578,Z4981⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5364 u20 20) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1333 u28 28),Z7792,(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u113 Z2521 113),Z4023⟩,⟨⟨Z380,(R Z5599 u102 102),Z380,Z380⟩,(R u93 Z1595 93),(R (R Z2837 u103 103) u120 120),Z4342⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5848 u56 56) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,Z1946,Z3317,Z4704⟩,⟨⟨Z1111,(R (R Z7192 u16 16) u80 80),Z1111,Z1111⟩,(R u45 Z2302 45),Z3675,(R (R Z5043 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u92 (R Z1460 u91 91) 92),(R u49 Z2576 49),(R Z4075 u91 91)⟩,⟨⟨Z459,(R (R Z5648 u56 56) u120 120),Z459,Z459⟩,Z1723,(R u124 Z2984 124),Z4442⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2045,Z3452,(R Z4788 u20 20)⟩,⟨⟨Z1158,Z7327,Z1158,Z1158⟩,(R u45 (R u14 Z2336 14) 45),Z3724,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5278 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1228,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z1228,Z1228⟩,(R u109 Z2412 109),Z3830⟩,⟨⟨Z300,Z5493,Z300,Z300⟩,(R u29 (R u14 Z1506 14) 29),(R u124 Z2668 124),Z4227⟩,⟨⟨Z521,(R (R Z5713 u56 56) u120 120),Z521,Z521⟩,Z1822,(R u124 Z3080 124),Z4551⟩,⟨⟨(R Z984 u91 91),(R (R Z6932 u16 16) u80 80),(R Z984 u91 91),(R Z984 u91 91)⟩,(R Z2158 u44 44),Z3540,(R (R Z4900 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1266 29),(R (R Z7653 u44 44) u108 108),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u113 Z2509 113),Z3886⟩,⟨⟨(R Z349 u103 103),(R Z5552 u102 102),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u29 Z1557 29),(R Z2782 u120 120),(R Z4292 u20 20)⟩,⟨⟨Z565,(R (R Z5779 u56 56) u120 120),Z565,Z565⟩,(R Z1866 u108 108),(R u64 Z3217 64),Z4666⟩,⟨⟨(R u29 Z1044 29),(R (R Z7077 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z2212 u44 44),Z3596,(R Z5003 u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5369 u20 20) u56 56) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1358,(R (R Z7801 u44 44) u108 108),Z1358,Z1358⟩,(R u113 Z2549 113),(R (R Z4035 u56 56) u120 120)⟩,⟨⟨Z389,(R (R Z5604 u56 56) u120 120),Z389,Z389⟩,(R u92 Z1637 92),(R u113 Z2921 113),(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5859 u56 56) u120 120),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,(R u39 Z1998 39),Z3335,(R (R Z4718 u56 56) u120 120)⟩,⟨⟨Z1125,(R (R Z7196 u16 16) u80 80),Z1125,Z1125⟩,(R u109 Z2313 109),Z3684,(R (R Z5053 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u14 Z255 14),Z5432,(R u14 Z255 14),(R u14 Z255 14)⟩,(R u29 Z1473 29),(R u49 Z2591 49),Z4096⟩,⟨⟨(R u14 Z478 14),(R Z5658 u91 91),(R u14 Z478 14),(R u14 Z478 14)⟩,Z1753,(R u124 Z2988 124),(R (R Z4456 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6849 u44 44) u108 108),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R (R Z2080 u102 102) u103 103) u120 120),Z3458,(R (R Z4809 u56 56) u120 120)⟩,⟨⟨Z1177,(R (R Z7379 u44 44) u108 108),Z1177,Z1177⟩,(R u109 Z2356 109),Z3738,Z5242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5252 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1196,(R (R Z7406 u16 16) u80 80),Z1196,Z1196⟩,(R u45 (R u39 Z2384 39) 45),Z3759⟩,⟨⟨Z263,Z5457,Z263,Z263⟩,(R u93 Z1486 93),(R u113 Z2612 113),Z4115⟩,⟨⟨Z501,(R (R Z5674 u91 91) u102 102),Z501,Z501⟩,Z1762,Z3012,(R (R (R Z4498 u56 56) u91 91) u120 120)⟩,⟨⟨Z926,(R (R Z6886 u16 16) u80 80),Z926,Z926⟩,(R u109 Z2110 109),Z3465,(R (R Z4834 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5297,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),Z1235,Z1235⟩,(R (R Z2457 u16 16) u44 44),Z3875⟩,⟨⟨(R u39 Z310 39),(R (R Z5517 u56 56) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,(R u93 Z1527 93),(R u113 Z2713 113),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z543,(R (R Z5734 u56 56) u120 120),Z543,Z543⟩,Z1837,Z3158,(R (R (R Z4606 u56 56) u102 102) u120 120)⟩,⟨⟨(R u92 Z1023 92),(R (R Z6975 u44 44) u108 108),(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z2182,Z3564,(R (R Z4933 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5345 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1315,(R (R Z7749 u44 44) u108 108),Z1315,Z1315⟩,(R u113 Z2514 113),Z3983⟩,⟨⟨Z354,(R (R Z5573 u56 56) u120 120),Z354,Z354⟩,(R u29 Z1568 29),Z2787,(R Z4306 u20 20)⟩,⟨⟨Z593,(R (R (R Z5803 u56 56) u102 102) u120 120),Z593,Z593⟩,(R u109 Z1917 109),(R (R Z3261 u125 125) u128 128),(R (R Z4680 u56 56) u120 120)⟩,⟨⟨Z1091,Z7133,Z1091,Z1091⟩,(R Z2237 u108 108),Z3618,(R (R Z5017 u56 56) u120 120)⟩⟩,⟨⟨⟨Z182,(R Z5380 u20 20),Z182,Z182⟩,(R u124 (R u92 Z1452 92) 124),(R u113 Z2554 113),Z4055⟩,⟨⟨(R Z400 u80 80),(R Z5618 u102 102),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u49 (R u1 Z1678 1) 49),Z2946,(R Z4386 u102 102)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z6716 u16 16) u80 80),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z2030,Z3359,Z4738⟩,⟨⟨Z1146,Z7253,Z1146,Z1146⟩,Z2329,Z3713,(R (R (R Z5204 u20 20) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5258,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1201,(R (R Z7424 u16 16) u80 80),Z1201,Z1201⟩,(R u45 Z2394 45),Z3767⟩,⟨⟨Z285,(R (R Z5469 u56 56) u120 120),Z285,Z285⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2616 113),Z4194⟩,⟨⟨Z509,(R (R (R Z5694 u56 56) u91 91) u120 120),Z509,Z509⟩,(R Z1812 u103 103),(R u124 Z3028 124),(R Z4510 u91 91)⟩,⟨⟨Z933,(R (R Z6902 u16 16) u80 80),Z933,Z933⟩,Z2133,Z3498,(R (R Z4864 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5303 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1244,(R (R Z7479 u16 16) u80 80),Z1244,Z1244⟩,(R (R Z2485 u80 80) u128 128),Z3879⟩,⟨⟨Z331,(R (R (R Z5528 u56 56) u91 91) u120 120),Z331,Z331⟩,(R u93 Z1533 93),Z2734,(R Z4262 u20 20)⟩,⟨⟨Z556,Z5746,Z556,Z556⟩,Z1851,(R (R Z3205 u125 125) u128 128),(R Z4618 u102 102)⟩,⟨⟨(R u92 Z1030 92),(R (R Z7020 u44 44) u108 108),(R u92 Z1030 92),(R u92 Z1030 92)⟩,(R Z2186 u108 108),Z3572,Z4965⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5359 u20 20) u56 56) u91 91) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1330 u28 28),(R (R Z7776 u44 44) u108 108),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u113 Z2518 113),Z3998⟩,⟨⟨Z366,(R Z5587 u91 91),Z366,Z366⟩,(R u93 Z1583 93),Z2831,(R Z4322 u91 91)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5839 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1937,(R u64 Z3274 64),(R (R Z4695 u56 56) u120 120)⟩,⟨⟨Z1105,(R (R Z7156 u44 44) u108 108),Z1105,Z1105⟩,Z2241,Z3671,Z5037⟩⟩,⟨⟨⟨Z189,(R (R (R Z5404 u20 20) u56 56) u120 120),Z189,Z189⟩,(R u124 (R u92 Z1457 92) 124),(R u113 Z2558 113),Z4066⟩,⟨⟨(R u65 Z446 65),(R (R Z5639 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u113 (R u65 Z1704 65) 113),(R u124 Z2976 124),Z4418⟩,⟨⟨(R Z776 u77 77),(R (R Z6781 u16 16) u80 80),(R Z776 u77 77),(R Z776 u77 77)⟩,(R u39 Z2035 39),Z3433,(R (R Z4780 u56 56) u120 120)⟩,⟨⟨Z1151,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z1151,Z1151⟩,(R u45 (R u14 Z2333 14) 45),Z3719,(R Z5223 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5270,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1215,(R (R Z7444 u16 16) u80 80),Z1215,Z1215⟩,(R u45 Z2398 45),Z3799⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R (R Z5477 u56 56) u102 102) u120 120),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,(R u29 (R u14 Z1503 14) 29),(R (R Z2651 u20 20) u56 56),Z4215⟩,⟨⟨Z516,(R (R (R Z5704 u56 56) u91 91) u120 120),Z516,Z516⟩,(R Z1817 u103 103),Z3037,(R (R Z4538 u56 56) u120 120)⟩,⟨⟨(R Z959 u20 20),(R (R Z6917 u16 16) u80 80),(R Z959 u20 20),(R Z959 u20 20)⟩,Z2146,Z3533,(R (R Z4890 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5313 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1252 u120 120),(R (R Z7598 u44 44) u108 108),(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u113 Z2506 113),Z3883⟩,⟨⟨Z343,Z5541,Z343,Z343⟩,(R u29 Z1554 29),Z2769,(R Z4276 u20 20)⟩,⟨⟨(R Z562 u91 91),(R (R Z5770 u56 56) u120 120),(R Z562 u91 91),(R Z562 u91 91)⟩,Z1860,(R Z3209 u125 125),(R (R Z4658 u56 56) u120 120)⟩,⟨⟨(R u92 Z1035 92),(R (R Z7070 u16 16) u80 80),(R u92 Z1035 92),(R u92 Z1035 92)⟩,Z2209,Z3589,(R (R Z4987 u56 56) u120 120)⟩⟩,⟨⟨⟨Z139,(R Z5366 u20 20),Z139,Z139⟩,⟨(R u92 Z1335 92),(R (R Z7797 u44 44) u108 108),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u49 Z2525 49),Z4026⟩,⟨⟨Z383,Z5601,Z383,Z383⟩,Z1606,(R (R Z2838 u103 103) u120 120),Z4350⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5849 u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,Z1947,Z3325,(R (R Z4714 u56 56) u120 120)⟩,⟨⟨Z1114,(R (R Z7193 u16 16) u80 80),Z1114,Z1114⟩,(R u45 Z2303 45),Z3679,(R (R Z5047 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5417 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1468 29),(R u49 Z2578 49),(R Z4087 u102 102)⟩,⟨⟨(R u14 Z471 14),(R (R Z5649 u56 56) u120 120),(R u14 Z471 14),(R u14 Z471 14)⟩,Z1729,(R u124 Z2985 124),Z4450⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6787 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2074,Z3454,(R (R Z4790 u20 20) u102 102)⟩,⟨⟨Z1160,(R (R Z7336 u44 44) u108 108),Z1160,Z1160⟩,(R u45 Z2337 45),Z3733,(R (R Z5231 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5280 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1229,(R (R Z7455 u16 16) u80 80),Z1229,Z1229⟩,(R u109 Z2420 109),Z3855⟩,⟨⟨(R u39 Z304 39),(R (R Z5495 u56 56) u120 120),(R u39 Z304 39),(R u39 Z304 39)⟩,(R u29 Z1507 29),(R u124 Z2669 124),Z4231⟩,⟨⟨Z522,(R Z5718 u102 102),Z522,Z522⟩,Z1824,(R u124 (R u92 Z3082 92) 124),(R (R Z4576 u56 56) u120 120)⟩,⟨⟨Z985,(R (R Z6934 u16 16) u80 80),Z985,Z985⟩,(R Z2159 u44 44),Z3542,Z4923⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5325 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),(R (R Z7667 u44 44) u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2510 113),Z3887⟩,⟨⟨(R Z350 u103 103),(R Z5554 u102 102),(R Z350 u103 103),(R Z350 u103 103)⟩,(R u29 Z1564 29),(R (R Z2783 u102 102) u120 120),(R Z4294 u20 20)⟩,⟨⟨Z567,(R (R Z5784 u56 56) u120 120),Z567,Z567⟩,(R Z1868 u108 108),(R Z3237 u61 61),Z4667⟩,⟨⟨Z1065,(R (R Z7078 u16 16) u80 80),Z1065,Z1065⟩,(R Z2214 u44 44),Z3613,Z5007⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5371 u20 20),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1381 u28 28),(R (R Z7818 u44 44) u108 108),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2550 113),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨Z391,Z5607,Z391,Z391⟩,(R u92 Z1643 92),(R u113 Z2927 113),Z4362⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5862,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,(R u39 Z1999 39),Z3337,(R (R Z4719 u56 56) u120 120)⟩,⟨⟨Z1142,(R (R Z7197 u16 16) u80 80),Z1142,Z1142⟩,(R u109 Z2314 109),Z3688,(R Z5195 u20 20)⟩⟩,⟨⟨⟨(R u14 Z256 14),(R (R Z5439 u56 56) u120 120),(R u14 Z256 14),(R u14 Z256 14)⟩,(R u29 Z1474 29),(R u113 Z2602 113),(R (R Z4106 u56 56) u120 120)⟩,⟨⟨Z488,(R (R (R Z5659 u56 56) u91 91) u120 120),Z488,Z488⟩,Z1754,Z2989,Z4462⟩,⟨⟨Z883,(R (R Z6856 u44 44) u108 108),Z883,Z883⟩,Z2083,Z3460,Z4812⟩,⟨⟨Z1184,Z7383,Z1184,Z1184⟩,(R u109 Z2358 109),Z3739,(R (R Z5243 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20441 ok20441)
