import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s35536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 9002983966861419020308) (lf 57349)) (node (lf 10847144912193109418018) (lf 954857688666898476) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1468229558850879494) (lf 963864884029276204) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 7986798631) (lf 14496784472) (lf 7986798631) (lf 7986798631))) (node (node (lf 1188989885655097350) (lf 1597584) (lf 127555697705016) (lf 1188989885655097350)) (node (lf 26941189316623) (lf 864785690750451736) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309199059) (lf 9298023804341949300790) (lf 16309199059) (lf 16309199059)) (node (lf 17248886993) (lf 1130522266074546232) (lf 17248886993) (lf 17248886993))) (node (node (lf 114358941221000) (lf 954857689941966892) (lf 1071975465952673840) (lf 114358941221000)) (node (lf 65424767508519) (lf 86871887822876) (lf 65424767508519) (lf 65424767508519)) (node (lf 12691792317210438565960) (lf 138005084799003) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1720445433782452286) (lf 107761266884616) (lf 1720445433782452286) (lf 1720445433782452286))) (node (node (lf 10330428896601853558792) (lf 1335368) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389107741) (lf 7084360459103108497438) (lf 8389107741) (lf 8389107741)) (node (lf 12987084341976450695248) (lf 16845488142) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3506479) (lf 8707691942095406694412) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335443) (lf 3228009) (lf 9076626829067826954262) (lf 1335443)) (node (lf 15637733541) (lf 100065222393910) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745221) (lf 100067235512366) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908965) (lf 137999715532836) (lf 1908965) (lf 1908965))) (node (node (lf 24740957888523) (lf 117660831105048) (lf 135253889826896) (lf 24740957888523)) (node (lf 35737416622125) (lf 819754091852234776) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530437) (lf 105558351347776) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 972891879123910736) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 95668451000366) (lf 9445831945212029468728) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 8264925057125391384604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 882790748243132424) (lf 1810587) (lf 1810587)) (node (lf 3227907) (lf 9445561702846107680776) (lf 3227907) (lf 3227907))) (node (node (lf 10478164980977407000588) (lf 138551552344142) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309039) (lf 9298023791147809767454) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1130534357884059662) (lf 843877) (lf 843877)) (node (lf 3473723) (lf 101164599672846) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3211639) (lf 101166076067876) (lf 11074084997)) (node (lf 11611234443) (lf 1179724) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 9298122879135705120814) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 137999849750566) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 774704907479523466) (lf 107212853313564) (lf 140753863966836) (lf 774704907479523466)) (node (lf 8929043885775664726162) (lf 1008911876090232856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 639048) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1130537661385048152) (lf 2023543) (lf 2023543))) (node (node (lf 17044108140563) (lf 954862087988478004) (lf 8707836094666878156880) (lf 17044108140563)) (node (lf 516157) (lf 954848888547246108) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 1130484879725854732) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 9445777875628221857800) (lf 3195149) (lf 3195149))) (node (node (lf 105014031999119) (lf 98965710602264) (lf 105014031999119) (lf 105014031999119)) (node (lf 96718788228421268288241712) (lf 6641611587432091074604) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990819) (lf 1130533258775068692) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 972855590743572494) (lf 3211591) (lf 3211591)))) (node (node (node (lf 122887) (lf 3383707) (lf 130853024677926) (lf 122887)) (node (lf 90671650296583557193433100) (lf 963856087935844376) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523156041) (lf 1008905279020564532) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449927759) (lf 114359611818032) (lf 7449927759) (lf 7449927759))) (node (node (lf 96217938911371) (lf 1134996726899245086) (lf 7969876236634862157862) (lf 96217938911371)) (node (lf 103916265447573) (lf 14227767320) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568621101266) (lf 16912449612) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056427) (lf 7969624018563054534664) (lf 2056427) (lf 2056427))) (node (node (lf 819742003734659206) (lf 105564055633984) (lf 9445840970003470270552) (lf 819742003734659206)) (node (lf 1466523) (lf 6420241643651337650206) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 972862741059141644) (lf 6510338079) (lf 6510338079)) (node (lf 3440927) (lf 101164465455116) (lf 3440927) (lf 3440927))) (node (node (lf 29140078338053) (lf 954848892573876252) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412161093) (lf 819749695013699628) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1071941933532561430) (lf 16443613413) (lf 16443613413)) (node (lf 3162451) (lf 114359142055956) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 107762206408726) (lf 1106053)) (node (lf 11745419399) (lf 864786795630952494) (lf 11745419399) (lf 11745419399)) (node (lf 5973286981) (lf 116559775957036) (lf 5973286981) (lf 5973286981)) (node (lf 15638257831) (lf 15838961772) (lf 15638257831) (lf 15638257831))) (node (node (lf 79174032212100) (lf 107213926793240) (lf 114362363281476) (lf 79174032212100)) (node (lf 61026049777679) (lf 1008900880973791256) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 954863182198439990) (lf 16309182611) (lf 16309182611)) (node (lf 140753462165712) (lf 1130538758749208632) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 82814444134824463330082835) (lf 13087637548) (lf 1108016358136594480) (lf 82814444134824463330082835)) (node (lf 34638307581975) (lf 774704902646890524) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564376788) (lf 1130481580922486792) (lf 14564376788) (lf 14564376788)) (node (lf 8658067521) (lf 129751499767816) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330573028832560988168) (lf 13086867532) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16980123837) (lf 7822230222052832739358) (lf 16980123837) (lf 16980123837)) (node (lf 141302345490649) (lf 1130494775464869902) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309873) (lf 9445615748240659480588) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3195245) (lf 8560172038198548529174) (lf 872488965)) (node (lf 12416491657) (lf 105562780532800) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874249) (lf 105564793733166) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 1130511269615927332) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887652997285959254020) (lf 1597464) (lf 134154915053656) (lf 9887652997285959254020)) (node (lf 167130062790702) (lf 1008905279020367896) (lf 167130062790702) (lf 167130062790702)) (node (lf 121510599237781) (lf 12885524544) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664576213) (lf 1062963871671484496) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516339626131) (lf 11678277678) (lf 8707800059272789360708) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 810733699934355484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 1130522262853320712) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 8707745983091911983112) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 1008923977362178134) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 10603790366) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 10403086356) (lf 1925349) (lf 1925349)) (node (lf 3375425) (lf 127552879132686) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3342711) (lf 127554355527716) (lf 13221601413)) (node (lf 15771984011) (lf 14228258900) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939107644646129676) (lf 819754093060210740) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429788191944442740780) (lf 936839992360697894) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 25840603750411) (lf 13087506460) (lf 972867685371478052) (lf 25840603750411)) (node (lf 64325255864371) (lf 116553870278680) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254295) (lf 14362001480) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986798647) (lf 1130534363923857512) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447000599) (lf 12080930868) (lf 9445705857616602398800) (lf 47832447000599)) (node (lf 417835) (lf 10469605404) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 16845471756) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 7231763265011608305676) (lf 3277079) (lf 3277079))) (node (node (lf 999903581552459918) (lf 9664299032) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806492703664571351088) (lf 783720898397323308) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7852597349) (lf 10403102742) (lf 7852597349) (lf 7852597349)) (node (lf 3375437) (lf 8781623034677966864398) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9597689991) (lf 3506559) (lf 13153894448) (lf 9597689991)) (node (lf 103915460010125) (lf 774706000279355416) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513254010252525640) (lf 12080234548) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16040943791) (lf 127553751547952) (lf 16040943791) (lf 16040943791))) (node (node (lf 783705509597364358) (lf 878297596391964716) (lf 9076770953051996094502) (lf 783705509597364358)) (node (lf 134702591025301) (lf 1135024762163740696) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568621101206) (lf 14362001486) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 14020102025498287898684) (lf 81372987424776) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 963870386419851398) (lf 963877535526600768) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056347) (lf 774706002158518302) (lf 2056347) (lf 2056347)) (node (lf 778319) (lf 1062926485121359884) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 129751768203276) (lf 3178789) (lf 3178789))) (node (node (lf 10773348927598900822020) (lf 810734804009386014) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953868503918762827780) (lf 100067101294636) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16443547813) (lf 11007123492) (lf 16443547813) (lf 16443547813)) (node (lf 3375445) (lf 130851816718356) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 134150485868566) (lf 1597573)) (node (lf 15503515783) (lf 963865987433283630) (lf 15503515783) (lf 15503515783)) (node (lf 7047094345) (lf 138550008840236) (lf 7047094345) (lf 7047094345)) (node (lf 1108016365787996326) (lf 16846323828) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9597722763) (lf 100066497314840) (lf 130855037943876) (lf 9597722763)) (node (lf 131403384971407) (lf 819750793317302296) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 12214452278) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679251) (lf 1130522266879852612) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 810743601377476654) (lf 7969876246530466807864) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 8264916049926136627228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 738675560167014408) (lf 761939) (lf 761939)) (node (lf 17249050817) (lf 882780298319101960) (lf 17249050817) (lf 17249050817))) (node (node (lf 253979) (lf 123158389325900) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 7084369466302363254814) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474257) (lf 936833944174329870) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391797) (lf 9076770938758344933388) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3211631) (lf 8560262110191096102934) (lf 1409392645)) (node (lf 101166211170440) (lf 12886081600) (lf 101166211170440) (lf 101166211170440)) (node (lf 15772246155) (lf 1135002771931103278) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 1062939682415673380) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049483) (lf 783712100156727324) (lf 135255500439656) (lf 95118293049483)) (node (lf 7717953587) (lf 100060793061400) (lf 7717953587) (lf 7717953587)) (node (lf 121510330671253) (lf 12885540928) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461493) (lf 1098992668690514000) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108525670533) (lf 864790095440904244) (lf 8707836088069808390212) (lf 117108525670533)) (node (lf 31339772813337) (lf 819740899189112860) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 1130533257969762312) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 8560226073697495678984) (lf 3514795) (lf 3514795))) (node (node (lf 990895282651873420) (lf 15033983072) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575583) (lf 1008893184392675358) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 137998641790996) (lf 1925351) (lf 1925351)) (node (lf 3506497) (lf 135249460641806) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 135250937036836) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 711654505045000216) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028331806735) (lf 9297978767246163886132) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484325) (lf 1130531060959739942) (lf 16980484325) (lf 16980484325))) (node (node (lf 43432789794823) (lf 864780749256523806) (lf 7969876235535350530084) (lf 43432789794823)) (node (lf 31339638464533) (lf 117653516156952) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986667543) (lf 123151745400908) (lf 7986667543) (lf 7986667543)) (node (lf 135805189939383) (lf 1130534364192292972) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84023517546404981246148614) (lf 878307492667850806) (lf 9076843038133824847960) (lf 84023517546404981246148614)) (node (lf 1548459) (lf 10469621788) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 85221546786828) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 9445372553860781031436) (lf 3375389) (lf 3375389))) (node (node (lf 319523) (lf 138548129792024) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 9297942734051098345516) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 747682760361295894) (lf 7315693637) (lf 7315693637)) (node (lf 3539277) (lf 82473304375316) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11208351879) (lf 95668451541038) (lf 15838576688) (lf 11208351879)) (node (lf 1062952877763674276) (lf 864777994168942616) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15034097808) (lf 8265105214304626065460) (lf 15034097808) (lf 15034097808)) (node (lf 17248936173) (lf 138004682096688) (lf 17248936173) (lf 17248936173))) (node (node (lf 79724190736521) (lf 878307491996762156) (lf 972878680487821360) (lf 79724190736521)) (node (lf 9002857885867424759956) (lf 6420178592157042720796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603545) (lf 16912449614) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104664527037) (lf 7969660047360073564168) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 48929945346069) (lf 13087801408) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575917) (lf 9297933719155262193694) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 1130534357749841932) (lf 15101321375) (lf 15101321375)) (node (lf 3326245) (lf 6125057699778824273932) (lf 3326245) (lf 3326245))) (node (node (lf 15369347237) (lf 86871082893342) (lf 15369347237) (lf 15369347237)) (node (lf 125358554259650) (lf 94563100852268) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449944167) (lf 1269808) (lf 7449944167) (lf 7449944167)) (node (lf 3359063) (lf 936830091722620948) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 7969741119849947774998) (lf 1597575)) (node (lf 127005875298439) (lf 98965710815284) (lf 127005875298439) (lf 127005875298439)) (node (lf 7047028745) (lf 9297969756748374245422) (lf 7047028745) (lf 7047028745)) (node (lf 1621353597059760200) (lf 17181925504) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13624270987) (lf 13086818328) (lf 118761215164496) (lf 13624270987)) (node (lf 1071952929991475342) (lf 954858784151683096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762089264516544363790356) (lf 8265105215404137693238) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 1071964473856475204) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496403) (lf 95668450951214) (lf 8707836081472738623544) (lf 15944596496403)) (node (lf 101717107859607) (lf 6715398554930970476572) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 85221278351368) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 7231952413996934955016) (lf 3162371) (lf 3162371))) (node (node (lf 1269907) (lf 138549404860492) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 9297978755151535980574) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942040) (lf 1130531059349127182) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408183) (lf 9076473702282449567758) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 9076897045045469675542) (lf 4630683653)) (node (lf 127555698196616) (lf 1179720) (lf 127555698196616) (lf 127555698196616)) (node (lf 59928551710733) (lf 1135002771931119662) (lf 59928551710733) (lf 59928551710733)) (node (lf 59930564993069) (lf 1130537657895387172) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 95118293049477) (lf 810737553593761820) (lf 140753327095916) (lf 95118293049477)) (node (lf 16308936883) (lf 1135007169977434136) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 123158187999296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513849524) (lf 1044953871208480856) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954862087519248530) (lf 98961147199523) (lf 9445705851019532632132) (lf 954862087519248530)) (node (lf 12416639157) (lf 7822284264148849655836) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 1130538755527983112) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 9002983960264349253640) (lf 3227913) (lf 3227913))) (node (node (lf 10551960965571011592206) (lf 85771570872344) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864796144030826654) (lf 117658348077086) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990891) (lf 936833944576983060) (lf 1990891) (lf 1990891)) (node (lf 3227973) (lf 8781388847497343172622) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3473789) (lf 107763280150566) (lf 2617319431)) (node (lf 26941055082509) (lf 864776894657298456) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989263) (lf 954862082686779444) (lf 6375989263) (lf 6375989263)) (node (lf 1135037413930598572) (lf 1107976778201088038) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96216999387275) (lf 107212987531294) (lf 9445705833427346587684) (lf 96216999387275)) (node (lf 93089501971846011145191444) (lf 117653516173336) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804653084887) (lf 1135023662652096588) (lf 135804653084887) (lf 135804653084887)) (node (lf 135805122822326) (lf 1108016360619688046) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100615985488007) (lf 12215148598) (lf 9076870059731589120088) (lf 100615985488007)) (node (lf 1564843) (lf 117658213859356) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 882790748511567884) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 7231790286609372577804) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 819740903752515612) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 8264952087519248678956) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1130511268676403222) (lf 6778560549) (lf 6778560549)) (node (lf 3539279) (lf 91269397528596) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1188963496369373188) (lf 13087408206) (lf 17180917808) (lf 1188963496369373188)) (node (lf 1062952877763625100) (lf 10603446296) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7718232147) (lf 138550545711156) (lf 7718232147) (lf 7718232147)) (node (lf 17248936145) (lf 882806692436803640) (lf 17248936145) (lf 17248936145))) (node (node (lf 79724123619464) (lf 107213927055404) (lf 1153029265336860720) (lf 79724123619464)) (node (lf 1499191) (lf 711654508132024348) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 123159664394326) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445872513899808129212) (lf 9076473698983914684424) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31337759285257) (lf 13086851144) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074909) (lf 7822203200455068467230) (lf 4094074909) (lf 4094074909)) (node (lf 70925010280529) (lf 1130538755796418572) (lf 70925010280529) (lf 70925010280529)) (node (lf 3309863) (lf 7231871351402665394188) (lf 3309863) (lf 3309863))) (node (node (lf 125906229502117) (lf 819749699845537836) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839118409) (lf 94563235102764) (lf 5839118409) (lf 5839118409)) (node (lf 7986864231) (lf 13154607172) (lf 7986864231) (lf 7986864231)) (node (lf 3359067) (lf 7674728321559367811092) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90170020102166) (lf 90119)) (node (lf 10847144907794593103878) (lf 11543904300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1468229559387750406) (lf 1008900880974069804) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 843815) (lf 16846094424) (lf 843815) (lf 843815))) (node (node (lf 1188989885655097348) (lf 138549405024380) (lf 129754720993336) (lf 1188989885655097348)) (node (lf 61026184060967) (lf 94563100622872) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916691) (lf 100060793208886) (lf 14295916691) (lf 14295916691)) (node (lf 140753462198504) (lf 1130531062167699512) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1543675923) (lf 1008900885470511148) (lf 1098997064119550000) (lf 1543675923)) (node (lf 65424767508503) (lf 9297870667660967264284) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691760790363645214744) (lf 698134917183275016) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1720439936224313406) (lf 114358336749576) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10330573011789929414664) (lf 1597512) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953559221) (lf 810734799177547806) (lf 12953559221) (lf 12953559221)) (node (lf 12987084341976450662480) (lf 738675560569667598) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3178801) (lf 7969876222341210996748) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3260777) (lf 9445561710542689075222) (lf 1597587)) (node (lf 12416508041) (lf 100065222443062) (lf 12416508041) (lf 12416508041)) (node (lf 48933166948361) (lf 9297978763947629002798) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 828752501791981604) (lf 7449976939) (lf 7449976939))) (node (node (lf 42333143932939) (lf 123158389325848) (lf 140751448047696) (lf 42333143932939)) (node (lf 1369129474381430828) (lf 98960878764056) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134704738771155) (lf 1008911876090298432) (lf 134704738771155) (lf 134704738771155)) (node (lf 64329148440629) (lf 1130522267685158992) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 46732801155093) (lf 107214061289518) (lf 9445840952411284226104) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 95667980976156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1130511267736879112) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 7674728314962298044424) (lf 3260675) (lf 3260675))) (node (node (lf 10478164998020038606868) (lf 1008922875703066708) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309023) (lf 86866653675550) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 1098963530759962638) (lf 876645) (lf 876645)) (node (lf 3506491) (lf 107761669537806) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 107763145932836) (lf 13221568645)) (node (lf 15772000427) (lf 138548129792076) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 123156980039726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590572) (lf 1130504672680280102) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 774704907278172292) (lf 954852741669879836) (lf 7969741127546529169444) (lf 774704907278172292)) (node (lf 1482805) (lf 12885426200) (lf 1482805) (lf 1482805)) (node (lf 5973401683) (lf 138546787237960) (lf 5973401683) (lf 5973401683)) (node (lf 7986896983) (lf 1062977065811017832) (lf 7986896983) (lf 7986896983))) (node (node (lf 17044108140551) (lf 963869282075574307) (lf 8781623070961850581072) (lf 17044108140551)) (node (lf 516147) (lf 10469572636) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 698140415009931276) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 9445840926023005159432) (lf 3244301) (lf 3244301))) (node (node (lf 855771350710796430) (lf 100065222246424) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705601592) (lf 6715398563727063498796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 1130534358286712852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227975) (lf 1107963581577953294) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617434119) (lf 3408255) (lf 135251071254566) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 1008892084880637976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412365) (lf 12080218164) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927727) (lf 138002668585008) (lf 7449927727) (lf 7449927727))) (node (node (lf 96217938911367) (lf 1135014319085289502) (lf 8707836071577133973542) (lf 96217938911367)) (node (lf 134702859493557) (lf 1135023662652096536) (lf 134702859493557) (lf 134702859493557)) (node (lf 999917878962176150) (lf 14227767374) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2072701) (lf 8559919828922833928200) (lf 2072701) (lf 2072701))) (node (node (lf 963857191810515078) (lf 107215269232704) (lf 9445840978799563292776) (lf 963857191810515078)) (node (lf 2056371) (lf 6641602572536254922782) (lf 2056371) (lf 2056371)) (node (lf 6376054863) (lf 1130522263121756172) (lf 6376054863) (lf 6376054863)) (node (lf 3473695) (lf 107761535320076) (lf 3473695) (lf 3473695))) (node (node (lf 10773132750418740527108) (lf 10470162460) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042086981) (lf 819749695416352812) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 1130534358420930582) (lf 15906676933) (lf 15906676933)) (node (lf 3277139) (lf 118757188632596) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 114359276273686) (lf 1138821)) (node (lf 15503581351) (lf 95667175882798) (lf 15503581351) (lf 15503581351)) (node (lf 7047028805) (lf 8265105209906579554348) (lf 7047028805) (lf 7047028805)) (node (lf 16577847527) (lf 16846258284) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 95660598911000) (lf 118760409858116) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 11543085080) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8929188018558074372242) (lf 1008906378532192310) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753327947984) (lf 936856485035114564) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 10134659219) (lf 1135001675037114412) (lf 1153052355081388080) (lf 10134659219)) (node (lf 65425170161703) (lf 774704902915325980) (lf 65425170161703) (lf 65425170161703)) (node (lf 15034163414) (lf 698139315229851656) (lf 15034163414) (lf 15034163414)) (node (lf 8657838145) (lf 134149546344456) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330573028832560971784) (lf 116559171977292) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12685058221) (lf 8264952079822667284510) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 85221681004558) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277107) (lf 7969930265536739541004) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 9076680872263355498518) (lf 1409359877)) (node (lf 15637880997) (lf 105562780565568) (lf 15637880997) (lf 15637880997)) (node (lf 57730333745161) (lf 963865983540854830) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 1130522264732368932) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797121270128132100) (lf 138549404860440) (lf 135254426697816) (lf 9887797121270128132100)) (node (lf 167130062790700) (lf 12080021528) (lf 167130062790700) (lf 167130062790700)) (node (lf 134704738771141) (lf 1135012667535753280) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576181) (lf 1130533262801600592) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108525670547) (lf 13087653934) (lf 9002947964452679057476) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 810733700068573212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1044920334828765192) (lf 1728715) (lf 1728715)) (node (lf 3416479) (lf 8781532959386884407304) (lf 3416479) (lf 3416479))) (node (node (lf 846763051944411276) (lf 14362632278) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516127) (lf 1134993975838048286) (lf 516127) (lf 516127)) (node (lf 1990885) (lf 738675560972320788) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 129751902421006) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 129753378816036) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 14362476630) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 819754093462863924) (lf 5436465227) (lf 5436465227)) (node (lf 16980484331) (lf 1130517866820010022) (lf 16980484331) (lf 16980484331))) (node (node (lf 43432789794827) (lf 1135014318951071772) (lf 7231952429390097743908) (lf 43432789794827)) (node (lf 29140480991253) (lf 589848) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986667603) (lf 1135024762163740744) (lf 7986667603) (lf 7986667603)) (node (lf 7986667575) (lf 1099005862830047336) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650327059) (lf 13087703092) (lf 9076870055333542608976) (lf 30238650327059)) (node (lf 11584834534455200006170) (lf 1134992876326453276) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389369885) (lf 738675560435449868) (lf 8389369885) (lf 8389369885)) (node (lf 3326231) (lf 7969633027961332547596) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140077751713934) (lf 9664315416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744825) (lf 7895990184446622285868) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 16845553686) (lf 7047258181) (lf 7047258181)) (node (lf 3391821) (lf 9076770939857856561166) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134560903) (lf 3539327) (lf 13959299120) (lf 10134560903)) (node (lf 130304812884133) (lf 783713199668314136) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513262256791076936) (lf 1135006070466002996) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16040911023) (lf 138004279394352) (lf 16040911023) (lf 16040911023))) (node (node (lf 783713206245908618) (lf 810742501865848876) (lf 9445705834526858215462) (lf 783713206245908618)) (node (lf 134702322458773) (lf 15033171992) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 1135024762163740750) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020088509751603462204) (lf 6789068426640514777096) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 7896026205551422750854) (lf 1008911880586788928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 774706002561171486) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6375989279) (lf 1062934733606715404) (lf 6375989279) (lf 6375989279)) (node (lf 3195173) (lf 130851279847436) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414894044026257412) (lf 819742003264143390) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940561512800755716) (lf 9297978762848117375020) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15369543845) (lf 16845668388) (lf 15369543845) (lf 15369543845)) (node (lf 3391829) (lf 134150351650836) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 135249997512726) (lf 1138823)) (node (lf 100617059360903) (lf 11678122030) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416009) (lf 6715425586424339398702) (lf 5436416009) (lf 5436416009)) (node (lf 1908841) (lf 16509747227) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 105557411520536) (lf 134153572876356) (lf 11476770955)) (node (lf 131403384938639) (lf 864786790262095896) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 1135007169977630774) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896979) (lf 1044942876092203076) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161207443) (lf 819750793317302307) (lf 9445615772429915291704) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 94568469331996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778323) (lf 1130493675550572552) (lf 778323) (lf 778323)) (node (lf 141304224555201) (lf 936823494652854280) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 221203) (lf 622627) (lf 221203) (lf 221203)) (node (lf 16980091053) (lf 819741998432305182) (lf 16980091053) (lf 16980091053)) (node (lf 141302345441489) (lf 1130517865209397262) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424565) (lf 9445795892225754628108) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 9002983967960930648086) (lf 2483134469)) (node (lf 127555698213028) (lf 9664299080) (lf 127555698213028) (lf 127555698213028)) (node (lf 128656485138570) (lf 963865983540903982) (lf 128656485138570) (lf 128656485138570)) (node (lf 1941613) (lf 1130533259848810532) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720901) (lf 783715955829489692) (lf 140753058660456) (lf 86321394720901)) (node (lf 92487031301390908245950482) (lf 963870381587218456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470204565) (lf 116561118134336) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 1130537660848177232) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136348821) (lf 878307492533633076) (lf 8781623064364780814404) (lf 117110136348821)) (node (lf 35737953558553) (lf 8264961085922410414108) (lf 35737953558553) (lf 35737953558553)) (node (lf 1663131) (lf 1071941932593037320) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 8707800026287440527368) (lf 3547567) (lf 3547567))) (node (node (lf 8117414155484147122316) (lf 1135030262339436640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 10603839518) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 1130504671472320532) (lf 1990887) (lf 1990887)) (node (lf 3522881) (lf 140747018862606) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3391869) (lf 140748495257636) (lf 1105927)) (node (lf 59926672416811) (lf 783712100156669976) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302214671) (lf 8265006135112823734324) (lf 5302214671) (lf 5302214671)) (node (lf 15906676909) (lf 1062940781927301158) (lf 15906676909) (lf 15906676909))) (node (node (lf 43433863667727) (lf 878307491057238046) (lf 8560172045895129923620) (lf 43433863667727)) (node (lf 64325255864357) (lf 622616) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 639052) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259798) (lf 1099008061853302892) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615985488019) (lf 107214598111286) (lf 9445777919608686968920) (lf 100615985488019)) (node (lf 1548443) (lf 8265096193911231774748) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 137998104920076) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 81373255860236) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 711654512695427100) (lf 352291) (lf 352291)) (node (lf 140750441922748) (lf 6715425585324827770924) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693605) (lf 85222217875478) (lf 7315693605) (lf 7315693605)) (node (lf 3359055) (lf 6789077440436839301140) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 98965710602275) (lf 15972810800) (lf 11208417415)) (node (lf 1062944631225090188) (lf 86866519113752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 117659824472116) (lf 1728595) (lf 1728595)) (node (lf 16040960209) (lf 138005084799024) (lf 16040960209) (lf 16040960209))) (node (node (lf 114908697059469) (lf 94568939323436) (lf 936856480001851440) (lf 114908697059469)) (node (lf 9002839869819446395028) (lf 6641539521041959993372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 117661971955796) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445872513900345131228) (lf 82472499068936) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31337759301641) (lf 1135012670153392192) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575901) (lf 6641611579735509680158) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 1098963530625744908) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 7231862344203410636812) (lf 3162407) (lf 3162407))) (node (node (lf 12148056197) (lf 10604380190) (lf 12148056197) (lf 12148056197)) (node (lf 116561454579844) (lf 94563235069996) (lf 116561454579844) (lf 116561454579844)) (node (lf 7986815079) (lf 2056240) (lf 7986815079) (lf 7986815079)) (node (lf 3424599) (lf 972858889278455828) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 972859988790083606) (lf 1204363)) (node (lf 8486322024707295297670) (lf 954862086713409588) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 819750794927980590) (lf 48933703852101) (lf 48933703852101)) (node (lf 197919140266056) (lf 747687708499165220) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 13624500363) (lf 10939367448) (lf 127557308317776) (lf 13624500363)) (node (lf 1071961176664260750) (lf 963865983540641816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 117659958689846) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 1130534361507938372) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 107214061240366) (lf 8781623057767711047736) (lf 29139004465171)) (node (lf 135802102669479) (lf 783712102170083356) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 137997836484616) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 7674674271766769500168) (lf 3187075) (lf 3187075))) (node (node (lf 1269899) (lf 138551552344140) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 7896071241543333707806) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 1062934733740933134) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 90169483231246) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3178869) (lf 9445840933719586553878) (lf 4630814725)) (node (lf 1400875) (lf 138548129792072) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 116559910174766) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429645) (lf 1130538757407031332) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 6346382602072256233604) (lf 878300893853155356) (lf 135255903092846) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 105558217064472) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 138551351017536) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1103514964915290292) (lf 1130531064315183192) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087049461892) (lf 98966985867316) (lf 8707908145663846449220) (lf 954862087049461892)) (node (lf 12953526455) (lf 8265006121918684200988) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 1153006725885853704) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 9076770936559321677832) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613777399830) (lf 86871082516504) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 123155906297886) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1130522263658627092) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 7969741115451901263886) (lf 3293509) (lf 3293509)))) (node (node (node (lf 73735) (lf 3506557) (lf 114360350015526) (lf 73735)) (node (lf 59926672416805) (lf 85766739034136) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731087) (lf 963869282075738164) (lf 7449731087) (lf 7449731087)) (node (lf 1957999) (lf 1130538757541249062) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 954852741804097566) (lf 972868784883105830) (lf 87420906365063)) (node (lf 93091568025198314593337364) (lf 639000) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881943) (lf 1008923970718318668) (lf 122610110881943) (lf 122610110881943)) (node (lf 1112522164304265398) (lf 1130538762373087342) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118208171532423) (lf 13087719478) (lf 9445804941206451241048) (lf 118208171532423)) (node (lf 1564827) (lf 9298122869240100470812) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 1130511268005314572) (lf 6510338135) (lf 6510338135)) (node (lf 3522845) (lf 90169349013516) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 85771571232796) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 98967589650476) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 936833944711200790) (lf 16443580645) (lf 16443580645)) (node (lf 3178833) (lf 9932505108) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740205143286557491204) (lf 123156242235488) (lf 107764488110136) (lf 9740205143286557491204)) (node (lf 1433647) (lf 1134993975837704216) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 864791189114060854) (lf 5839151123) (lf 5839151123)) (node (lf 17248919785) (lf 1130511270958104632) (lf 17248919785) (lf 17248919785))) (node (node (lf 936828446616682632) (lf 94563234840611) (lf 972891874627551280) (lf 936828446616682632)) (node (lf 31339772796967) (lf 711654508266242076) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287332377) (lf 138552827412566) (lf 53332287332377) (lf 53332287332377)) (node (lf 9335178535360133824700) (lf 90169080578056) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 48929945329673) (lf 10939383880) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107765) (lf 8264925058224903012382) (lf 8389107765) (lf 8389107765)) (node (lf 106390194929471084095537232) (lf 698140415144149006) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326247) (lf 8707610877302113878028) (lf 3326247) (lf 3326247))) (node (node (lf 8412526040113556504708) (lf 94567664255020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6912925775) (lf 1008900880974053420) (lf 6912925775) (lf 6912925775)) (node (lf 909415) (lf 16845930564) (lf 909415) (lf 909415)) (node (lf 3391835) (lf 8560172037099036901396) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286739) (lf 3375457) (lf 10066722838) (lf 286739)) (node (lf 10847144912192639614982) (lf 810743600102408238) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1468229559387799558) (lf 11543363628) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 16040927463) (lf 15570526312) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731907719) (lf 89620666875928) (lf 135252279214136) (lf 9731907719)) (node (lf 61026184060943) (lf 94563234840600) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309215443) (lf 963870381587365942) (lf 16309215443) (lf 16309215443)) (node (lf 130857723298000) (lf 1130533261190987832) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 5570207763) (lf 1008913530458210348) (lf 1108004263508508720) (lf 5570207763)) (node (lf 30239992635415) (lf 6420241642551826022428) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509781) (lf 1130480481410842632) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105473) (lf 118756383326216) (lf 2105473) (lf 2105473))) (node (node (lf 10330573028832560988180) (lf 138551552344136) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559213) (lf 810734799445983262) (lf 12953559213) (lf 12953559213)) (node (lf 12987084341976316444752) (lf 1130493675953225742) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3211569) (lf 8560172032700990390284) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7674728322658879438870) (lf 7158066364012550996100)) (node (lf 15637880999) (lf 12214992950) (lf 15637880999) (lf 15637880999)) (node (lf 57729259970569) (lf 7896071250339426730030) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 1130504672546062372) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143932933) (lf 286744) (lf 127557845188696) (lf 42333143932933)) (node (lf 167129056133164) (lf 98961281417240) (lf 167129056133164) (lf 167129056133164)) (node (lf 119311307530389) (lf 12885491776) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329169461) (lf 1044949473161969744) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004465157) (lf 1008901984982138926) (lf 7969930296323065118788) (lf 29139004465157)) (node (lf 9076653869361651925142) (lf 9297942725255005323292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 936833943771676680) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 7969876220142187741192) (lf 3293443) (lf 3293443))) (node (node (lf 10478164998020038606860) (lf 14228414548) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516151) (lf 954849988058873886) (lf 516151) (lf 516151)) (node (lf 13060808272824844976162) (lf 1107970730014720014) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3522875) (lf 114358739402766) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3277175) (lf 114360215797796) (lf 10000375941)) (node (lf 11745452171) (lf 1179726) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 9298167915131978907694) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 882796796832153638) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 774704907479523460) (lf 1008895937198424092) (lf 8781397866791225835556) (lf 774704907479523460)) (node (lf 31339638579237) (lf 1135012667535654936) (lf 31339638579237) (lf 31339638579237)) (node (lf 7986683991) (lf 1008922871206674504) (lf 7986683991) (lf 7986683991)) (node (lf 7986896951) (lf 1130533264412213352) (lf 7986896951) (lf 7986896951))) (node (node (lf 30238650343447) (lf 1008905279020367907) (lf 9002983999846767853648) (lf 30238650343447)) (node (lf 516139) (lf 85767142080540) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 1130485979237498892) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 78074720927756) (lf 3244303) (lf 3244303))) (node (node (lf 999886538786652302) (lf 105562780467224) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806492703664705601584) (lf 783720897994670124) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1876069) (lf 1130537656821645332) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 1152999578522746894) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 3441023) (lf 140748629475366) (lf 188423)) (node (lf 90673421238057828838834188) (lf 10469212184) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412361) (lf 1135006070465986612) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 118757658394672) (lf 7449731119) (lf 7449731119))) (node (node (lf 6420178585566483398790) (lf 783720896249823267) (lf 8781623047872106397734) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 1008923970718318616) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 1135023662652096590) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889558125) (lf 9076437670186895654920) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 963870386419851410) (lf 107215269249088) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1400987) (lf 6715389548831227346974) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 1044920335097200652) (lf 778327) (lf 778327)) (node (lf 3490079) (lf 114358605185036) (lf 3490079) (lf 3490079))) (node (node (lf 10773348927599370608674) (lf 774706006990356510) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 46734412128261) (lf 7822239236948668891180) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 1130537656955863062) (lf 15906676901) (lf 15906676901)) (node (lf 3293523) (lf 127553281785876) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 118757322850326) (lf 1204357)) (node (lf 12282290311) (lf 95667175915566) (lf 12282290311) (lf 12282290311)) (node (lf 4899512329) (lf 117659287601196) (lf 4899512329) (lf 4899512329)) (node (lf 16040911015) (lf 15973179502) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 98966985670680) (lf 127556503011396) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 1135001672419213336) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 12214435894) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 1130517868833275972) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 1135014320024813612) (lf 1153056753127964720) (lf 12013707411)) (node (lf 65424633159703) (lf 774704903049543708) (lf 65424633159703) (lf 65424633159703)) (node (lf 15034163412) (lf 10402988040) (lf 15034163412) (lf 15034163412)) (node (lf 70926889394241) (lf 135249057988616) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1269787) (lf 116561319460940) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 98966650126366) (lf 12685058205) (lf 12685058205)) (node (lf 123709890961617) (lf 882790748645785614) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326259) (lf 8560262104693537964044) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 8560226081394077073430) (lf 2483101701)) (node (lf 15637717129) (lf 105562780581952) (lf 15637717129) (lf 15637717129)) (node (lf 5302231115) (lf 11677532206) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 1044925283906158628) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720907) (lf 878288799225069596) (lf 140751984918616) (lf 86321394720907)) (node (lf 3691421747) (lf 1135006070465789976) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 963875879145553984) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706483601589) (lf 1071971070926241872) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283283) (lf 1135014320159031342) (lf 9445669822222513602628) (lf 117110136283283)) (node (lf 1515577) (lf 8264952078723155656732) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 1130531058946473992) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 9445615746041636225032) (lf 3449251) (lf 3449251))) (node (node (lf 990878240020267148) (lf 14362894422) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 1008893184392658974) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 1130493676355878932) (lf 1876163) (lf 1876163)) (node (lf 3440961) (lf 130851414065166) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 130852890460196) (lf 13221666949)) (node (lf 1417261) (lf 15033565280) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 8264961099116549947444) (lf 7449747535) (lf 7449747535)) (node (lf 15906726061) (lf 1130522264866586662) (lf 15906726061) (lf 15906726061))) (node (node (lf 43433863536651) (lf 774708756708950046) (lf 7969822192339821985828) (lf 43433863536651)) (node (lf 64324987412517) (lf 5235114008) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839151127) (lf 15033172040) (lf 5839151127) (lf 5839151127)) (node (lf 13798700558169410289718) (lf 1108013062084804712) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832446984211) (lf 1135006073083625524) (lf 8707908156658962727000) (lf 47832446984211)) (node (lf 1564861) (lf 963856087936253980) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 1130493675819008012) (lf 15101305045) (lf 15101305045)) (node (lf 3408153) (lf 8707502790911056789516) (lf 3408153) (lf 3408153))) (node (node (lf 1335331) (lf 116557896908824) (lf 1335331) (lf 1335331)) (node (lf 106115624304824) (lf 8264925065921484406828) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258149) (lf 738675561106538518) (lf 7047258149) (lf 7047258149)) (node (lf 3457357) (lf 9076870019049658892302) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208302727) (lf 123158389325859) (lf 14496235568) (lf 11208302727)) (node (lf 130303739076749) (lf 810734797835190296) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513262256791060552) (lf 8265096207105371308084) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 131407344877742) (lf 129752774836272) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206245908614) (lf 878300894926897196) (lf 9076870032243798425638) (lf 783713206245908614)) (node (lf 6936804533563976614036) (lf 16912449560) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 15033172046) (lf 1777753) (lf 1777753)) (node (lf 141304224719085) (lf 7231790284410349322248) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 13745439023113) (lf 1008913531800387648) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 8264916051025648255006) (lf 1548349) (lf 1548349)) (node (lf 778271) (lf 1130533258238197772) (lf 778271) (lf 778271)) (node (lf 3227941) (lf 135249326424076) (lf 3227941) (lf 3227941))) (node (node (lf 12148121765) (lf 864777999537930270) (lf 12148121765) (lf 12148121765)) (node (lf 11953940565910847266820) (lf 8265006130714777223212) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9003074085041038983332) (lf 11141341222) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424597) (lf 135249863294996) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 140747555733526) (lf 1204359)) (node (lf 127005875364007) (lf 1135002773273673774) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159881) (lf 8264952088618760306734) (lf 7047159881) (lf 7047159881)) (node (lf 197919140266084) (lf 16846340214) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 13624254603) (lf 105564055535640) (lf 135253084520516) (lf 13624254603)) (node (lf 855780147877691534) (lf 95662612267032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972254741) (lf 8265096208204882935862) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 1062957274601717828) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 864786796906020910) (lf 7969930289725995352120) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 9297933718055750565916) (lf 101717107957927) (lf 101717107957927)) (node (lf 680011) (lf 747682759421771784) (lf 680011) (lf 680011)) (node (lf 17248821441) (lf 1062924286098276360) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286299) (lf 1335372) (lf 1286299) (lf 1286299)) (node (lf 16980091037) (lf 8264961087021922041886) (lf 16980091037) (lf 16980091037)) (node (lf 9445746397716005191888) (lf 1130522263255973902) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3506485) (lf 81373390077966) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 9076770944255903072278) (lf 4630618117)) (node (lf 127554490237064) (lf 9664315464) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535388921869) (lf 1008901980485697582) (lf 44535388921869) (lf 44535388921869)) (node (lf 68726792478797) (lf 1071946881670430756) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95117487743109) (lf 878297595318222876) (lf 134156257230956) (lf 95117487743109)) (node (lf 12282405043) (lf 1008906378532012056) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 8265105220901695832128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980628) (lf 1107999867945271376) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 810733704834072708) (lf 98966985834548) (lf 9002983993249698086980) (lf 810733704834072708)) (node (lf 35737953542169) (lf 100066027552796) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956932425629850) (lf 1130534357481406472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178761) (lf 9445669789237164769288) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 16912769148) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 8265096195010743402526) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 882790749048438804) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 6125057700878335901710) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 11140464678) (lf 1006706695)) (node (lf 59926403964941) (lf 810733698323546136) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556239) (lf 105565196386356) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980484269) (lf 1130533259983028262) (lf 16980484269) (lf 16980484269))) (node (node (lf 9961593105863866925062) (lf 107212987498526) (lf 8707836070477622345764) (lf 9961593105863866925062)) (node (lf 64325255864341) (lf 138546787221528) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415315) (lf 1008922871206674508) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805928259766) (lf 1130537662727225452) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118208171532435) (lf 954863187500105782) (lf 8781713147352444665944) (lf 118208171532435)) (node (lf 2056381) (lf 116558702215196) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 828747552983023628) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 6051198665889813790732) (lf 3440925) (lf 3440925))) (node (node (lf 417827) (lf 783712106733486108) (lf 417827) (lf 417827)) (node (lf 140750441922744) (lf 810742496027377708) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564549) (lf 1130504671606538262) (lf 7852564549) (lf 7852564549)) (node (lf 3408207) (lf 7969669061156398088212) (lf 3408207) (lf 3408207)))) (node (node (node (lf 747680011046158471) (lf 105564056191040) (lf 16375513136) (lf 747680011046158471)) (node (lf 1062952877763674252) (lf 86866653331480) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 9298122882434240004148) (lf 5839167571) (lf 5839167571)) (node (lf 17248936169) (lf 138005219033136) (lf 17248936169) (lf 17248936169))) (node (node (lf 114908697059465) (lf 107213927022636) (lf 972885277557686320) (lf 114908697059465)) (node (lf 9002857884217955877012) (lf 7084261378811794538524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348761) (lf 123159530176596) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445872513900345131196) (lf 6789077433839769534472) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 48929945346057) (lf 5100863523) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389140541) (lf 783713201681711134) (lf 8389140541) (lf 8389140541)) (node (lf 123160269340830) (lf 1130537656284774412) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211559) (lf 7969732107153134878732) (lf 3211559) (lf 3211559))) (node (node (lf 15369281669) (lf 1134993977180651550) (lf 15369281669) (lf 15369281669)) (node (lf 125357547602052) (lf 963864884029227052) (lf 125357547602052) (lf 125357547602052)) (node (lf 860263) (lf 12349300792) (lf 860263) (lf 860263)) (node (lf 3490135) (lf 1044916484390125588) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 1107967979624464406) (lf 1335435)) (node (lf 12416508069) (lf 12080775220) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874309) (lf 7822239238048180518958) (lf 57729796874309) (lf 57729796874309)) (node (lf 197919140249672) (lf 1130494776941264932) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 7453250302387237781643) (lf 13086851096) (lf 129756331606096) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 11677319192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974708232082422267924) (lf 123157516910646) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880243) (lf 1130537660042870852) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190509587) (lf 95668450983982) (lf 9076770962947600744504) (lf 46731190509587)) (node (lf 135802102669463) (lf 783712102304301084) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 828747552714588168) (lf 1810635) (lf 1810635)) (node (lf 3195139) (lf 7969822176946659196936) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 116559171977294) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 8265006123018195828766) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564909264) (lf 1130533258372415502) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359035) (lf 91268994875406) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3195253) (lf 91270471270436) (lf 9463472261)) (node (lf 3154485291) (lf 9664315468) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 8265105211006091182126) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429613) (lf 1153011674963247140) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 702640716170477700) (lf 107212853280796) (lf 140753461313646) (lf 702640716170477700)) (node (lf 16308953267) (lf 105558351282200) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 622664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 1130533263338471512) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087519248516) (lf 107214463926324) (lf 9445777908613570691140) (lf 954862087519248516)) (node (lf 12953526453) (lf 105563585773596) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 698136016963354636) (lf 8389402717) (lf 8389402717)) (node (lf 3326217) (lf 9445705818034183798792) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777399822) (lf 94567664025624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 70922862534705) (lf 9298167906335885885470) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925283) (lf 1044920335634071572) (lf 1925283) (lf 1925283)) (node (lf 3342661) (lf 9076545759876487626766) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543626759) (lf 3539325) (lf 118758396592166) (lf 1543626759)) (node (lf 59926672416781) (lf 85767007469592) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465358) (lf 12080185396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960527) (lf 138001057775664) (lf 7449960527) (lf 7449960527))) (node (node (lf 96216999387271) (lf 10940039198) (lf 1153012772662280230) (lf 96216999387271)) (node (lf 101716973740197) (lf 138546787237912) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 14362001484) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 5460866824533992112136) (lf 2072827) (lf 2072827))) (node (node (lf 118209782210711) (lf 105564055601216) (lf 9076897081329353392216) (lf 118209782210711)) (node (lf 2056383) (lf 123155772080156) (lf 2056383) (lf 2056383)) (node (lf 6510338127) (lf 936833944040112140) (lf 6510338127) (lf 6510338127)) (node (lf 3359007) (lf 91268860657676) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 85771571265564) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 9297969755648862617644) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 972862741730230294) (lf 15638241477) (lf 15638241477)) (node (lf 3211601) (lf 101165002326036) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188989884648439812) (lf 123158389719136) (lf 114361557975096) (lf 1188989884648439812)) (node (lf 26941189349415) (lf 783720896249823256) (lf 26941189349415) (lf 26941189349415)) (node (lf 12470512451469814947858) (lf 8265006136212335362102) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 15906709713) (lf 936849887965347896) (lf 15906709713) (lf 15906709713))) (node (node (lf 114358941237388) (lf 94568939372588) (lf 1044953867785797680) (lf 114358941237388)) (node (lf 65424767508531) (lf 7895918118056491204636) (lf 65424767508531) (lf 65424767508531)) (node (lf 48933972287513) (lf 138553498501216) (lf 48933972287513) (lf 48933972287513)) (node (lf 1720445434319454302) (lf 9127198728) (lf 1720445434319454302) (lf 1720445434319454302))) (node (node (lf 48932092846101) (lf 13086867528) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094009373) (lf 95668115193886) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 9529679886) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 972854491231944716) (lf 3457325) (lf 3457325))) (node (node (lf 1368103) (lf 94567664287788) (lf 1368103) (lf 1368103)) (node (lf 5839118343) (lf 11543347244) (lf 5839118343) (lf 5839118343)) (node (lf 7449927719) (lf 13959913552) (lf 7449927719) (lf 7449927719)) (node (lf 3440987) (lf 8560226080294565445652) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3408225) (lf 101165136543766) (lf 9518673074317735018500)) (node (lf 12282355879) (lf 819750799357165614) (lf 12282355879) (lf 12282355879)) (node (lf 5436416069) (lf 1135001672419491884) (lf 5436416069) (lf 5436416069)) (node (lf 16577798375) (lf 16846225512) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731907717) (lf 94568939094040) (lf 140749837434936) (lf 9731907717)) (node (lf 61026049810447) (lf 963864884028997656) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430134419) (lf 12214403126) (lf 14430134419) (lf 14430134419)) (node (lf 140753462198480) (lf 1130537659237564472) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 5570224147) (lf 11544059948) (lf 1153040260453302320) (lf 5570224147)) (node (lf 65424633258007) (lf 6641602571436743295004) (lf 65424633258007) (lf 65424633258007)) (node (lf 123159866687700) (lf 698136016694919176) (lf 123159866687700) (lf 123159866687700)) (node (lf 8658067553) (lf 127552476479496) (lf 8658067553) (lf 8658067553))) (node (node (lf 84628054252196339615170568) (lf 10939383884) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953559197) (lf 810734799580200990) (lf 12953559197) (lf 12953559197)) (node (lf 123710025179345) (lf 747682759824424974) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244337) (lf 8707745985290935238668) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3342697) (lf 7969876227838769135638) (lf 1089541)) (node (lf 15637733513) (lf 1135007171320184886) (lf 15637733513) (lf 15637733513)) (node (lf 57730333810761) (lf 8265006131814288850990) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726091) (lf 882795697320525860) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217805837) (lf 1335320) (lf 129756868477016) (lf 42334217805837)) (node (lf 1369129474381430828) (lf 963869282075574296) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 117112149942421) (lf 1008911876090331200) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724904574675183108148) (lf 1130531063778312272) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801187861) (lf 11677319203) (lf 8560226106682844512324) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 810733699665920028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 1130517864806744072) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 8560172030501967134728) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663780156267462668) (lf 1135023665269669972) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 963857187447832606) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 1130538755930636302) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 118756785979406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3309943) (lf 118758262374436) (lf 11074117765)) (node (lf 15772016811) (lf 138548129792078) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 138550143057966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788191944845393964) (lf 1130511269750145062) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1171471) (lf 10940022812) (lf 9445480653445977653284) (lf 1171471)) (node (lf 31339638579221) (lf 5235081240) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401623) (lf 14227767368) (lf 5973401623) (lf 5973401623)) (node (lf 7986798679) (lf 1071984265065775208) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830836387863) (lf 1008913530995081268) (lf 9076770976141740277840) (lf 47830836387863)) (node (lf 516123) (lf 954848888547278876) (lf 516123) (lf 516123)) (node (lf 8389369933) (lf 10403020812) (lf 8389369933) (lf 8389369933)) (node (lf 3522835) (lf 6051171644292049518604) (lf 3522835) (lf 3522835))) (node (node (lf 999903581552459926) (lf 9664266264) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664705568816) (lf 783720898263105580) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7315726437) (lf 1130538756333289492) (lf 7315726437) (lf 7315726437)) (node (lf 3342663) (lf 9076734911060837531662) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 3473791) (lf 12348489776) (lf 319495)) (node (lf 130303739125901) (lf 1134992876326060056) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395977) (lf 1008905279020580916) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503516619794991923246) (lf 138003205521456) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 711647915559436422) (lf 783720904101576748) (lf 9002983976757023670310) (lf 711647915559436422)) (node (lf 134702591025317) (lf 14362001432) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270019068054) (lf 1008923970718318670) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020102025498824769596) (lf 5534689829625983565832) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 963870385950048390) (lf 954868685058244672) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056363) (lf 7084324430306089467934) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1130531059214909452) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 127552744914956) (lf 3522847) (lf 3522847))) (node (node (lf 10773348923200854310916) (lf 783713206245113886) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940565911115726917) (lf 8264961094718503436332) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16443547845) (lf 1130538756467507222) (lf 16443547845) (lf 16443547845)) (node (lf 3342675) (lf 129752305074196) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 129752439291926) (lf 1335429)) (node (lf 15503646887) (lf 95667175931950) (lf 15503646887) (lf 15503646887)) (node (lf 5973352521) (lf 123156845821996) (lf 5973352521) (lf 5973352521)) (node (lf 16577781927) (lf 16846274670) (lf 16577781927) (lf 16577781927))) (node (node (lf 80396297311661228071944203) (lf 107214463729688) (lf 129755526299716) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 810743593928343576) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 1008906378532208694) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913395) (lf 972885282054144068) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 810743593928343587) (lf 7674728341350577111096) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 7895981168451274506268) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778333) (lf 16845438984) (lf 778333) (lf 778333)) (node (lf 17249050849) (lf 140746616209416) (lf 17249050849) (lf 17249050849))) (node (node (lf 237595) (lf 123156241842252) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 9297969747952281223198) (lf 16980091061) (lf 16980091061)) (node (lf 141302345474265) (lf 1130511268139532302) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375413) (lf 8707836057283482812428) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 9076734915458884042774) (lf 4630585349)) (node (lf 15637880969) (lf 954868683783176256) (lf 15637880969) (lf 15637880969)) (node (lf 5302214667) (lf 11677564974) (lf 5302214667) (lf 5302214667)) (node (lf 15772246187) (lf 1130531060825522212) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743115) (lf 774708756574732316) (lf 129757942218856) (lf 95117487743115)) (node (lf 3557187603) (lf 100060658843672) (lf 3557187603) (lf 3557187603)) (node (lf 134704738771093) (lf 1008911876090347584) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461525) (lf 1130534362313244752) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516339626117) (lf 819754099167117364) (lf 8560262135479863541828) (lf 99516339626117)) (node (lf 35737953558581) (lf 98966515908636) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 1062934733338279944) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 7969930263337716285448) (lf 3482023) (lf 3482023))) (node (node (lf 990895282651873428) (lf 15033720928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 10603823134) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 747682760227078164) (lf 1876131) (lf 1876131)) (node (lf 3473729) (lf 134149948997646) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 134151425392676) (lf 13221798021)) (node (lf 26941055131685) (lf 16912613500) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465167) (lf 100067638165556) (lf 5436465167) (lf 5436465167)) (node (lf 139104127639725) (lf 1044926383417786406) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603750407) (lf 878296495940796446) (lf 8560118002699601379364) (lf 25840603750407)) (node (lf 64324987412501) (lf 116553870311448) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003799) (lf 16912449608) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805995245751) (lf 1071986464089030764) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832447049751) (lf 864791194952532022) (lf 9003056061838852423768) (lf 47832447049751)) (node (lf 1548467) (lf 1008892084881047580) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 747682759690207244) (lf 16980386013) (lf 16980386013)) (node (lf 3424537) (lf 9002650696090946486284) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 1179672) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 95669054717996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 1130493676490096662) (lf 7852630117) (lf 7852630117)) (node (lf 3490125) (lf 9445804900524521013262) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10134610055) (lf 94568939913260) (lf 15570108464) (lf 10134610055)) (node (lf 846771849111306380) (lf 819741997224149016) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206673) (lf 116560312827956) (lf 15101206673) (lf 15101206673)) (node (lf 16040960233) (lf 130852286480432) (lf 16040960233) (lf 16040960233))) (node (node (lf 783713206178758790) (lf 864785697394393132) (lf 9445804913718660546598) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 6346391615862070296604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 1135030259721961550) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224719069) (lf 7674512142180183867400) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 31337759301653) (lf 12886237248) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 94568603549726) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 1071941932861472780) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 140746884644876) (lf 3309861) (lf 3309861))) (node (node (lf 11611185285) (lf 86871082860574) (lf 11611185285) (lf 11611185285)) (node (lf 11953940565911115702276) (lf 105564659515436) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1892455) (lf 16845684774) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 7969741118750436147220) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3260771) (lf 8560027923010472411158) (lf 1335431)) (node (lf 127005338427527) (lf 98965710798900) (lf 127005338427527) (lf 127005338427527)) (node (lf 5973286921) (lf 98967723868206) (lf 5973286921) (lf 5973286921)) (node (lf 1621353597059760200) (lf 17181139072) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11476787339) (lf 107215269134360) (lf 140750642741316) (lf 11476787339)) (node (lf 1071961176664260774) (lf 95662746484760) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 116560447045686) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 1130533261996294212) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 878307492130979886) (lf 9445669815625443835960) (lf 1220629)) (node (lf 105015777091735) (lf 6641611578635998052380) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955020955674) (lf 1130494775062216712) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304157438144) (lf 1071931485487235080) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1302683) (lf 1597516) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 100066161770526) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 1044920335231418382) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359031) (lf 7969669057857863204878) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 9076843001849941131286) (lf 2483200005)) (node (lf 127555698213000) (lf 117657408553032) (lf 127555698213000) (lf 127555698213000)) (node (lf 42336231399437) (lf 11677581358) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478765) (lf 1130534359360454692) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95118293082253) (lf 810733698323603484) (lf 135255768875116) (lf 95118293082253)) (node (lf 12148170899) (lf 12214255640) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 117660629778496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980596) (lf 1130538760359821392) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 954848892909928580) (lf 107214463893556) (lf 9076770969544670511172) (lf 954848892909928580)) (node (lf 106115288719541) (lf 864776895462899740) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 1130537656016338952) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 8560262102494514708488) (lf 3211529) (lf 3211529))) (node (node (lf 10551816850382935736334) (lf 16913031292) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 116558836432926) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 1130511268542185492) (lf 1892515) (lf 1892515)) (node (lf 3195205) (lf 6789140487533087719438) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 3441021) (lf 101166210285606) (lf 1543577607)) (node (lf 33538393350181) (lf 819740897712504856) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449862223) (lf 98961147363380) (lf 7449862223) (lf 7449862223)) (node (lf 139104127590573) (lf 1071947981182058534) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 87420906365067) (lf 89620801486878) (lf 8781623046772594769956) (lf 87420906365067)) (node (lf 64324987297813) (lf 116553870327832) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 14227767372) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928128694) (lf 1130537662861443182) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118209782145171) (lf 12214255651) (lf 9445795934007196483672) (lf 118209782145171)) (node (lf 1564851) (lf 8265105201110486532124) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 1130504670935449612) (lf 16980353181) (lf 16980353181)) (node (lf 3473693) (lf 6124985642184786214924) (lf 3473693) (lf 3473693))) (node (node (lf 1351843) (lf 810733704497758236) (lf 1351843) (lf 1351843)) (node (lf 140750441906360) (lf 7822230229749414133804) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564517) (lf 882790749182656534) (lf 7852564517) (lf 7852564517)) (node (lf 3457359) (lf 90169885884436) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 13087408204) (lf 16509747248) (lf 1122313)) (node (lf 8707709974640019669132) (lf 963857187447488536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933395) (lf 123157382692916) (lf 5704933395) (lf 5704933395)) (node (lf 16040927441) (lf 140746078683163) (lf 16040927441) (lf 16040927441))) (node (node (lf 114908697043081) (lf 94568939356204) (lf 1044942872669356080) (lf 114908697043081)) (node (lf 9002857885867424645268) (lf 711654507863588892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106505241) (lf 138552693194836) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513900345000124) (lf 7969669054559328321544) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 48932092846103) (lf 10939367496) (lf 48932092846103) (lf 48932092846103)) (node (lf 4094074925) (lf 783713201815928862) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 1107970729880502284) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 8707601870102859120652) (lf 3227943) (lf 3227943))) (node (node (lf 99517413499013) (lf 783720902826508332) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276495052932) (lf 11543314476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 16845832248) (lf 7047274535) (lf 7047274535)) (node (lf 3277145) (lf 7969822183543728963604) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597579) (lf 3211625) (lf 7969822184643240591382) (lf 1597579)) (node (lf 11208532105) (lf 1135006071808557108) (lf 11208532105) (lf 11208532105)) (node (lf 44535120437257) (lf 8264961095818015064110) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908967) (lf 90170355744804) (lf 1908967) (lf 1908967))) (node (node (lf 1155085) (lf 116559171977240) (lf 130855843250256) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1135002771930857496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400518164) (lf 138550679928886) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056519836713138) (lf 1130538759554515012) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004497941) (lf 107214061273134) (lf 9445705844422462865464) (lf 29139004497941)) (node (lf 135801968320663) (lf 7895990175650529263644) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 1130504670667014152) (lf 2056413) (lf 2056413)) (node (lf 3219847) (lf 9076626821371245559816) (lf 3219847) (lf 3219847))) (node (node (lf 10478020865789331144716) (lf 1597518) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 532543) (lf 105563719991326) (lf 532543) (lf 532543)) (node (lf 1153045214430691536) (lf 1071941932995690510) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3391803) (lf 9529851918) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3277173) (lf 11006246948) (lf 10000343173)) (node (lf 11745468587) (lf 116557896908876) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 117659421818926) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930162339885) (lf 91269867372582) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 774698310208405636) (lf 89620667269148) (lf 135256305746036) (lf 774698310208405636)) (node (lf 16308920467) (lf 963875879145439256) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834291348) (lf 117653516173384) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041811574325428) (lf 1130534362850115672) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1237015) (lf 98966985883700) (lf 8560262142076933308496) (lf 1237015)) (node (lf 105565532897460) (lf 85767007830044) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321693) (lf 698139315498287116) (lf 6510321693) (lf 6510321693)) (node (lf 3457291) (lf 9076842994153359736840) (lf 3457291) (lf 3457291))) (node (node (lf 86441664369572064459407374) (lf 95667175669784) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238779568176) (lf 138549069316126) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 1062934734143586324) (lf 1990851) (lf 1990851)) (node (lf 3162439) (lf 9445480641351349747726) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617368583) (lf 3359103) (lf 129753513033766) (lf 2617368583)) (node (lf 59926403915789) (lf 85767141687320) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 954862082686812212) (lf 1712209) (lf 1712209)) (node (lf 7449960495) (lf 107762541953072) (lf 7449960495) (lf 7449960495))) (node (node (lf 96217938927759) (lf 13087522846) (lf 7969822193439333613606) (lf 96217938927759)) (node (lf 134702322573461) (lf 1008922871206674456) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164759) (lf 15033172044) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 76974940848136) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145159) (lf 107215269199936) (lf 9445831962804215513176) (lf 118209782145159)) (node (lf 1466539) (lf 138548935098396) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 1130517865075179532) (lf 794719) (lf 794719)) (node (lf 3408159) (lf 9395634188) (lf 3408159) (lf 3408159))) (node (node (lf 1351717) (lf 85771571281948) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 7084369473998944649260) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1044920335768289302) (lf 15638241445) (lf 15638241445)) (node (lf 3244369) (lf 107762072190996) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205143286557491204) (lf 1335440) (lf 118759604551736) (lf 9740205143286557491204)) (node (lf 61026184060971) (lf 810742494416699416) (lf 61026184060971) (lf 61026184060971)) (node (lf 14430150867) (lf 105565330604086) (lf 14430150867) (lf 14430150867)) (node (lf 17248919761) (lf 1130517868027969592) (lf 17248919761) (lf 17248919761))) (node (node (lf 114358941237384) (lf 107213927071788) (lf 1062968266563715120) (lf 114358941237384)) (node (lf 31339772698647) (lf 8264852999531353325596) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287234073) (lf 137998641618964) (lf 53332287234073) (lf 53332287234073)) (node (lf 1720445434319323198) (lf 101164197019656) (lf 1720445434319323198) (lf 1720445434319323198))) (node (node (lf 48932092846089) (lf 117660831105096) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107757) (lf 9297942726354516951070) (lf 8389107757) (lf 8389107757)) (node (lf 12987084341976450695256) (lf 10403037198) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3359023) (lf 7231952416195958210572) (lf 3359023) (lf 3359023))) (node (node (lf 10846928735012479320070) (lf 94567664304172) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1468229559387799624) (lf 1135001672419475500) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 974951) (lf 16846028880) (lf 974951) (lf 974951)) (node (lf 3473755) (lf 8781623037976501747732) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p35536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b861ec92e0a5db137418e8164a5d70ba425786ba8107074404152e98c461912973c4c10dad4b9613d80e8a5c70c3495992d5258b4b143e252e180920fd296fc05b25914b7642788150b4949ae25982e90d75020e300926a810302040008082a5b700bc1f652d787b24b5a96cc7530ebd4956123836a8f6f49543db52d7809a0fda96ac1d10c060812969c3bd055149760e8817305fe497404052d1895a48ca967c28104054b3613d80eea5971f149628202a59317fc2628402904f209c3bd52c7a3ba1f02962c8030ef14b0e2e38618a583182c36d92bf8b7219b226dc4db09ae14d295ec6192577490440e44e98506080a249c5d509260fb2273c4e70a4613a295cc6950bce170a24ac49507d94ade2f384ab2485463e1ec918ea56b0c343a448278f4e209c30a52b38bfe134420152b1a53a016c957c82500fe0ca6401873a864f0c9c1ab8328a55b00f40789286a473073c91c474983a21d223a2c8430e894aae006800902c14aa600481628e9317dc031820485ef20d43a442f385ee0d3c17952a78322157c1d586ff22fe06ea785c54d0ade165a5eec37506de0dc45ee416982d23f740bd907e82d305e40bf8fe282cb05a400a81648d7f3ba478582d71df51ae635f85ab0d714a96387859aa547098c950c8590efb20e43be529f835a042c8c9529d8bea186294dc4a70a694a6634a86b6a52f1a542f386b683930d4c1a6857103914a561d98320a527042c0b152918f4e209a0f3c1cf0066097c0f3528f821604ea946c13305e14a2e04880e8a51302440725287812202fa36cc6dd0e2d1b5e36b85b30db146a60cb91a90a6949fe095927e8437183c10d5285875e47b22cfc35106b20f4a2cec59f0a3216723d2c86b06961ed43d2528386224a06432879b90961e6a93fc555035d49f636a86d3063e138a93dc31d09c506c60ca81b0a4f315c42cb5277812202f293ac19b032a02f2939c4810d3d20f6427883ca4e30244073526f83b60904012524b80b6492a936d179026949ae1808204a4d30ebc1e65267802e170a932c6030801498e0338402907f20d441f5261856a0daa92fc1d90c1a170a92ec20524b703b439a52598226135c245525780fa1dae3b59255909e1cda410c8210f0f210c3c352538c2e080c928c0ed1039493e4268782a49b49043ed524b8802492603e87bf8f7e213439a5247802a006c0735245847e0a52743ce8705a237123f6c84b0fd9490e1ec804307ed214e1cd83c08e57214c39588070afd3d66019803b1eb1490642687bea47f073c0f3523d80d6022234bc6df0d2d48ee2e5841d07d51a5e34b8534a4730b442e6803703d148de2e584210c3148d635986f6a467042c09b40c5885a14ec22240c18182002c0625227a44e15fa918c191074605140dd522f83220e9c06981bca41f0e6c907522d8d5e1aa42e1522b86fe190437452298b02489e1e286f9901a203c3d841c7832e071a1ebc4d30e5a1d8209ec6dd0dee1be434a85e10b8504e609c800d02790f561eb834d07a91c7e02683f28e3b001c38f871ca44b18ac2195223812a02fa910c581243f1c0490ec85f10091d3e425874ea43717741f852198be2186a90bc5cd03cd48562578506a4270af41b55211856a0c8a907c375078948360858166a4170f640eb804f004948262f183f0a40f480430c5205847e09ba417c84d105d480e6d08d9f0a6948068fe881ea3ff17ac02783f48f77200c3dd51fd909e1daa8fdc10d06d547e6085877180960bac09d47298e521dc204ec19b01391fde41a87f6a3ef026407351f183de00923aed1f10eb9219e32d829a8ec71cbc3b147d790ce1f5a8fac1d9043547ce0858160a2d715448b551f190c220128f7c131025600928f6c23f053547ae8ec8580a3d30e1c1e951e78f721d0e4218742a3cb0e241e951d7832a475a3e9c8610fa520ae421882aa3c71a5435a51e18a9e0e3c8efc6dd0df1477642787b68fe321843f851db8ea6201a397c72f0fad47668c288068feb203c3fa472d8e5a1fca8e5c1952395475e1c381b0a3ab1eec401876ea3a70e148da51cb8aae472a8e8c619239f1edc427881ea39b065c0cd80e6a3970e540d851c98f26212c42b51c7847e0a5a8e2c5a70da9470e398885aa383027c31991b4a37f182c36a51bd90be21428ddc385079946e6195835f053d46de0ed81dd06d546d611f8274a3670d4414b51b180de039a8d7d197078546b63d5875390aa1d4a8d5c1ed071609ba8d4c113038d1e4642a8790a34f0f6c1ee8534a34b11d424d51a388ea134a8d0c2dd2339467e15a919d847e0e2c1b5519b831e152c0d15199822e06128cbd1850f55465651a80d313dd464e0d881ad071a04ea8c8c54b0dcd463e2f383f690271da4076c84d0ee503ae075801301d91ece43583c10e671ccc3d9471b8e36204c2d248679072219a8c6cc87065e31723bfc8610efd462e0858024a313065c0e4518788fe12e28c2c85510a5460e3d4918190c21d728bfc8690ecb203c3b2485f90c2217a8bec09f04e945ee1e6834f064545e619e917787060f328bac23f22e70e2c13851718b4a20744268812a2df0f148b6c85f10c21ea28b5c391036145a62ae856117651cc639887588793280c0538a40835f06540d743c787920d041e35167831e14fc1b981a28b0b06442b0839d0375160e2c2850f0b05459631883650a69) (ReplayFast.packedGroup 6 0x4342641d04925612b1e2fa84010b964af2425c81d2539205e31288008e8b3e6c40b8227208a212c3a28ac7190504b60968114990b00d494f4c8380c2113c80b4ac7a08a113c6418ac6974f17541f64b9397262e9c0a28c84972705240a38b92990732fc0a4814719064cdc5d14817902e3e6a91ad31b258a100a8c9c1490805205e3a28816a08f48d430b4817a08a113c93e4721869a0caa06ac72101a91d168c9822f208241144259193208e205c801822f0e8a4adc96b82f320823f5c827816f25f94cee1c381aea46b17141fa5017a46a405a99cd2bb0c354cde1da81c2a653025405e4c33856e045260dcc33029e306a3a2c40720851c863a287208c3b1f7c3dc461b8c3a168430d53178ae207128c7c1030062023438e44b38966463a988ccc9029e321a823d04720894c0602192e38bba0fd2969c44f148946e61d991b8a19f0d7c1954fb787d61684200484ba08a433c7db8087146a01ac7db8043001a4114425816302ce0ed49949188a09349448264fb7a0923edc11790409f6f41248c98fb7208a433e2278f9aa19702549124fb7a4fa088c7db90cf00c217d42009241103a185c82685c507ea432a8c9d19320894b2e2e48614a57317d420052b180be4c5a926c5f7040541362e5861688d717d4200924d08d5412603590452092022440bc227208a3e6c81f80fd207a018422782810c064ac410184070eee410c3c388332656412c40b92d3209a19d4829425184a20b1c39f52b1844e49f294fc43d247541268c98f9b089e4122869c411080e434a93ecf9b207a40fc030860305021dee3bd9264a46f178c1fa50499f36412403092358bea1004920881d0c35485e1d98322a32710448245047881e411a8b2c0ad0049434699b860305021dea7dcc71507a921861da88558ae24622427c551071a06c2426c55103591f1e227844d1f711dee3e3877b0405212e207840721a1122e8d3848a908b183c93e484388324ac241cc195253d20d60ca9192903717dc91b48198bf64b2a40bc5fb2621203e3709164901b1054948480380b24b3a400c3d925711ffe03392e28ffb019c98047fb839e485a3dac6dd2469031623180c48347063c0d141b7832206da0dec191037907960e781e483d7073c0f541e3839e078a0f4c1cf03d106960c781a4834f063c0d3419f831e067a0d0c18f034106fe0c881be837706440dd41b9832206e20ffc1d103fd080e0e882028403074410041098f6a04223b3c7b50ecd1d6e3da875a8f9f203c40647a7901e1f3a159c7a705651c9e3d387268f1b200c3c6472590061c923e2c8030f89023e41c808e8f9b20e43e6479390961e4a3d0c8550f411cfe42a873e8f9721543e547a390c21e8a3cbc8610f2d1e2e41a878a8e4720d439147f9906a21123efc8430fbd1d0642787408f3f21343cf4719909a1c622d2c81b0b491f9e40c85a48fcb205c2d245179002145a3f1c7fd0a2d1f863ff85168f471fe428b47a18ff6145a23ec7e708f91e7e3f0847c8f1b1f9423e478b8fc611f21a5c7a306951d1e3d0834a8e7f1e7c1a542b38f1a0aca391c78b056504263a38108811f1cfc04740078e46001a390c721000d1c6638c80068e4b1c9400347278e4e001a99bc60300ce113c20052f7832a4bda982c06126094cd62a892789e17141478552d580ce4b5296fc41725bd49ce36f927283cf174c0f3525987ba4962932c06724c93d6601b8f58a44b0f6c912522f8ad648ba38fc3d90e3d4cce1d791baa4130f64904521b87b2486a8b5c19522d504560cc81148d3f1b7c34f424b83b6092a219c3db086506ae0ca81aa835b06540d641b3832a06ca0fdc1d703f50fce1ec83f28c631b8431846f78dba1bda37ac6dd0de91bce36e86f28583077416041c5832e07120e5c1970395070e0cb81c28df71b7437d5191870246421fac3d907e90fc61ec83f0a3ff0f648ff4fb580c2019c7da533186be0d6419143ff8bea4af41ff532f88fe13828e7c421239d4cb62d1866684f3155409d42058bee0744993820484e709cc1a88278a657178c97053298ae2142a8cfc3b3233d1d663ac834b101e1e8a98fc2c302751dee3d3877aa4a7146c270523783a20a0c92951cf807248dc8e7931ea64f494430c5325801603a2991c5cb25394c8640387eb90aa1faa98fc5cb09294a6e8d683be89171a5c29a8113091512c6258929aa63b172430c531b83a20812977c1d10bee4bba965c1d1260a0a24965421b80e6076418f821aa633131c20144e983a213a23f9c5170fe6212c3fe53178bee4b3a98ac0950a694c4e2e585f10c2d4a462e4929ca4d71a542f3926a8e7b1cf49488616a4434a4439e473b8e760a9440187889093129429a48158abe48823a5c4f915c100162fc86230d9a2104424884f0f4e20543a585a5000a0542988c45b261f188c3334829909e20a2419c84310654ba612e85d108824ba2986c77305494c2e077930984f60a92927c1d1249d20de333877b0f4e20da96bc5dd095a4b5a3cec8610f3a0d2a983c38b05e94b3e0e892cea60b17ec22d8400a6070e3c176530185fe4b5297fc03f011112fe257850c897712ec28d84bea5fb0b544e052fb870a09ba1fbc3d907ed211e42386cca5f310043e1c0d50e8a1f0a97bc5550359493e10182a90ee7493c3b952f586a20a52979c5ab0da54bc61d68321069e0f32977c2ff0409)) (q (ReplayFast.packedGroup 6 0x66c47488e70049529612d8d4aa947066c0cc920b1ab217c4205821f0c2e340c412802f2747016c9d154a1833606649058d590082012c6818d3f084a185c4128329010205e410e8d548f6b154c1c787b4a93f029c0d2549d89f228e2a4dc4630a76029c0d293c728815266386853d235e1ba2a4bc20b0c215256370862b0a69524e0ed81d9052952462aa8099012214d41aa81b0a91f14fc9f4548da3960114a30548b82aa056c01254898abe063c29f87a0a90f091414d54418a765102a42c6510c96170aa41c6ab0d62170aa40c3b50ae605740e3547f8b66169c35d547d876a05640e1547ba3b61602a3cc1bd28ef1d742bf5475a24e103479854738b6616d42db86bb24fe0092a38c207053151be3138432a8db021407f546b872a1bdaa34c47509e2126aa22c557288951862ab9460a82f0dc41509468a7ef0d441a68209282d0a762f481fa85330a741ac8298a45714ec9fb922aa8d308f413154678c66477aa32c0250b7a10ca9bcc54126f1518e1d9820726634cc414b5461872a06baa2ac54f28a9517e1d78296a8bb1c141ea545b890e0452a2cc38923bd1c4e1c4871307a5219e2b683ab0d96219aa1dd43b10ad515e1d5856d0e01500608b9400a88f0df49e986a50eb62174a2354558e26477aa29c24f05b1514618c807323e50f461c183d090cf053c381917f037d1e060638866851b0a343b2878085970b2c0d353cb8a9a4f2aa27c117035551361038296a8971c441ea54498bd2179437d54478c82151c3755445872a477aa21c547245551062168446a87f15bc2cd543d895e1422a1dc7ed093550e635c915ea86f194c32685c2a86b0e7c37f543386f61a94373541587265052a18c0b5015e0092a17c1ed046150b615a82f0a857178c1fb54298d82509e09f8326a84b08341905423878250868cb86e8a5034a0437f4443885a110aa0fc37b23921b9aa0ac54f282950762f383f4a83715440d7541187225042a0cc4830229505e06e8294a82b1c3c9fc54138e1e4ffaa08c5512781503e2b580d3037d50361c0854b0c661ba2a05c6ed04e150260f682eea80f0e149ee540588fe138aa01c0b72395500635082f0a7ff11bc2ce53fd885a11729fdc11705e54fe632a91dea7ef216c3e7857aa7eb0a0418747638ec611729f9c38927b94f461db93d0a7e30eac37f93efa2fe06f29f6c569085a1f5a9f5c6650e014fa608f81a2a393472416d53e7867a0f523ebc7010fae11729f2c2f527c70d7c13853e186b209c29efc133035d4f761d783d2a7b70ebc14d53d98aa24cea9ebc6cb0dfd4f56156879c859b0b3413253cb8ade4f2a9e9c3770a82029c09381a6a7a3037c42a53cf8a9a16629e6d3c7034d4f2e2828598a793037c14d53c78f9a1d5a3fac7f510d11e9e3d3885aa78b10cc29a53c38c8248ac05388590f9a111a9e0c0b703614efe3a9874ca77b0cec1e65177875a0cdc8bb53bb86760f529dcc4af0d714d1609f86c106491d1e1038294892715448eb442f8aa206c2184c5d926c10c1608580452689095e01d937523aa124a047c1cf0e6e1cd48fe80ed248248fc96a84010806095c1278309060a05343a3871d085e023a8c5c06f23154ede3018202a76b495c9b0531980e24c623b8c4af0ee14ece016925727394ec62b981c6a75f17dc9d6c5cd0c2d2e9e24b8ba6a46b130417c92348fc3477402c81d1005e172c38e83ed07d610bc2a0845d0e5e1f829d5c5eb25c14ea63ce878f05b54e9e2fb8618a74b0e1c1e641e385a2078a9d1c32900f94c7e2ec931ea74315cc8c4469986d60b0634c82c0a73f01241f9539d8b9a4d829c4c5eb27114e6e3de8080a73301f43dec3290f794e5e2fa8419005a17349c3424b84960daa316c62d04954e56017807ea72716e42d486baa72317342f8920726c14e3e014938d80aa01f29c5c10b05ca04ea9c4c04f07ed4e1e39e807ca4330ca44129218a70b172c9be5383895a1c7a95ec5f1089a4af29c0c5d9247e0934943537f8bba4b82259c04d09654df61f683eb26f7150423a9379888e1f343f044e98bfa13a29bac2d326e94dde2ec83eaa6eb175c0f453738bf600a4226924aa6e30ad4192536f80fa496c101536d81e24a2a9b5d32501114da62088616a57b4af420051d1a3a20faa9b3c06901e20244972536580d24d8e0788088a6c300cc12c923ea6bf00e416881e880c7018c17f931aa6bb1fb43f153558076102c9aa81e890430a94410861aa6b714642725359871646d29abc3af22f14d568fe881f25391ef6412861a88d7113c23547298076176424a82d10f7a1ca40f4535380be0a042fb924ea6a3118c4e5534f808209ca4f7ca37138e051c4f7534d870a0f349a5c35904e94d2691c93478b9a481a9a2c4af02754d0e12692aca63f00ec1f681e9091a4c7a641c5f719054d063cc83108ef7180c0338283089a1dea972c60300ce03b49728202a08f17d42088401248220748235319852618348fa4849876a0c92254c4a9109149f62e591d1190918a6032931884cf0dac133862924f94cfe1d683ce9f6f00d421e8fb6a67b1df43a353378afe1e844034fb788d21f743ed91dd24823eda3e1c061260a0a143e152fd856a0bb2977c2470b854a7e3658c90a4fb024c12551e787620f4a868c5d1011a00d412e80ab23ce0faa824c54f0de5405e1a881b09f37018c9774cbf80be) (q (ReplayFast.packedGroup 6 0x4112474c29301dd20b622090d08f1320b43dd83ea8c8b0d94322827b0fb20d4c13a8789004e23a46d78d03008601046ac8e6d1a9617446d54db5a3fa1e126d7c25d054a1e1441491fd25d2079c6d7804f008634426d7cd210082389a474cd6f1a6609740218e990882021c4fe478986ca0d6c322829704f61f6401387891cda23a42e98daba47e20863b6878705491e261b2835b0c8a0a5c3ec804b03360664905827b004e065c02d88211b5636bc12e82a50f0a1e24414832925d201e46da816d02f2375c73c8dcd86324aaa6d7c40d1ab136ae0cd8199241601f439c8787054a09746ac85d1294608846b2482184f635bc74c825d04423b1c212882091d3009c7368d4b1c6a0a943c2878910520ca49748e27009a36ac474805b00f123a60cc819702f205b47118dcd06320582322c8e90c8a37a2407c56128f11a36910807c8c8b19144748e0d1cda079c3b687871b5e066c0cb80ef1afd191632287d911d2383473685210a5214cc297880f004e352c68185d3247e1da4076868d1a9e36fe02c84e88d1b188c6a585d3004e48fc8fe881f0ed2073c00780111b7e359430485fb0e361a3431085c29b7f17c420c86168c8b19146a34bc78336065c6df46458fb2010c1a9836504ea23a470686231cda066c0cb8bc70ba6079c3b6882b0f0e4ba432292cd1b5e36fc6c64daf850a0a925e3c0430336065c7138441178e0a1404380e51b0534be08c8724925b03bc90148e99c1a1f641a9836504ea012c020819b0332482c01381f311d209744968d211b6a34bc7228d6b850617f402c82a50ee6080a697c19b0332482c10e82211cf23a4c0bc85f108324b0c9108080925b09740ca84410ba24ba45e38b0b17aa20b414187bb07d60fbc0938daf1a1608842128dbc91d3188c020819b0332482c6ac8d030ba223a46a782211aca17c4a5048e98336065c14185fd00b2080c3bb88330cce03bc22d8d3c8fb30d4c1b2827503320d6c0cd87d9125a075c0ef920b11d200947188d2f04ba52ac6b78d591a9e52a414b82831aca08b4681840d123534be1b2819506b635ac7678e951a5e0a5c7298283123e029c45a4d2f8bf600d410f82211a5e3b0c2068ed380b652ea718ce0906a60d9413a819b033224b40eb802511d2077c3ec835b29560a5c769492d8fb20d4c1b2827503320d6c0cd892d1cda38c414b81d912120092718ce6d0332066ca53936f1da63b3c71882831ca60764a5980249da7529c0cd819701de06640cd8e1f03b200941ec8ed2a6df529c0cd81971ade0a140778d3c9cdb39b4a528d6a9cdb096412e8e309c3f387c14282811cad387e29985290a4214bc6c38d9b8506480a642c19b032e03ba496c35306ca09d4736892d1aa11f661a9836504ea1f647368d5111d224b670f825f0332066ca5a8441190a397a474cd511cda06640cd81d72416009472f844112f2102c2068e69045a34623ecc8e906a60d9413a94b10332066c3ec825b04ba352c0eb920b004a356449692cd1aba2e9e2038978925b09740cd819904b6352c9058d591a9e0d941ad8ba7052a34f449682810c82247a5d3c0670c062e9c681802f081a2332496cd4f06ca0d4c1ad8521052a34f4140867923be24b2466c19b032e03bc13d936e8fb30d4c1b28275296223a46cd88cd296a4b3422f80c70cb606641ad819b032e3aa4a5f81d7004a16b447f88cf03f615ac216917908ba23c43ec839d0ece06f2a5fc677046952f61ce83c2a96b06640cd88f711f20092966d2cd087e10ec6ac52cd9aba11047454ea98332066c5d392cd004a23fc47c8ea911e94b3647e88f711e63aa62308dfc919b0d940cc835b0336065c14a94a71da6009447e88cd1d5223da769c19711fe23e44678ea981a636342208d3c9b37066c0cc8c8587b200942d783f4974f03d48e648e986a60d9413a94b10332066c47480250b5e2e9c1fa8e94974f394c0eb8e311ad60c243b480ed0336065c3018067174d23a61a9836504ea52c47298d6b0cb6066c0cb83d91d2a00d4301806711d238c412c85d9247e32143b448e99ca6019c30183d91d2a00d42d6819b032e07ec4748ec3045a34bc206807d0e6a32160768ba7a59e080c9668d9a91d3394c033860307b23a5401a8365031a06541ad840b0b962e9c75487bb0f8a0fb41f58c850802100c2a0843708ea158c3d087d508ba031c1408295116a029c4744ea980ce180c0cd81970ef22094958820326d2366c13d8ea91b7f03d40724ba787b23a5420586131ca6019c01a8d2f046e0b94173807d1b7e3b4c39b91dd174d52c60cc819b03b200941ec94b11ad63a5401a94b51c62087c1108d2f1d86109402d85f52977172c9c354b584b252cea5a8ec307b23a542ec8035044e34bc20694b2a96b0f6474a840b11e952c61ec94ab04b6174c47c94b11ab200eca5a8d65297317d420594b7a40e1feaa5ac3d904b623e4a588d59087619dc6ae54b187b200cc220843f1d1652c433b8e92a967016c9da54b184b6174c2fa94af8ff652b68fe881f0c2952ae1ec94ab04ba23e42208e27043e08846908e93083223d2a55c199032a35646a585d1043a087c1108d551a063594017842500b617d430b881f104a477419483ed00fe12340bc81371a7d52a66b78d6b0b8e0d4c1b282751aa206641ad819b1a9e0a5c14194a704b6352c9058d5900ce102c40d54a78332) (ReplayFast.packedGroup 6 0x353c69e844f0502248a08ecdfd00f6351c0cd819903ae0104012920b1bf202ae21e8ba680f737c41b2835b0336065ca5480ab0e723ab403d82971c9203bc14180fb1b22116c507407ba95202ac692805b08d237c46ae88e900f606640cd81d9023a411412c82251cfa078c1f4802507b23a2c20693a287d3016c1f4804d081a3a2a0f1ce7d1b7252c403cc07903c50fa612c807d276a1cdc2ec91fd1d16078ca59411d9be252a4474822100f502ae08e8469015637c447494a900f602a41f484610e761d0421e873d0fbd1d06226866f1d311cee055811d08d20fa42308df1295223a403d80a90332066c905866f0fbe14cc29485210a5e066c0cb805b089a113c71a920304b203bc03e827b0e7511a60cc819b1db2482ca5243e9823a0fa42098df1295202a4474807b249617eca5a43e99be223a4a54807b015610f41f4811d082624b405443e9823a37c4a5488e900f602a41b2819906a6066c905826f033606649058413180a0964466411d815637c447494a900f602a41b2819906a6066c681843d1a420f64905826f1a2219bc12c8d33089a23f4012804d12ea342a055c0a91be223a4a54807b0332066c08e8d03167e34449058d210cde0fa2001c407006a11a47db87dd00061d0405543e9880e00d40cd81971a6611342fd87c307d2341c3ee87db01de4774417827b265a0faa59fc35306ca077c137811d1a0637c412c80a911d252a403d866f1a6611345fc497586a60d940ef826f1a0637c412c803311d252a403d80a906b6066c0cb81170e7234cc22689ff2972375c07d47399be202a447494a90cde01ea08ec4131be252a4474807b023a1ce23efc44d1add1ce602d8199033625d46a5920b294a356403e87370e7247743ef83eb07d216846b7924b0e7b113c39e8d3c92eb016c054802d00fa1ce43ef83e9296924b633793731d31047608e892d06a60d940ef826f17e124b66f894a911d201ec054892d119b4dcc466492d80b652a408e80291be223a403d80a900fa4dcc39b87410c8a0884337853306ca14a41ad85210a5e066c0cb829712590fa62268468823b047439b8df104b252a405488e900f6016c9b983e9119b19bc71a43e9a6e647740148533033214a4290852f0336482c3378e9907d61684925844f240623341108e56823b016c050c02900f901ee0cc8195033635946958ea50052104c02d930b00f6096471681d724163a4c59f897512f20284012804b1b7a047439b807c823b477438e811d07d101ee6b28d2b1d4a4c2c02d8413005206640ca819b297638b40eb920b1d262cfc5f88979004a012c0fb8dbd18ae047c093807b29831edc1f454bba616016c20980290336065c9b9807d276a3b1c39b85a10e8219146cb88cd01de0a4c727530b80b6104c01481990336065c21e8e93241638b412c807d276a1ce42d087872496113c9858d96a973342c1128d1d03c61db43c3867b05560ef469d54b58cde35ba92dc07d24b613a2a59c04d1b7152c66dc81791cf952ae33780a8a95323a4702867d0151361e6a78e570f86361a642c29719095296014802f1ab1528e2068df8a94317ec92553a38bb24ed29cbc81309d14e1e20b840d1d1d3b6601680291a9523a60548ed90ce623a49c384111a494e1e20c88e8a59b1f646dc4ed991d2106476c8df11a0634cc68885f10b9a52b49ce4ed991d206640cd920b0832102c6904ed3a6264c146c64bd589560fc2474cd0d0336065c76c92cd005223a42fa805b21a2492c822844d089e38d46c188cd01de0a4c70d48e98052184c0cc819b032e482c7698e8b0bea492c9b9844f1d3236344748bd4a6df17d493e52cd8332066c96685f500b6482c6ac9219805e52ea76ccd0d015219cc76c92cd0052016c868807d243238d2966cd4b21a3016c9cb4ed9815219cc0cc819b241643446ac8d6f005e3b6498950d18336066490590d11d323b4e2fa8ed2a1a3066c0cc920b0be237e4769c0291da53b669d188249037019c40d47c3811a116c3e14e95a73a47f474a4e599db218343058e589db33b643078e569d9f016c2014ec380b601f274ac81f0c3539e6312925e9cdb17cc30c4e5380b638c60bf807e9baf0a5c0774dab8b621962416c70918f101e63b58078815337c40548e088fb3015c0b680788c8b023405540a986a60d9413a87d90c8a02a4686882d008637e412e8e52960f102c702482d804e340c02180411ab239b46a5882d1c623592416c5d1297102a60548d468e7b016c0cd819701de0a4c6a78603119902a632287d9004e2c1c02d80a90e32365c642827b0526393c3018203119a1dd420691fd1d26079c0278e2c8e33016c2e384190bea4e1a054c05b04ba009c046873d105a3a4c027804d1c5a36f40e781e70ed21db43b787190e860ca4054811900f120b6206882c8e7b171c20c85f50e7a4e3a5eace931c8a01642fb88cc960f097432287d9004e0d4c1b28275032a0d846d581df039e174c9b087690ede0ca46eb8e7900b64ed403c840d08263a2c758804d05ea36e416b8b0717aa028c08c87189cf319dc3224e5388822ff26ebcdd704ba0d4c1b2827517f9375e6eb804d087e174c9b0876f0652486c25586771b723a840bd8417010136ae322825d06a60d9413a8199033636ac9058e3197fa375e33b92cc9b5709741a9836504ea36ac5fe4daf8f6e01f26d5c43f0cee)))) (q (q (ReplayFast.packedGroup 6 0x93406144cd8ac617d42e5936907d610b49be430984da030a0a6ce0900f60024029830900e21ffc6c1814d1a9e00a403e8329104a48dc685414d80f60c2403887ff1c12360c400806f00a617dc0a694a5005200ac6a88d43102e35bc69f881b24ba17246aa926b1ae505362fb807b00a60024704807d0e6a0ca40768825249a05341419237209a397a0a6c07b00a617dc03e873501da4c6c920873706ca0d6c038829700de031c00480771c1206340cb8de12496100c2b184cd029a03ac080845f246e1f8474c480180f6014c7348d651c9e3b1c014925a8fff3824312807b061201bc038805300121ffc473880104f6352c03d8053061201c40378d031aca353c40b85f5249a1a540768d73103a4c72681c07b00a600a403e873501da01ec184807100a638149268dec91cf01ec1848071002e006403b8e090b86179411a47ff8c16382440b802911ce352c7278ddf0ffe3b32473c4192731205e6b28d431a9e35dc20c87fe90030c24704867300ee065c47347c3a32a082450543099c120c2403d805300121f0c20c85f5102e340c014807d24961cd41949241104a34f44008d9f246e3b4a400c05300e635ec9598da50bea38242f280190cb61894400925f1a0e4da269ec07b00e63824227845b1002376c3398de09003014c00b92b3264634f40fe8e591c123a2c7568eb50c4a20049488eb09a7b002470492370ce63a62681c5f5083238240c68d3d1a061cdc39a91dd24821004201845308b2113c91b94a5270a356240bc41900f6014c70488170052354469e8d4f103232fc6b786731ab9205e03d841900a64e62401c5cb07d51f1e30188028f8738247348d971aca01ec0048d4b0f863b1c03b867301f64b4c752430980f6014c76c8e091b0601f439a9241061217d492587c721a234aa3e3ce090ce643443e39044861301ec03b8235042201cc0298ed91c12360c03e873524821cdc8fe80171cd238b46b28d971bbe0c249da87c325663a4c2eb8ec71d9a205c7654d8380f600246a5c419081a48dc7494d2b9b064c1471a4d118bfa13a410182891b15342e7278e5726263912683c5c90d2a368a681d38f1a8d32168f586e898af361c71f4c1ba39a2f1e078807a974f49d403d4b3f8512116c60d8b76960f002401e807a916706640cd88b29413179c5ea49ed86ca0d4c0ca819b017a0304023827092eb176401d896da4ae48fa4afc195018124b62b681bc92470024077461d8c3a0faa490ca4d123f1c2c51848fd9cc23ab42748e4891e3152c1c086e891d3460c1e148e7820203aa45ac44f0a651ebe3be87ae87930f244f145338a6614a4290852f1b221134901482189ee051c6ee446b882211aa3efc19713da282451680d31afd0fa6410939c86c3104c9b940ab85064c3427440a9807617643ef830880f702ac054835306ca01ec1f4804104de19cc2348df106b6351c7068361052e089c46688b486c301046f48259178e35fc1428360916b38146a38de9272238323eec8b508161f7245ace93082a3a3a459c5ad0b5e00921f4c0a9015619f46a3819b033222cc01280a900f602ac2348df106a60d6c47386730cfe22d4111821f079e23a41f482591c5a388c71e840b077a257a474c74111e122d61b2819506b60a5c5e38e1f116a529c053891e91cf066c0cc88b3004a02a403d80ab08d237c41b2835306b609bc10f88fd11ce391433982971d322f1c14188e91b1923f63398e4f06ca0d6c14b8ec7178e0a0c6cb88e988b6248a473c36506b619cc14b8bc71c3e102c48d48b3815201ec05584691be20d941a9819506b6075c0ec826f0ce619f414b8bc71c3e529c48c88b3123a0fa4053840b1ac923365838df88fbb102475c40ab80f602ac3ee88cd044e3a92466c07b0156076408e87dd1d16172c6ae8df1043e41149b091fd103e20be20593228fbb01ec05581d9023a37c46a38227043e1f747498e2d087a00d412c85d9247e101c3efd1d507d51f76208936f1d2a389a3edd34727390fa61f48d58800710f400147419c2e0ef46fa44698bc6010c1fa4361810e27da08ec19903360f640218024815737f403d8df106ca06641ad819b015611a414a811d1a9e34f422782811242283c0438024823b0d6c1b28469052a02ac1a9811d04de37f403d8df101520d843ed8741087a1f7412c8bf08fbb386c7da8d830c06113c046828125f11f6e1ad8365052a0d840cc819b00860094479897b04b21f1e2278d8286c306640cd84070e82010c01283610cde387c473892104b21f1a3a0ce271b1a391412c873d889e0a045e4446981560d4c1b2811d04de37f403d8df10152351c0f194ab0e7a11a420884071d2511a60ca8469010e28cc4ed80a713f511a60cc819b08d2009239ec1990336010c012836108d323cc12c8de886c30d4c1b08411081e50ac7168eb9095612b412c8ecb1b7a0bd416b88ea83c70d941ad8c8481570d4c08e8dfd1be202a4294835b0a420f640558d591a9e352c20380670c0600ec3bd8d6f0cde19c46b2904d103e20748ee91fd01da490491d87fb04064994150846307a6166c4b640ab83c60d4c1b2811d04de0f640088dfd00f637c475480ab07d3096471341e386ca02a41ec8dfd1be20d6c14a81e307d2387c33784691c9e391439dc5f50e73104493e44698c060a046c6840724fa365a1f4c91f124610f42278d8c83c7) (ReplayFast.packedGroup 6 0x6ba0fcc38b03f2377e11f82709bbb19a433585c294170ebc50547c388161f0a6edc5f72585375e0ca94909ba70dd4a4c4dd187b651926dec37d293536e602c8e309b4b105c7294da388224af26cfc5d926a9365e2fa9368990710746414ac788162b1a6c8c5e707e123f62ad88fc9b1b172473644018bae10026c5c0dd28d9361e23194408fb300ac3ec4d838ada4fc26bfc37927d135ee1c59408892b00e424a419380be4b3a084c19302110ace0ea82b28e4707543914d4f86fa353a690c56d1a4134461d28d1090870e044214d7780764dda6b9c067276d35be2a194329acb0e449e04d638aaa4f7a6b0c065256535761d8885485bf116c2fd8285261d09b62f2826c85830b7c1604d59871251526aac55728d535461d5918110be15b469081bb0d8204fc2724d4f8a92527a6a5c5492536527a6a1c549078646b4a4f4d3fa3fe4cac1374d3d8362523405f4d3b835e06c404891ee9a67083403482349a5704c40d94d258ada214442e918110be1ccc0de9457050a483a690c3ab0dfd34761c0854b0ea646140d19401232134662a181210702068a68ac207252934462b293d69a0f15b48c0885f03760c0c37f4ca18e16157c2bf4c579836170c36f82b92339306e105866b238d2f560a28584978f156c29f857e96ef358c6b0853487af0f5c0dd4b0786b228de1a682709423159c0a381ba941746cc1e749ef8e2247924f3c5710e2a166a4ebc57f137f487437f48fd89de468a3a3c3b30e8d239e21685410a2d23361af834f03da09c245ac38b27c60bba421c54b034920862628f96903318cc343481789961e823f0c1ed04711f7e3658cc884db011c13681fa8fbb178473c47c3805e172c42185f50b964a74017881f103a477492083ed09e23b3a160c10d05811d0602c924c8b4347748fe931e8a5300ec2ec83ec899b01ac9064457828e05245cb44058332066c266440185ae07a20f1c5e317a9063616186b8829b4c9c1014053829a34340c6805300d22f1a029ce0900a606340f18085160e01ec200932b080a3a3c2078e8a880b10242038ea086b737e42048e0083c70634583808500f610046bf8dfd089e16820c6c0531c1214a4297818d00f601ac27181e306b6374c7328457098e28da1adc053031a01ec1ad806d06ca01a414a840503c614a4297806b09c638240cb845713de37441408d7a88af11a43ee44058a5214bc03584e3032e282c50889e7104226fa0f1c18d00f614a4297805300d6138c704866f080a0d6c036836500d20a5471f8c5703c5101603d806906b601b41b282951c3e282c50883f9141d0636583927480a7053468684051c122c1c0c6805300f64cac22b8dfd0b42113c60d8d7e8b4306640cd897b12fa009222bc41108163a2a029c0691afe10140c6845706b601b41b28069052a01ac02981970b42382420584111d1639246ed85e324864cac0e892b1095a35743ba918f1b7116860428533a32a282a22bc0691cc2362c208844f010a28d20c6cb07031a38241b2835b08d2100403d806d00d20a5429984571be114ce0348d7e88af01b44668ded050202145054405831a3812200c0f724e90c2601d85d9247d078e0338e6f032e01a40358d8b1a22374c22d82890ef22ddc3e28405028e2a5a0c6ce090cde19ec33e814d031a01ec995840103c60c247308e6f1c7e397c6c58067080e2062184c1e306ca0d6c14b807b03320d4c0cd83091c3e00f41e9822f0e82245448b80248803089c68c835306b6349469d8d331a42113420382251a3a0f3c1de8ca0861334946998d211a2a101c3bd418d9c120534686835b00da0d9403482950cf60d4c042822f079e1f7c3a08df0829b38241b2819906b6066c03b814d11ce37c40c6845703b219bc184867d102e0f64995802500e20a6c07d8401050a14cc52244579c1205343378e0911ce06342d087c31be20c2414184568f87103491b8e448b4348dc9c344579c12239c0c6830906ca0d6c14b814d00ee34f440b932b25ae01ec029840101f601bc2d087790652115c014802b1a7d168620988fc88af104c9668dda8803065c0758a0f08b614ca184c40d246e3a620c6c18d1c12239c016802f032a066c91b94a50612389a0c6c05b11ce38240ca819b0f86275c0c6923724ea03cc061824d04da01f439a92411a5625d46c693051d3106364eb87c300b637c4473814d0b4208840c6807d0e6a49042008533116a4c14756440180b601f40ca819b0fc210020c6c22103b2027c0cc819b00e200941ec8d0700b601f439a92410e6e47740c68ead1d1641142fd93770bb2492c201842d08ae4df22d0c05b00fa1cd407685a09a1700649334c578bf6180c72b47c380b601f439a80ed00f637c40a680771c1219bc69e8d0b00f6065c07d8c570f8614cc51a4d3d9c1219f40a64c5798ae387c9db4d0b80e2168670684e91bd9100639b873523fa490420085a10bf648fc71a48e79c1205344eb88e7004e19f46fe8d079c1a340e22694a093af05343378e0891cf002403d80490cfa205e20684131d1520062ec935e8fff1ffc4e0812113ad1ffe0938123137105360a684191c0913360eb804700490536702814d099a009c017802d1c1206540cd80c304da48dc71344cd8ffe027c8ee8801099a37e2400d32b1c111ffe39b8ec2899b063402d85f500fa492c39a83292482209426684028fc3)) (q (ReplayFast.packedGroup 6 0x387aa69c1d703b208ca4d9d4d31365549e01e80bcaa4b05249415523876254861c283d2aa3f03b46b9551d865e31da14ec233053a08daa8dccb9066a2baa8dcc13f0d82196c8dc419f823e067aa32c3ad06760f3a99ec3b528c9098616882c7267a0982162c377058954661d889eeaa2f081c8dc5331875615b41d782070676545c99887650e0a21a41e7834f06a20c8c93a8296a6630ecc103833b2a2e1d944348d2128ae1b0432d9330aa2f0cec1d5856d125a06ec063813f29671d1c1af8d14a33752cc3aa462d8702466a148c2910c5945ee3a887550f3a1e4ca2942c58ea21d5c3ce877d05890d2610383b122f50a76020829c858b0d241628260a5070e9436592831a21049608d81250e4d093e127834aaa2b0cc464e551384260a52a88c2bb06d5543e96c892caa1b460442f923b06be1e02a85c23f2382218c3af8780a3371d4c8c2919b05aa4642a84c3790a8a049c0d1550787320f0a8e0c3810a961d4c8c291c08f030eac3c04df1874637c28e0c84323821ba2a82c7530345540e3aa879305b154063c98760a9ff176c35b54fd84761e72a7dc3af079d4e662a583812732210a25ac3dd07b212d2a7ccc9d0d9633e2a7bd2cf29eb4b646a754f3875e27baa78c009026d53be1c7801129060bc402582eea9db0a6c14b807124e153ae0098009017d448e36b9122a9d3532c3a84d07874a341c3a854e78ada0eac0dd54e5871e1acc2a986faa9c70eac683492d875624b2977d2ef15d53ab67568cb8a9c30f0c8c192cea9bf0e0c93453fb8d424feaa6ec22d05e5536e32d80c7053153663a78760a9af01cc14c54d5a49a1c02a69c70912d5524e0ed81d9052d4fbea2b83ab0ada4fba950c0e7292509969508264a9a301a493854cf84160a62a66c6cb0e0549563709254a997217ca65865b28ad532e1d181912302217c4968307018e1e7411d829a82b305640a98024860f0e942b68d21060e06ea727c6df1c9d4976022925ca99300240745409a8123552316c0970c59531e67e94c58e1232e2a61c4870a6952ee1c6812f24b94c2e15a83b5261552e61b883c49d4b1acc75254b58ec252ce3a78184a9631a8408b94689323263c4c88024a47715b41d5918110be48eaa55c3b506454c3e1da930e9c370ad470d54a990d21c0aa53c233047201b48fa54a5807e04da766c39f0789098e7668262a94305749d1549f80de0582a4dc23d04c152662b981caa923465c1e2546da32e4642a35c3b1231151962b9815d0395515630786d4a8831cc443454339d9a09829ccc75b2731509611e8758a82f19546ef540985d251822b3d1ad07850f5e23a856707ad4efe9df818aa7d715149f554018aae518417486fa8faf15a43eb53f18a8a0dcc9f5c12103454fa6034806d05294f869f083ce85bb1b741c582dd04e2148417386fa83ef0e2c0fb930ca7c700440118136a7bf0e2c35886570de9492e360813f24954f5e38886550d0506260c48760a7830e048cd53b7846619ec1ea5243875615b49219456a64f0eac99351b3870246ca9d1c2b5064106263a78188a7332174375538f838e01bc8c4538790a2217c6885385a0aa3e7c1449072a6fb1ad4177537780d605829b9c61f0b854dbe176835f04dd4da601e8088a6bf181c36a5359801603929aac567075634440a79242a68f0e2c0fb812f05d94d160358166a65b00f41375327847e0a548e380c70cb64c744965323876245e298fc11705e94c768bf9456a61f0564a1241f98ca607e2986c0b904dd468e27891a2a617057419252f9828a0c42977cccd09fa33d2713c5551c4d4b4e09f832aa59f15b491852cd8a8e10fc37452c387320ccc1e14e6f822e39ba95ec35f05e94ace38b9078a51b0dd4373527d8db23862588c23f071e195437d82e704e119261b983711621191e94d819e8b4719242d18646a4eb1b0432d8702a4d7027c933c1ed04e549760f982eca4b7420c820825f1ec1495e2b493eaa49b387c435524b9a42490e8bf81baa47734849a281baa41f1eac1e2520383ba39f28f5c215238d46561cf91948f03515c3c0892ca3cb470c42151b3a30a1d4c2a588430dd2027c3199358a3431b84121836aa33b196c342519590a221746838e1ea31f1a846bd48b583da18cc35088b49f6f152c3744fb5a30a1ba27cbc199056e467276cc54b07023b640d14e9381c63a4a76cd1c323213b4ea0b8ecd8efa1d5a765c1f724ed3b1e35086e69d8746240488e449d7333e42788cf49d6b04a409780249d631ad41794ead993a0ccc5754ea9a35a0f12752c38d25193a86a4581c69d330d7c1a883651cc13a561af835105dd3a4e07080249d1f071c8d481669d170ae434f4905920624142e14e7d856e0092146d22f074e0a32737c6a105e939a610480e3053139960d78e59036139868db92ef06d5397e1ce83991729396602280be9caf06c40d78045250d394e0f682349c9f0ae41b5427784ee0bd216ec38b05b9392647492309c8b071c8c4806f01d138fe02483f69c7b006c0b34e358d36170a718c23f0716014c8d0826e9c5b385c8cf42dd84e20b741b5483f8d4e20fc3f24e27826606ca69dc5551a75388e1cc91ae9c3f1ccc1e14e1b876a0daa702c77d282d38060f688cd05d937d612186309ac70e346b14df1829e159c0dd4ded848a1d1a6f4cddd0d0509de1af827690930ad44244de1871a) (q (ReplayFast.packedGroup 6 0x328437c9506a33704848cd93eaac0f15c41d881c6ac0b05149188331296957fe01785d107d91dae12d876aa55f00bc2fa92af20991dce033828309d21dcc1515149abfe44e42039148abff103caff560380d20222b00c02d00f94ba602c807ca4c7180c9314789888200d43c492e8abff102489641eb807607aaafecea922cd5276a4e9434abf70e1cab849bf8abe26faa78c01529e14f861c293e0a3ab4dd48ea83eeabf30684afbd1db0af957d61c486f4a64314e42ad9469264215f2130c3b104c157ce0a283a32b3557c62a881b2a30f1534282918684ef0e2c0f68276abdf152c2bd91d9232157b69e092d90375577e6bf92d9142154961569524aa7314fc4f15535865e0f02a1dcd6f0d4a50ea1a4c33b0691531638394c488d701842354da5805a3692673c55f19cd495e1d49256880300dc200548f86f2523aa39c2bf2a714e061b280530c660d4c13a408f80ce023a90fc5a728e5439601d93809a970df46a550db86e6577a7e4c1992a6934961cd8d249f83157c90f857e9f772a2c27a8c0c8e9713fc3a5428985123eec7e482831f810a26872828921b557ae1bf86e6abd30df40d255e7872e0daa3d2c23d0f4957961a68324abc74654a214fb586ea3ed2af0c0130012030a3efc7df190d577e2b381a4a387470ca2155dd873a28428becd1d10860d7c8be55db850a24b2aecc4b31d2909261248630abaf102c78c404f809e0fca792d5c31e4948a62af92289e4b3c942058f36abab14ac28e84b8a93b527443449bf937e1602ae9c357069a0bbaae8c01b001a02faae7c4411ec957060eb95c09d970e2c1388ecb04e957362ab86fa9c4f0e7c40a4b67871a389a356cb67147104b6241812c85730ae43564e1b832e386a6a1c37d1a85572e32a94e4ab930f742df85b50daa1382ae3ceb5035d56de14195b6ab8b0dcc0d255c38832103489755c183b609c2adfc5c70c8556f609f84e6ab7718cc0294a3f8a7614e451f55b9a3fe0fc438f85e705e534f62ab91cb012234f2ad7d5af147156de2fe924eab6356c41f955b5871e5002940c33d0e2d0c4e9408312ab3314fc29d8539168d013e0279598ab670e3ca4186fa93af157c4eb55b1871a04bc02481aaa4070e3490182f105de075c75a491da70a41ac48e8467123127c610d84e093cb27c44f255a583ae56924f8c9d31a9e27c2ad7c46714812d9e27f89ce80a307cc028487590ea21be43882a110dd0ade5b38d4f15e904b615b812c9b57169c6d554778ac251dc0dc55ad8a7a14fc29d8b4a8d5b1ab493955ab8a7a14ec5215581ab0213d427f8cc89f4f41b484c905d214a3e9c641908aab5332a45f78d4f167913e64c084f91349569e06180fcab4b076411855a381860402797d13f08323cba9f2c38b27c938fe2f18e3eab430d5c1a682f4ab3f00fc17a559d93da01ea58ac37306e20dd458a475d8eba06eaacdc56128ee06eaaccc38b0092013413b5597aafe2b9c2778ae0ab2b0d7c1a882f4ab2713ec27f8cc6ab234e2417a558f80de01c49d1558d86e20dd4485558b8a7a14ec6704cab8a7a14ec6554e7d871a06548db8e7d06d54186142828120c152763e78580a203527452450e5850a0a048724289851244022d9c5b30b4e1ad29bec1d703ba4df2ac4c4130ef552461ba94912519561e53c84fb176d4df62e085af26f943268c294429efb3df412f90c8ab0b15841ce95838b021d740de48d9958613ec65948cf91b2233ca2188e299b314f429d853919b151e62b0839d28f1560657384f3159555fe27a84fb19e555f627a8cb69c7b004c71e478190be460411f83b30f0155ee2aa8d649be34b646f855799a9e46b4a5c55098b7e16b435d517b831e049c8bd9508aa8f154c91686f69f6f0e043a9918510863edc04f9546aaef051ca5a8a10aaeb0ab4ab0431586d60c5414a55738bd21ada3b5c07f0ed648faab8c55503614d6603493590111415e82b830d200d4c360f7930ca993002ca64556f801600240734e35a34e38d429a556d824231b2a6cc1dd0042005c0b1832a9d43154c8ef47b38f6634421e8d19710a50b1619e83d084c315cc75041b7831e0b1413081a683030604a6c81b6aa170e141d7950a9a5715541c880b91a5553361d294cc96a7047c5a9550d87665432ab5c09f2395437614490dcaad30dbc16d556786ea1ba28e4d1cb291a34f494394868dd74724375429d84160a72ab2d4eb26d1558e0919468aac308f41bb873ea5f30ab419892f88dd70dec375555f8b664afaaaec33105b5556e005801b027555662ba8534aaaf5184a46813aaaab0e548f351b9818e46e2925c3b3040e0eac2b68d1524960c8aaa9c38723cd546ea8d8c76aaa3087413752a1803a005c950554f87260daaaa6c1f104e5552e0f88232a6e718849b940e5803a005c072554980360054074431186620c42aa3c63304e54f561d093d4aa8b35fc1d08759855a1d62a81c379023e540c6bf551d9972547464e5543822e0b62a70c3ab29c1550615e8322aa7f081c1d99326aa7b1a0c1108298aa77081c1d991c6a9ab0e7ca6a553989121a7aa9bce1f0e0154d636f82bf06d554ce00d800d017954c600d80bcaa5f460442f8780aa5b1a942a18123283d339e2b2856919cd4ef61d693bca99b1594a664b5382462d4aa95d509238635ba70fc3811c3d54a619a85671afd387e431886b0c5a) (ReplayFast.packedGroup 6 0x381a2f5c35506ba126e2c983cd0db100a620c861b0102126c3e8860f0422083c20c85f5103a490476784c1104a0ca402d807d005200ac401813f275617aa401d3ab1af235846a245eb9a8248346a2449b883217d402d8081043a126c90c8e7a893717ac20c85f500b628a401787c31006340467f8179093533fe20c805b255d200e02d86df0dba17a46c682eb10063d3439b91dd0d6a123430e48038f8600bc20c85f500b605e467f849b905e2b1c40f881d23ba490430e88031d9e150423a849b085a158c9ae4d8d8dbe1b74ab94a298bd63a74514817f02f205cc7488db71bb212bc8fc4a2988324e6a346c6df0c1e0c7c36d45eb9bf6106402d802f0d1a4a42180c04b271502060408dee84db09b408042e58dc219b2040c0831a1e0204076881d14520c048ff82e50bd518762e5842525b517ae2fb861d0c290206514841906021b7c36e8e47145202042f58d8d00b228a40408df3104a0ca440e924109d24ac42fb931b05f21d0413d8d8f1b424ad46ec806f24c61304906807d005636da6d0ce9b0dc2204c74f4d8d945202042f58825065200bc97447bd8eb606822f5c61d274d0b9636f86dd1c8d02066f98059145217dc180822b09d217ac04082e705ca3b5c6e185c900561cd630b922125d1020602c84e9256236842fb931b05f2363476d8735014202046b8826d1da2376c40e924124c605246f1806f0f791cd639a924125ce498a6c6c7d10d8218423dec05904da0244768920b1bb6042c4128dc3065200ac03e45eb94524ac43e885f700b24c6c18086df0dba182c3de80a11b4e379c6ed8d8d0bd6396c13695731ae9396e36f86dd2ae63b522f5c5eb0dc21b7417381ed0cb23b526f3ca29060217dc02c931b25621f4430587bd1b4e207492086cb24c5369e02c80a105f2369c6bc807d010200ac6e382e504da42dc6ed881d2482498c26081491bce01bc9064e4785ce55ca514c3010456381a180c301010608da180c61f0601177e8c68ca48603075c2ef8a291d06396c04186e10dbe1f442e18301081a260a180c6df1c8e180c1808e9f0da61b5426084dd05f23d1c96a92c51d9d0c061808e4694533d547418e5b0106075c69685df14521f447b84a299a2e346c1b3835d06c6181c30283231a720a5c5148d349ee3345c37086df0b863dc469c8f731e8e3dd626e86d29ee7180c03386df0da648d436a4f719a2e0c061ae83630d820c04191895a9ebb182c69a4e839eba39ec3e88f550c3e3a0a7aec083046e020c68f840d03ae177c30f86e10dbe260c2e14f558106184c11b4f5188820faa7a7c4ab0d693d3621293949e9715043f94f498b8e185275dcebb083234a272dc083046e187c0eb836306ba0c8404182370bbe3d1437086df0fa2170c1b1835d0642396c7a48f4b1a72103474f4f4b92b60c041868dd49e93345c2068e469cb7149c29684eb06c60d74190895312fe1b2c7448e5b05fe379a7a3cf471a5210347484f478812105c6914f458dbe4d7a764c4151d0128d625786b494530c041418c208107020c51a8a289cd710442058e8c9b6b102c20a8e909ad310547014a35881647fc6fd4a29845a381a041ca35045a28a4076821f1ca239ac92080671ae64b5493184e904f60be404184c125823b2251ac5f5145228d46b48083248203b498d82f90dae13042014083845237dc51480ed010638526b4c21f1bdd28d610f80671bdd28a6116881d0c36381a413c5a70da5204e305866c8fa31b8436f81d707b217ac2e1471988d23af230ec5cb0b923a72236c43b0ba2187423644538c06064c4098308888b19dc222846f1ee5111638c846f01823b7c23780c10ce6114c222806913f61f444138f7b1f0e172c51448278b8e03043e88827145301a42fa8617103a28a4972482781823d723e8c06913f61f44413840b1ef10a8e1848db50545209e2fb85c7104e28d2584c25b247d28d60348d7304f64daa514c00b01111f462058b08888b114c23780c11ebe19cc33c84450fa235a402183f5146a17145148f7a946b35a48ff85c7146a3dc4514c603145135a62058f62946b096c5014a29904e4ac23e8cf4d1ea2102c20a8f491e9647fc504858d1e8e1bcc7a7825b1469111623780c108be1f442e68a290bee116430b8f4d103e096c8fe8444945317347bd825b0bea481c22247d18fa23dec7a68f7708b247fc2e58f8688b3017c22c47d19e8a171c0308f5d08b30a040a6445388de03047af86730fa2087c5148f5b0bea030422f85cd0c2e207c40e91dd23fa4904222825b1ad23d3403092b90806114c22c8f5500760fb49bd8d769eab01b4584c9fb1f0d11165f88b0917e6079491f8309085a15241bc8037279a111251ac6e5182128a62058a289467096c7ba4a299452010c7b142ab9b6a0aaa514c06d011127ee02180888fa301b4149936a8e3328a423780c10cee19cc22f8f551efe17d402d8077018227ec51a8a3313b610b41be823523fe48642a484451f0e1f4438c875b0056069a7bfc46f0cee3dce0608f669eab10647b34a3b8bce461a514c46f01823d7c23786790ce619dc0608f67083243444fd8a33145208747bb87190c8200bc0158a3b1ee63d542a784b30de528a620c8077047247fc7dc8a291f021c640178f89077a3dfa7c0cf93077a3e02b06c70b2869582e1c381aa829b17dc0a654a98cca1d94a5456098e16))))) (q (q (q (ReplayFast.packedGroup 6 0x23346bd5111a35a068a87dc2b5066e0bc2875c3752585438e231922aa1bf2c2486cc40b2165435e8ed8582917b22f44bc80a711e926364c68121113943363e98750a187157cb065059824257e27bbd21d0af52e9e3ad88e693530e746a548378e1226da1edc54f0dba0f6c1ee8836925700640088ba68e871d0c4db48a3930a046c45e4837832e20da450c56f09c521b64c182aba0b224ac155886d1f710aae7bb82aa89e713cc45184f7135113ce27984ff114141661558fa9936213fc4544f9387624e82495c92b12e1251e1d792449257251c38282ab081e3e4c7d48b0912553ea615584151f26251c1ec868121193e4e20482aa90db08bc4364947855621b44a3822f1eef10241ec84152119251e4a382ab07b2102484b4d2f8ae2282e2a88598928f0aac4a383d9081241ea4a3c3bd07b21024834492b87b210542079126855721b41ec82ab1a5e089c1178f931256282c870894722920ef47bb4947a24a34bc33a867b128e44c42fdc44d0c4617ea7bbc97110da0f641558d2f045e0f52505c2ab080e4262495d111080e4452155c86d07b23ddc7d4822d044e08bc83682ab2222437c88c90cd20b2019c3b480ed09d219dc88d42aba0da43ec4368fa9045a0aac0338603125643641de867721ae0a0c927492b8556019c83690fb1f523ddc1ec892b2272455c82c876901da13a433b915a925741b487d886d1f5208bc1168f77077a24ac12d897127c22422495d06d077a0aac87d886d1f5208bc1138f7712e219dc5059155050624aa155d06d21f621b47d48227045a3ddc1ec90e12186438c875825b20b20ef415550fb8d023ea282cc25b061120de2b885348bf717ec41b4df984be37e27bbcf770cfa42927d4d0a51eef0f647bb4f93a1f6101c87a4f778816422a76bc2591f1d37e622088f89a5f34bc892840b227d34be2088407225d251e8a184072265241620b95c2911f102420a8f2690db21b420b840907b23c0243ec2eb04e521b61ec87b9a1161034782474382362322322c3b72311162e227844d27dd0fbe13b898286b70d9c014827084ef0f6413b411b87b2260c08d827784ee162c1f7835b080e37f22c5c40b080e2c2470343ef87de09dc1ed83dd0b1619142c4858f0a6919162038b091c8d162e1ed83dd0b16164429a43ef84ee47942048dfd215909de76b83d91bf6425c6fc840f1f26422a08dc3d907de260c9038b09211a10543a18583100e1d4c9e084191e024224322918511e2464435086330062045c04f83d90032004404480f520d23e8c12e8061011a3ddc3dc872502360464447827711111ee60e881cf0f711d0e32283ef07b2260c9038b09211a1064780908910da21f407a90691f46018404688a31eee1d0c7ef80311a5d1d0e4c183d907de481c584908d082a422c3a189470c8a027c0ce93e3095e24127bbc7790ede4ac49ce87b9a0b2087c821474387de0f640ce82c30e863f7c08f88a28e87008c00881348c8b0fbc1ec8983240e2c24846841508323c0484488431ec61d4c07b864487df260c9038b09081a1024205909b1e0e0fbc04f80f710861d4c322c8070b0621f21f7c9830816481c584840d1e0e006400880891306481c584840b1ece42cc84d906f07de097490543ef9306102c9038b09081a3c1c84d80f51f5242cc7b39219006a102401180190022007c32287430f720fbc403858313210fbe8c28f77232217541f752198882482e33f90ae9613482c206921921463c3c83c867d045a089c33b90b920a6419485e85d116114866905840d0cea1a0433d909f1e0641ac84e822d044e1744822905b161300ec03393971611482e1ec90970d024222903c98323f2479433a867b080e47e41ec90692122423c209844d0bf6188c780822720b220de0338283106e13a28fcc3d9080e104484651e587b2101c84b51c382423f8a482c5bb0b6a16b40118019002216fc00f89912386216c39893c11a9e045c482838b03da4af48d551c38b7616d42d685bf11e2510c3199267120946be8e18d4e9c2f074c0ea873e9bfb385c6fe8dff1f26428a8c9c3b7038d46361c1901b856a0cdc68e4ed7a0363b5c1ec858b0b2237ec6fc91a6a0370f648444f938b1e16248d34f89873e0f0a7c3c43f211d3e062ae899e9eff0e047bdc753230a4b344214f79932e118c4cf4f778ea646149e0849723213dc63508f55822e3b627a8cd49234d385e2c98e170b26161c2c68e19234d3d36319809f1e8f47944784ed787b2425a75fc49707dd1dae2e9876a9d474414268901a9d3b015c74e4e9f81da49048c9931a92db016c016896c9d3b00b40b9807e8f6f016405087b71b293a6e1c393dc815310f40544d958ba23652741c25d0155391e72390a50822426272dc4c7098a404a25cc4b7283a12e2726c5d31611391e20784152135379e2a685969bc700ec1f64ddb8c5237526ecc381235e23c239ac5f70e69370e2288cd29b6f18343364da7887a26226d0c061089e4ae26cac0351ea1363623a935d28d135e617c84c1099900ae02d802b02f201fa6a2c6df0c1e0c6c36a4d239a46104c2068e8c9a47349c2038d229a13104c6ff4d019a1e10346fd4cff8832102c6914a29882210646934803889e283a3e8ce0708160f646fd40839d463afc07a8d951cce393402f80aa81031834370844f0cda0a4c68440298106343c01480810442) (ReplayFast.packedGroup 6 0x16b400883d9003e19641ed80bf09e63b4474b8eab1ada11346d344f38022007c05f80290dba0f642798817208a3a346fc8d5e902f118c43b43db82d626c42dd86dd0b5a19641a383db09e6205c47c8879115a096c2268e70915b00a41a3844d1c6d21e6014904504b6398a40bc029068e0f6423190451d5e3a34731845b0882096c6c98d5f01e2348c693805b12e913ce4d089890c8223fa1edcf791d5505ae44c886d0032007c0b5858d11020f6ca03952301de24f21edc16b0a9e16b41a3886d0b1a16ec495416b902e15bc27983db02d60eb4389416b8b6a16fc36988c129e6008c00c816b0b6a47d400f80ef068e404c85d8fb1167e418a40bc59b09e6356431986dd10da161c9af44f390da238c2c3846f102e007c00880bd115a117c00c808909e621e445e48e3933e238c1a389e70b7616b400c801f01de501c49548e3868e238c227844d1f5924f61a383d501fe08bc34448e39f4a0d1c22d909e90f30f6468088e3234d205e0ca886d068e16ec2d688d5102e469c2c38879282224ae32c868690f3065440b91a70ae221b42c3856f1d360e1c1a385b5003216fc34483d507a608bc1d686d323ea230400c801f01de0d1c43c910921da3f348a58281100521e600c801f01de21e47e18fc71dca56247de487988b621e2460c95b0d9626b240bc38706ba0f4a1a3c5bb0b6a0d1c4d8881711821c549cb48d3a37a510a460c3471362234c46083ee922f150c23a81232875234e4db83471362205c2a8886d222a0e54387856f035e50f437b48c18e1225c241bc83712e1205e40b88c1068e26c438a886d08de16342c3892b234e0d741aa83d291830d1c4d888170e2a16ec2da88c1280e19b2460c8c1102e16ec2d68011003e030c32c8881068e26c438a810107aa08bc34548c1868e26c440b87150b7616d41c493e08fe71fcc8d1481792e2220440b8347136221b46fe8837068e26c44368dfd08de004400f9415018613cc45e92b523f241ac11783bd20f922b600c807b234e0d541b3802904dd226638283ee902f265c4cf846113051f4e07780fe89e721b47b2858d0b0e351c7a84347868e2202265c18f06950d264cb88c9121236f44cf4347899616ec2da83470e0a266c1a483b10cda037c90c4349868e4e2c2af8f79068e1c2c4cd89650e0a15dc46a88a91192237c1a48fa913050d262be8937100a252c8c0912724390d1e7bc85770cb61f4c903834727520d241db9395146a15cc27988988693258c40a83ab11a50d1e2dd85b50cda0d1c3e98f790abe132c32d83af1d3619c499f881701be0d2240bd207119e16021a4c38724d20ebc011801903863e4c0b3831d06910d1e32d8f790fa6481c4b18347099616ec2da8011003e20541d588ad0cda037c07e80ff127a030a3e9cf790cb625a446087d312c60d1a3e9c7111ef2205a1a3c8c11ef2157c32d88150b020eac1d487d3068e234c48b80df267928d67bc855f0cb615ec402834710be15cc972496991aa3de49f74965a40e230446a920a92c71c2c7134951946a0bb2486d12d081a3cd240bd0a3099719e433993f9121a117c32d84cb075620523e9c39f074a25421a3c65b100a201c42f87010dfa0d1c1cf896312d2259421688168997157c75086790ce64fe4486845f0cb6389c40a858112c6234c1a383a5100a201c4a8885f0fa61bf44b2842d08ba1e8406384cb267a25a2750cea107064f8a893c383224d3a86a0e86790ce64fe4486845f0cb6157c40a85810756201c3a9899711be554c46487431a9e3a84484541d921a117c9f7c65b27dd4fe6903944511814fbe4cb89710a76389a9f1c6790b7616d49f0d3dd0cd94f361d28814a757435ca47490d921a266a82cc4fb20b14ea62dd85b50cd9266e3858970921b16ec2da866d29e64e2a465d2071336232c486855f2bee353a9d0c70713094e6e2af8936a72f3a6c336535da6ba3cb2322c0df0c894e5606f9188a7171c1c4db537b887a10ec7b4536b865a4dc29afc053234d4d762058f40a67f02dc080827304524e92975cd55095e5182973d0892b9e4272972cfc128ae4b9249ec94704464cca471c3d9127922b647188aca5cb0e7c46952c586fa09740d248cf900a201c42f918528ae233a960c02906ce0d541384fd582f23f5295ec375244d460e29f893692ff57748c194bc913325fc44c51f9a3f20f64844840b213525fe27a897e87af053c1eb50df87b2437c84b48e38236238a791c4191e454ad61ec9089081a3c0a957c70d25194a4628682aaa48b1be41e14ea18726455c32a8ea12a1148d62318580a443519c6de493da946343245dc93d11da353c45d521da462256a90cd1e90022007ca9095a6a41714ec4b152078a7a14ec4cd49538246581249bc57d23b6523a460c53f0a76230248dc8a909ea26b246ac7111aaa1a84a2286550b5a16fca308e9b022e27bc1ea9553072e0eb4196940925d60aac47a891b12a624dc46a8377047a0ab40c893a8a35b16b42df86b71ac61ad28adc13f030d455e1c986550de945561c993f8a293008c008839122910a3611e80d30519452605b957b027606aa8a1c553227f1c4432a9458a2671c443da512f872a06ca78acf131e2210ec78a5127866e4cfa87dc38321f50bc61c782f0a2371064aeb43dd87b20f743598553097944662068f06a067134481951158dba06542ab91a6919b)) (q (ReplayFast.packedGroup 6 0x6342f8808107ce088c723804301121a8c342836706ba1734172829511da0a045e7841110f123b62088d9285cb4adc02180f111c60fd41f985a7095a23b43b6878726120b92476d36103ca35d416b8d408d4739442088e4a86c314c4293851f0a5a0a046cd4081831a17ec70c802906c21a8c04090451c5e38cc68984290b8e365c342881d046a49046d088f71b09020601488ed1452173411a861b103e20748fe92410ff600040168d271b464ae40408d3491f317d49d648ed9d4e3b1469685d3082625b21b0c02911da4cac33888f9208a344c6a683611c6d23e612c8d6721a23412476c02910f223d44768e3321a23b12476c8f511c60124014825b1c5e171c02d8da3208e23b42278d85046a23de370860d052619b247ac0291a26096c698487990f23aaa471c02911c623e471948e384b609646b646a38be21b8436e85e30cb117c6014836706aa09bc995835a831b17ec703818d1c3200a437086dd0be2411474685d90ce23abc3518e6b2626207c32c85e111fe3aca351c029208a3a3401d824d0ff61db48fe8787103e4c4c2128d270446392c14182a48be3063470c8dfb0ce2383c1f385f1083a172c37086dd275a207c40e91fd0612093432c85e11c2200ec8fe81e923ba378c0e786dd11c61a8c661865d0e350f9e0148dea831b37ec2fd8029031a17441f385ed11ee23d448d904510f200eca57491b91ea10ec20e8cbc91eb00a41b3835504e223d247bc01100520d9c1aa82710dc21b7c2f785c3123638bc753825b087623da48dc1d90bee39ac725843b12ed0f9e2fd818d00520d9c1aa827112360f9c2f985f71cd624ac21d8bf104b638ec6a28e1c92573adc6a28e4a923700a41b3835504e217ec47ace2f11ea3a9a1f3c40b0ba200a44849045087600a436e861723a2207c01c91dd1b5a0f9c1748919891a1ae2484c5d10076096ca5b418d80521b747558e331d8a00ec2ec841d12122464826881f23ba47f46f181e9091a063248cc5f30bee42dc6a28e549213004476280290dc21b7c2f68ed5121217bc2fb85c303b23952484c0291c66176436e904d103e23fe4718cce8bf708942fd48f984ba353247ac25b08762ff22fdce1900221a0401486e106ce1b7c1aa835d045e19d433d861f0c420a5c13885c30bf634244bd88f3123219944768e708bf7349c68b8d1b1a6a17ec69848ed805238dc12d8ed091c700ec8ee91fd1bc61a940f448df81ee4da246ac30d1935232e36f835d06c60c8c19086071ee9232601486df06aa1b741b185db12a253fa460c03f247922f608791a9069a06ba45dc33512fd22a609081a0913b004413a8271012247c244cc23f0e8e0ecc1b58d1500a601bc319840504e1066e00883b3047e0ad48cf8f9703364e0492e80252b1e544a44bc35f06a20bb21f4c25907d12226869904491030044059916490ef401c77f816d1fb921b60568134906f00442f28e78880b0044202807a80fb00bca60807c8fa3003495447898e1632a23a1c6952a811be637c87431f1610ec7c14743887e110489246f9a2823e3c21e91308b7f0dbc19796088b77495c8bf922e8b6b0cb4a8645ad90ee427a25ac39f0abe14f495e4011802222021f7c53f19421be400f43dd81be0edc8f6434786de0cd41e142ab86e252f213bc4511f81046e1db93c8804715cc32240119306046c00889b11336008c8f290de8047004415592911362046c4cd87170aa63de4011839528c212fc37d8b090cfe47e2011c0111362046c38b8f7925223ea4464811b1336160c584881123f21ccc33f94e5096a046c00f8897275624ca00fc3731f11004644c801107dd0066237810080230064237886d0022007c011856f0a120f74a0a92eb2b45008e2378276803311bc1a38689045e089c01182770ade006213bc59b0a9e0f72011c86d04ee37f42dd897c803321b42da8023003216fc284854d0b361b4c1ee85710f6a058c25a83271182421225ac11b115225c419a894a87bb046c41b4349818e0d22189c2ad06250f6e7e290dd22150f661d791c6869341849c2416b816e09ba08dc88102d626c41a4938b02360d1c2da85bf07b20f6c05b91d7235a45248bb957b0a321b5494883dd096a57244609159226e44148ae91611f2217543c490b70cfe3de48a344b582d6046c1ed957b0a190f7627684b487b705ac4d887430693046c0b586550e2251642a985ac82370f6c1a4845f02d626c445e83dd0fa20aac27688890236232a444c70711951f463e889b087bb22f40b589b106923e041dd896507b6117c44e857d100e1d4c1ee888911ea24dc476913325212276276886c87bb0df46a781a3113a045c4c6811f07ba22ea467c707288522f61ed88c8915b0df49f54817875e4e921edc3db02d616b69488982896b572448d43db869215546b185ad11aa05ac4d89207032a0f6c8d3855908be16fc45686b7096a13b4285857b0ae6233c46f8817132e22f422d89a0917b48ac48448ad82d64e2c4d848a38756284243bc45b1f491d0e9c587428b770d1c22690bc869305ac4d88f7910ee42740b589b10b7616b432c88d5069221de319816b13620d1c34387050e2221dc15584ed136e265c4848f812455205e1d5880e8fa34e8445143db87b6205c3e8487792f223d432089848fa31f444c1481786aa0d7434083d289e71cac37443db868e1b740b589b10b76) (q (ReplayFast.packedGroup 6 0x10c01e85df1cf639fc39d8d5686b715dc13d80291be637ac6ff83e908d635240788d80862710446ff42578a8650ea0e7c04307e5063636d8533031a14b429381cf06b6095c36085f084af1b6c0c6852d0052149c36f88451c75073e01484c1098a131c71d868d1b9d0636008806105be1b6c12b835b03b200a437086df06aa149c1b1852d0b9a06342f384b30b860bb42f7860f0c32138440f91fd039e316c0f4820f006e31243658dc6839f004416f85cd00c21b6c1ad86df0dc2076412b818d0bce170c2f7861910461fdc40e9241103e47f436e802906c60d5425982ed0d7a123429685270c1e13843508533039e4b24262800119960ffc28087fb041614f4af58c2b10a20b5642f9256839f073c744418d80220b7c2e680610db614cc12b835b03b207f401486e10dbe0d5429383630a5a0bbc0c685e30b8617bc307861909c220746648c5d248215941078629190e13141d28312831b00a41b1835500c20bbc1ad82d51d0a063476a42d580520d8c1aa806105de0b7c2e686db0a66095c1ad85e105aa17d494e804d103e207441291fd24820ca40f386291bee00440ec82d31b4a35d46f28d3700e6042c012886d01111786014836306aa0184177835b18b914ce12b835b05be018401485310a4e147c2968e2b1d02173494e881f23fa48e46dd84b31d8214cc9ba81e500662ddc99585fa84af0d6c16f806104ae3a440148e2b0b9a1b7c36e8d9f253a0b0c299881f23ba47f46f18309091a1af42f085fb9d7a096c733425786b60b7c03083e71bf6095c2fa85cd0f864a748e78d1f103e20746d985a12482376a12bc2570bf61f0c2e686dd1a6e367c94e82c3103e477448c8de28bf71ca412b85cd0dbe147c36e852d0bea367c94e82c3103e20748ee92411bc618a4246873d1b8a17ec35e85e10e311cf66e585a1821600fc2d047199b8236c46e385f312110d6e03082df0db61c6435080290b92105471585330bea52b43098ebb005238ac0f2835b1ccd1c6676484151d8236d400880291c5617340ec86e10dbe179c25985c31b7617bca5692388db70b7c3098061005208ca351c32f2a0d17ee35c9297096d14ce74082d31d810c362098a3885bf381c16f80610c42004401486e10dbe56942e1860904610b7e70380611c3200a41aa835d06c60f3418682ef11920b7a186ce071c320184186436186665382186c30d002219ec34086df0dc24dcc014836706aa09c449a893b11d624fc2308878861b0d741aa83cd00520d9c36f851f0dba0b0ca7f82d5007e113c29982270d021c5c46586750cf63d1414b8271061a004c00a8135010a3992186c01105860b5411388cb0b8e00fc01486e10dbe0d5428f80890c3e18842e18021026a04ec0d8850501e21d142fd8dd51c863a241868361184117ee1698e108b8f00fc035810b02ce3c2c09d453386ba0d541e682de889f00a472e8e2105a639ca16fc5270a3e1b64340859685ab00a416f8e251c720b546d642df9d0e0b4c16b8db2840b2eac57b8b832a562e920e7c0291c760b446e3418d85a63172030c0610bf6381a030c5fb0052113c03080770469020e02c960080c3073c70a8e1900c206346f9844f082a19e4205845f0bf61b7c29986d50dae169c10284dd1d7636d41ad808300d627ea102c36706ba0a5c293852d038e138c2c9867f0db20eec1028e0f1bde019c3b984e911c61ddc07b92e110664d6474b82df1b1d14ce70c8061031a35a42c9833b0db1081668b8d3511ea1dca0e7ce1900c206340e786c11be6018470c85270a5a1054102835b0b26171a1adc0291c56096c29942059c32018410283550cfe0d6a2e3c67f0a16238c275806b11bd14ce38c8db4840b105436085270a5a08142708c0d07f23012102ce1900c2164c10286d9067a2f6a102ca8b08be3864293851f0a5a164c36c850b181e13ac9d5806b1626237c8eb418d9be6113c2998def0dbe1b7403385c70d96081464385c5031a0ce435b45c7a672498a299c0290a66345c6898d390b9a3dcc40d8f5c8a6700a470a8def0a6617342e585c71c5211a471945339ee6206c3058e0e889f088c2998d0e839f17cc0148d130b9a073c67f84151a52113c33c867f1a6e34d4698868f1e92188c8b84533883214ca2f8c4e1199114ce70c80611a8a14cc26085f10b26142a299cd450a6517c60148deb1c2a380c2e692df257639b2299c0291bd638542f993ad25763b3a22cc0291c41113e36f86dd0bce3d3a0c6c0290b9a172471c406180c237ca040d0c90f5501860c68081008648dc030443f8a96436a172d39d24024eba0a6c3e71c1e381c9c88d4880c3063404082e50a6605341118060829b010c293835d0112462400880430be21b8436f852706ba037c07880d711c6071c1fa88f3178a2fcc0ac85a7291619945f0866d17ea1b6c3658eda80c317ec0c6808107ce14cc17280430be210fc0a68459197e3944030844f208d10fe9b188e317e2382c6ff843f1a9105366cc8d891b3a173412d8067029a2da42dd8bf28a670b9404083670a4e0d74036806b00d2072c14a80850a66360222ccea71c96173422c42e58bf6063404085f106ce0d74172806d00d21a8c14a80850e7a0a044fb880310f11cf64768d9885cb17ec0c6808107ce010c2f8836706ba088c72380890d461a1447b8ea71d8a096c2e982e5052a1cf46cc48f78bf6) (ReplayFast.packedGroup 6 0xdcc2a5870913552eae1cf837303ba075c2a58709127639bc47f49ab92764fec47f41cd918e0dcc2db81cd0b821b4c5d5839f136226d44d5856517c2229c2b388f3003e376449d87a90b9e217c38094350c461b1c361883e97c307641968a37064d2eae46389b1178a007c3d4885f17552f164ac8333114d2eae4d58d1112b126c638489b4930315342828980933f1ea44c2d18110be24924c0c46f24f1097e4c0832d03ba075c08b82f5071e40fc1e387ab0ea6461446389b5108623c412f8906930341e4a6981d705e61a044c292d720da41ac2078980930b534c340867b03ae0bcc010801d001e005c35e8137091a40fc833907520e241a483585d3007610ec8ea497f93123da44c2899f1eb50d0e4d883432a592556156952c929f41948599079212e428c6418fb2928314f4957493ba8da0f0a2b3c3730ace4fc2492c92d29b6515a475c903054224922cac56f0a0a1652461c117230d22fea5e87a90f5646043a993f112aa48c42b5899c917307640ed83b711d5226e45f889b291e24ea3aec4fb0eb9227e4bf89ae910b22e4442889e917322e446189409263155c8974891926224bc4a78335112102ee5d5833d03ae02ec1a68bab03ba0bb408b82ef0d4216bc00780170b825694a2586b5026612bc0448bc50e0a4ffc5e3c9b50e0e26ba5e2c9b51db2231a5d5c0bb17560ec446e4bab81762eac1d7892897572f1405d83ad12b202ec1cb894903222eaa5e2c0bb072e15b43af81bd075e16f42db81d90cda0d22433c66501a6219a5d5c2ad2ac2241a1edc65b07b60a141418fbe974b1b2c4d54b778cb61a1a05dc0bb06aa0f4c38280608177003c0ed801703ba007405d838913360dac061807a967f15fc8ed95e88177241c05d89b50c822652488c9b50d7f1afc4a448eb81be0a5205dc053017646da35fc6a5134902ee35f8387070602ec59f88c68177076400781db0b82075c00e94d307aa23aca7f867b017603c483890832096417c85a82951f560b4c1408910967f0e1c1c183bb001e0084117926d1292241c0ec81d710fe229c08f8fdb1fb23f5c7f282591ea64d4c0788f948d7f0e1c1c185af03b2003c01085c103ae08d493686b7118e0eec453894903b2075c35f811f1fb63f647f380590cde56dc7f448eb87aa19ec2e081d71ed2420c825898929fe23ac16990b49613076c0ee83852b8256ec1b5488d89f6470a442c88d024e2212461c11f118528de0ec8017004207740b194ab02cd1ee6150925722da214a189c3130f7128d62b88017003a4c5c0e383b701d128a61c880be93f707640ee921686231b2c18849b7873e1c244d8cd6f232e0d1a45cc121024622e24d6c9ad081a104c7fc49ad9dda101c77749a186f254a2498c93106620cbc44a4931911a0ccc498499f84b63d7a190c34d06461374190499b832a1b741ca91b6932f16dc0ec85c10da60c9a457c2d11291221e4758887023e22ba4c6c1771e0926264c2904b04b241c24c2c25f04ba40fa4a6c8ab129a0cd44b9498392de25fe38689b486230ab4188497d840e48422f5c29b0bd60a524bdc29b2926183a4bcd52f100925de0098009017923a647481ba92eb0e6c150957892e30edc42a496d828e13d4acd4969876e037c0e14965821606ba499c6411265256e1db88ec8bb7176c8f1495189ea15fa49ac3870aa210bc49a81ae929746249c785f0927f156c3ae493d89ea2f1a49ad607108a3572499c37528420f12395c55f0a721c1c3958d6e92571c2c1a3486da8d221b450848798e1621e248dd56b1b0d24661ba8c84906f08fc8f68295236a20dc13748ff86e6444400f48f7822e1d4c9e048f5a3021612479c39f06de152c38495288003207c40e91fd01da48fc000931a91db15c442a8011038d238ea5a81ba91970e3c37b48c9a30248ba43cc39f13ad21b63f687608f7f180c76787bf25d121160488045002120ce8c48803869a06c23eec60b23be189409e4777847e28dc8e345e18bc2189435486588ebb14e42bf47458ade4cba39ec5610eba15f239dc0f3250d1bee0248e3f07ee179c37d47198c4e025421940118022462a130c01104c11b6e00895c68d7b0044901468d802256ca314c0111cf9186e00895468c33004475a415980220562307c0111d2517ee0088e608be7004474c45f1802234ea2f7c01118ad17ae0088e788bc300443ee45df802250da2e1c0111bb914ce0088de88a030044a4544f38022521224dc011290511ae00891ee889f0044a1843ff802249ba1f6c01124bd0f9e008922c827b004409e43638022170a012c01100490d6e2f992ca8627105c2048f0085bf1c3c9759412831b0fac9bc83ec829b14f42af84f280c31b6c1b1806d06260d6c03082df031a184c1f383ff029a00a446f8deb1c1e37fc6e585cd00ca368a1ffc35b07fd0f9e1ff806d00521b74235850107ce354c72e8e210066173494e881f23fa48e40f48db105864ee422743e788d6126c30d881f07ce47f428083550a3e4e446ab92391a8200fc2d08d5b03624b42280c03d26c9126e0148e370b9a4a7440f91fd273a4db46b8446b9c1e186c40e9241260a36020a6c14d1be50c4e70c806105be06341aa835d09360c4a1ffc6e11b6d0d6e1ad836385be184c030802904710d6e70c8061031a0b7c014835506ba0d8c03685eb06260f3436c835b25fe0bb40368089040e)))) (q (q (ReplayFast.packedGroup 6 0x102c20a8f0d212a42ac229803d011225dca75939f0aaa0e4425681ae811f3db42e6860300ce384c3dd8f0d005a1f0407687c70e823ec413d80f3012203a403790131d3e023c03f47c18b9a207430b47bb8b9a212c394c0ed26ce4ac47d840a98c0632fc7d880a9216217346cb87db103a4d9c7b640a9997e3ec40548f6d007a4d9c078876921ca425499590b7045e174c726825b210a00dc0f28fed05a612cc85f40a981524c0484a44538c0603dc07a8f6d1f620964019819308a61dd484a91fd26021fec85845a18b423fb440087290ed21dbc85592410f76498c29484c1091a14222d0c60300ce16843ba87c1263635e493142ff845e404c0fe9085064e0bfc5104d058852340a680cfed0b42207a67fc17b02ea3fb4422901299970e54ae64803838a070c28c880299870034004816682a3040c181816f02a132160cc844f2701320e38587071589316e11f874698930e7c2af953698570e741a34837876608fc14a82130dba0e4c41b844f0332544241bc3930dba0ecc11f9381242620da5fac3730f521eac8c087530b0a05c40d14bf39fee05b478e48bb86de22ea454c545115100e601c8ebe8143016405049ab866254922cac54d0b291d162828744933310446d041eb8bb207aa0dcc56d037117ce1ac85f2923b076448e499186fa45ea0dbc37d036d262e9c78e8e8bdf07e42f7431587660c52027d209009d1b6e1c686da929b0764a6c48f7801e53ba455c7091a49226601993b49107358cad8487187464be22f9c3670be50b861d689ee85a349142bf42c98726262a13ec67b0796534a072c90705c209f41c295c10caa0392141c3db1f9e0a0487740e5870a57040ed81d704de0b2405b892903b20a0c1d880e505a219c41a489aa85a341941408fb2859326d40ed81d7070a09bc04f95c10c663d1c463427d85c2241c0ed81d705a25704139917306da0e4c1c8896f1292027c46381cd12520e6c5f9894d031e027c0ec81d710861d443ad885d23220b24169879d04fa40f2168c2e1120e25bc168834d03b6075c137809f0c66195443f81db03ae05ac4638f4713690b46319805303b607740eb88e110e205ac44c88c70a9224a40ee81db0c66014c47081d702d6231c1b9839b05060b441c589492a5222aa438c63303ba076c02988e110e20a0c441839105a1238636e954e85a30e6c4638373031e18cc0ec81d711e23764428885b065a1cc45fa93c112920b1c168879d04fa09fc8638671218922660eb81db02d60734463800f002e008400e899913223d1c478809f10b61cc48d5889a850718cc02991b703b237bc70c82830ce230aa170c2e112de241c0ec83d911ee226496042e185c2241a46bc949066a229a44cc6711c310b86170887e89773ed43d542e183b6075c0b588c703b20dcc170899f1172076c0ee81d709761b741c995c104de235c319809f0a92014caf390da89770dcc0eb88b911c23edc3d58f8885c30cb40eb81db02d622e41dd85af03b2003c00b802103ba534cad280611892224409a889913f64a541c982e12532058c26e93010975312619681dd071622645e24bf3801e005c010801d21b6269c29f899082d70e440b5499f933e52f25f8c92d050a515a5d5c1d7110e0cfc92d4b09a8020cfa45fc349117d26ae7d682831f39269e2a490da934b2c2405d499d865e0ab4ab4498b8caa57024c0c55f28f524461c9941691ef0ebc58448bf9f3a3eb41418f9e910b0e7c442489f83ba075c98148858e1648a2437c2e9067d1afe25092588a1f19cc14c42e386e615240d142e185c2312446342e1913e07360078021039a0b84282813705c6221428289110b5e170435a8fea85c7231c17189b1039a0b8428285af0b821ad4010800f026e2fcc4c588a713620734170850511b60cb4463839f0acd0b8e4d881cd05c2141446d832d05c6231a170c1cd118e0b844da850f0d7e236c4d881d713562f140ec81d7117e2fc41a6839f11ee21bc2378f0a91b716bc00780210b82075c09b8eb0917f0ed4a5046bf936a073446385af001e00842e086be8a1f26d40e688c70b5e003c01085c10a1e1afe35b8135230e244444289b11db1143e4da82e1118e26c45fa42e1865a073446385af001e00842e089b105c21afa171c2e311550b8617088a685c70e7c2b389a685c30e7c46381cd0a1e0dcc4d8832d07861ea44c086c10ade22fc23f8d5111c22eac17082e3230d22fe463837307861ea48c085670b5e076400780210b8207740eb81370d6a236c17a94e7069a4b4c45f4981918e07344d8832d114e21fc4c0839f0ace2692287c8c7039a143c4d8839f065a0dcc1e1893b0f561a843a993c1022e461c4ce8d19114d26761b983c30f52217c4ce8c578ad250d2287cc5b039a231c4d8839f11560cb42b783730786159c3d589a70ea611fc272813f1906057447088e90a1e315c0d188c38d42230a641c56f065a22ac2b389a708fe139400b802102c22604441498b931646bc4804c5b8b6e170436a832d13620ce40e688c70b5e003c01085c10d7f1adc09a91870d7e22144d3854511fd315e1b9893b136931264da89a52a56252247bc54b06e60f1447b94909857076c0ee8e0d1c1e0daa5fac38b17e11afe35f88851db12fce0ee81d7260d25f619c897c91ef1a843d588f705e521be950886e97e307740eb8be185de3dc417649ab873e) (ReplayFast.packedGroup 6 0x21fc06181cd0a9e1b742db85af001e005c01085c103ae007403d84590e0a10041f5941308de148c2b780fd0da6058c077802b0a121ed409a83f5097a064c8db83b3178a0cfc7b0907b208241f401990068327003c010813505920d34378894d178a0cfc0c944598e1e114e164800f03ae007483c905301ca09640618f6e887b075c38b89b520f2414c072825904b63d1a185c2a101c90b5e16b80bb08050b5e20182c9049a0e5c2db85af03b2003c01085c1134a45e41c283d3079a1c1419d926d0d6e039436a8db11ce611647208e7505ae0c2c4974403873e25ba200c57107d7153c23792a48613076c0eb92fb01750bfe1c786ba85f714fc2a289a284f309e44b742d3a6f63d8a13cc70b135d080e46289031a96263a0f8c0a71da6353a0f3c27903550746007802129ca0ce409b889e83272eac7ee418da5ce4dec7c341099136263a06ac91511de25cc4b0823d06fe19049519442819b26c44b740ab8b5e003c00b85c1003a1ad435e88da811f217c8c0856d011e06ea054c551001e00740d78a29109902860078017004200746e8408fa8523482045c47f0a0a1392041c0d3148901fe1db88e080f3260c4d9406783e2377a032c17702e63c12031c37506c1016e34486250d1500ee11b8041046500ce21e84071aee4b1c6b0402f80ba023406a402b805642c40199095081600cc84a802f1e1a00ac85887c3105e42ac40f91dd0c3a12342fa881d24823b3c2608508805f41dc01590b10bea00bc8318033212a087c1119051210a00ec41793491a0100ee10f90512026019401590b10bea00cc84a89090076172c709882f158e207c40e91dd23fa49046bb8529273a0c24201842d08ea3db41268563255a01e40c640578576516a017c02f216e00ac8588033212a172c83b881b2176020c01590b10bee00cc84a85cb1b2e207439c87291ed900be0549051008200ac85885f7006642542e58617103e20748ee80ed1b2a3db41149077210a4ac47cd8fb1202603c491e402b805e3c34015806320c500be01590630142064c015906300b200cc84a802f1c26015c828806700b61dd43bc91dd06521f146dc807f215605e40b98fed2026042c3b890bf24c649942ea856307d64b6c2168541091e1fca033c033081a425202dc02b20c601640199095005e36bc015906300b200cc84a802f249200ac83192d505f635cc3fe805720a2498c932805b216e19bc85d8dbf20ed016e2b180590066425401781d11c261744aff83eb08ea1504216805b0fc61cdc3968db909a5016e21685632026075c01990951c2611d41f185410fc61cb426984951fda016c025871d011603340088fb080b711dc08488e680af02ac015c033212a089c786840d00563fb40199095044241442ec82271e1a00bc112908520ee076402d88991eda015c39b91fd1c9a019c85b90a10cde340c85d405780664254017938d1d3a015a033c033212a08848289077044e3c340178740805700cc84a82271e1a0894842822120a220043b78329081a00aa031c22d014100ce0318033216201349714057a02621147d8403380c612cc85f85c900ae00cc78691ff20a200b49ba91fd103e106494e403380ce00cc10f90508067079c855805700c612cc85f85c90406018c25990bf05a64dd40f280331eda4cac0479076840747f440f880c83cf4e0c03140a181524142033c057065a184c8ff823280af018c25990bf0b92421402b905103ae4e2424684ad0452087485590771e1a418c21593a7103a208c41280ed0fee0ca495880a11f623db44228cff1cb6140a02bd08500c602a4831938304463c34016907703ce018c85582032026015c0ba93b30ed6019a101c10b28a201cc18c81670ae61c7c25384e083cf02ac11184191e1902ae054906280c7018c83b407993323ec2031c0ab03ce3ec403c90b11fda00dc031906304063c3422990b70bc60bfc40f91fd273a1fec2008f6d049a42fc0248e3f0e7617848508d0521750bfe78682ff2161114e78690b1006e39348fe881f05ff106447c4203a1620bfc8fe881f04050bfe9ce87fb26863db20f3d1ff20a23fb401b81e7216e39348fe881f00f242c4101c5cd0bea18520f3d1ff20a2018c831807921623fb401b81e7050a42ec306827b0bc64cac7b6939d0ede0ca41fa8009008647d478682390fb20c6480941e787d23db42fa85cd265642dca568e4c832708ac842407980f202ae8ff905080f33fb4054906320ee4dfc7b68259006e089c786805b044a421403c817f02f242ac96b8fec8153018c83b408f84b642da041c6732141019e7b6932b216d018e033808f0106018c7868413081a428484a937f1eda096433b80ab2175018e041808f0c06019c05490950076101c8508453045e4214031877523fa1d02031c2030326018c13d8fb1202601a4992923c81534c040474083811e019c0418f0d0152428417f909508d24dfc85b8f6d03ce13a43b442ff811e020c78680a92142114c17f85a1045e4212041c0830e6a4282041c02d011e1dec85d80830e6e47f4726866f216d1cd6016808f0e6a1da43a0ce4d0cfa42da39ac06709d303b427486772175023e85885cd0e82023c786802d0e69023e85887410c0602a485087db011d1d068588603083210442058f0d21424254229808f008602249ce80690ed23ec40768192811f42c47b6808f0832)) (q (ReplayFast.packedGroup 6 0x17c0ff4001800220da164c00119090a360008844850700043ee427d8002256a13cc00111d90986000894a84bf000449a419b8002066a101c0011139077600088808023000400841db800209820ecc0010db5075e000868c83a3000471a41cd8002186a0c9c0010c3105660008158830f0004307413d800217c208ec0010bdd042600085de81cb00042e140d5800214ca066c001023902ee00085008157000427940a98002126a050c00108d5023e000844e80f300041f34033800204f2016c00106c500960008024804318cc8ce401d8a32071a00bc6650519003e23780fe800300cc0008193001e21fc00e85770176076c0eb816b1172005c084401d832600cc00780bb0aee01e4959400f800200cc05d802d001e21ec0ed81d702d622e40e8400f83260004019800f017622e406680e5002f25bc1508928801f064c0008033003a15c42a880bb032a028451a80a9001e34bc066806109b612a4284400f83b2003c00b81d70d02023a00ec0330176154400085710b361c14072824d03b2003c0ed801703ae0074010948100c20224118833f0c520edc43a4021806602ec2a880010ae2166c38280e5049a4cd40ec800f03b6005c01081d7015619d404485090462358c19f83b512f621d2055c1d9001e005c0eb808f811208d2016c9af10fe00cc00081930ae2154405d81d903b6075c0b5846f266a166c276802d069a0db41c681c9038e023c11a867b136a41c44ca8641120d023e09f80cd080601dc078884d022e171c047832d0156061c45340ab8e9e1eb41e0896e805b00cc05d800103261544066846f03ae06540ec81b1035e03541da802d046202ac2e380f1262d035603091b6805b00cc05d800103261544066840303b6075c0b588b90362027c06a958d065a0f043d6874f035e045c237933509da0ed419f8d63005a01dc078931722b6229a016c00f006616bc1fb8001032615440ed81d702d616f432c857108de166c0ec82350cea073481f906b20e641a4016841f1a05073678a8f171e2611344c34193800200cc05d81d9001e005c0eb899b072a472c1da83b7039a51145848705046608c433a808901e202ec0c941cd806600044cd83b7076a51848e582c90176076400781d7003a02fc2008279039a534c11a886f067e03dc0788d551ac619c40ee850d20da247497741dd8592007401991cb001e02fc0eb81d90002266c1da83b7080202ec13c81cd046a534c19f8d630a1a16bc1fa80f101ee074427c8fa683a323ac4b541cd859200748e5800f017e518405d81d903ae19ec3378d5510de08c407890790506073448a410991de242c481870d01c902ae6b180aa811f15440ec81dd011e3c2c2b781090642165a084c00f004206bc9be813a811f16dc2e086d3146e265a000c0330176005c000899b2396023c6b1810903a2534c19f83b3040603c49444203800200cc0478d630176155c08481d129a60cfc4cd83950766080c8ef896f0e0a16f42db866d0399080e1ca808f1ac602eca69833f13360ecc08491cb0aae0b2400e8e65255a0b7c07b827912de4cac10186710399080e0ec894e83a300cc05d91cb03b2003c00b808905be03c413c81d10cf619bc7d9907920ca42f414c805f069217f40e6924e83a30e542ab80bb03b2477c33a8299032707344b74109811e358c05d83951336155c0ec801703ae00741188235067e0ecc08491df0e0a19d44b780ef039904261ca85570592005c00e867d0fa63992047c1d90042075caab808f046208d4ada867b2811023e010955728c2472c1ca899b01760764007801703ba075c084823305de12cc04480f1011e5114337829903a224a40ec8349270a064c1de8fa083a307644b3896112ba24541f083491f45023e0ec81d70466100c382870f0cea0a641dc81cd11a222544b3896b0ada023c402875c839b24a40c9c1d906164e12084d1cb13360b2405d81d92b6a502419c867107724ab414c4001806602ec0008d63136a23740558339019a25bc453806312b1000601980bb019a26d400088dd12de0e7c4538d2110d61ccc1a38948800300cc05d810905f216bc2e086b7019a064c4b7839f06ea07441e2907900020734483400183b2415430081d7207e175c019824d07220004ae0835b0cf641ba0e8c0e506fe1b0415081cd07860cb44fd8928839b1eac8c294431329064e2de85af03ae41d482780e504b6093432c90b4821325642db85c10daa00ac0ec8017004222440b0833f20ad02ee2db800f0042170405d82c903260cec19e86d502121c144ac802b178e4f6409d93cb1749064e05d83852b8207640eb93b6821302ec12680e5070a57046f9907904fa2692019c1d903ae00cc05d8385049a570408480e51be641e44d283cb0cf608ca084c0bb070a0c2404f82c90e0a51941e983b1136a231c4218751114e256446e9181259d00ce463896f05ae00cc0c981cd087a41e408481d103ae40fc0078021026a22bc7ed410986e610f41e287ab0ea60b240078021040604d47ed88872af20422101c43d06e60f143d5875320f20b2417d86ed0406097cafe42fb8592003c01081d729ca04dc17d8fdb2b8a229c0908989120110f6072843d08a607446a1899483a307640eb832d178a08cc33d81d0887b235c07283730786350c3d58753021107360c980330879064e13c803392de003c00e81cd0592) (q (ReplayFast.packedGroup 6 0x4dc410c83590c9e45ca4b9ca25139e57cc4f940e3946228fc65088110e66038c4b99481144925ce1cf83e70b5e0dbc50e40e3946228fc5208a4501c61a34509496f873e201440894e30e6616ba4b5d351139125761c8819506d6468411f866c92b327441a38a1e861b256418695ab0d5a257499e855f1ac615fc4088733146227cc4e78c2b1439257635695ab12b9259e2318a4492c3146c9ad495d8abe15fc40887331462293c4e790eb1449256e5248a4f0d4a28724acd1010aee1c5c3e0c50d215912ce880895a861b12cc27680c70aee1c5cad5850d08fe1f044ae89590d8213ac2b9927108e201a4851830d1e1d12ce2bb8717072225843e084b300de04f2259c0c709ce12cc3609271215a40540348f0f02ea360c4dd49618aee1c5c88090ac92bb21e45184959827e02c44ac495b949e28743958a4892b351dc4f94955856a0caa4a7c6d10d9e342a4a6c39f1255252e6588665185102e6a3a840b1e4502c605880b884af048c12b445988b24d724a4c67f04e502e605c80ba813b147404e4929847e24a249ac4850d3d24be00d8487278924a61c8930c8d470dbc35145bf971a16fc5cb48918162224248ec391032a08fc1d9880d0caa244466585e90d75245632a91b49217338c27d8ada92130aec47049078a7214ec66b400590be34848c085851282559c269868f0b9e538c002490383da244245cca79068e2e32130d4810ae60e440ca847f0aaa34ac45c82611bae06bc008835d0a6a13ac480c4330b7216c436a48f98caa332a477c375110923b61ac938f07fd23ae2b983b72312071c0aa818691bb31ac60c868d18c9100e19786a50805236e3838a4e91af1c1c5df48d1874e034c39c48c788c628b2462c6a515c1230e058809d0a3a0bea45ec33112a922e669585f0916b2b9ca478c72915f225ca0582f2914f085414c489f81ca0a6244ec7192ab1226e00a80090275092e00d810d04952266acb8cf88c8f0cd408f8646912b208c5734125824a1692088c1110529224605c802485ef0bdc0034887a42a42b2327c6570c9e00b2440c33903da0ad470d8897261e4d1c1208129004921fe1d9944c8c5b0dd431694bc90f74654ab34875987e495c674484b869a3b0a422d257195920de39287e6905f14f42c091d9288520963a9917c90470cd4639481f8ad2535240ecfb70f55206e2e7883e901b1b7c909480383da45ca400c3b32a5d1ff634787f98d9a1fe43f2427d8aa209f23fbc33319351dc61c887708fc71f8c5dc47f39796495c60047e3987e48bc67447e1870a51920c6c18d25cd1f761d18145024257b237ed39f0e3e21322ffc54b1afd07de33085ff0df9038e11f8391076e065c0fc8e4f03ee039414d897b01c603847cb851f03b104761c5811d03da19346ef47db8aba2b623e9c3870aaa49fc69581af0612061c10489468f8f0cf43f047c58abe16023e1c3331c911f062aa82fa8f77565c283906c8f5b30348d78cdc8ef7470440347798e0e33ea3b8c551085e06bc022876b876a095404888548ed3518414691ca8e831e9c6c34477821211da39cc66508c64fb239bc3ad06764e9239ac557227d1cb6a0483d48e53157c38ec4630de310b491780d30cca1d8a376c38b03da0ad45f046db8a0e42b235bc1ed1f6d044608886b68da71994a6a46bd873e0dc492b82a122dd189629e86248d6f01cc0b346b581ca0a6a346c4630c5319944b14625a886476491a4307875606448c0885f060e1e7230ec32d1169186e15a8339249518662a5875110a24b1447846178e2a3a6a30ac5490756269c68395c48c271d44402885110864b342c0460f86b227ba306c3890399112622487568c070cdca6f45fd890a3a2a2fbc117126117d62b294d4839715cc05d81ca897712ec1a345f18ae611fc2aa8195038a462441980bb06ba4c522e8c5730b8e07142e888328bdf1a8487d45e188fe155435994e502662d9c99584bc8bbf15cc7c983b12396518414681c68ba302b405d45cd8aba438a1e8d44305420f422e5c48702aa04a461945c99006171e06d80d700490b4e2e183b50aaa070c8c481530a4a077416985c08b87036ca3e45c181424bda2dec387076209822dbc043285516be38583c28b4311bc2cd4563a8ae114449645338e0a4ffa294d1850ea64f044619190811715bc04544c989923482289c0610a6909f61c8916b016206bc05c827c8a23153c38785988a071c641b144f985f213e2280c00b07e913e636b86cb005511263e6844889e715c42a8859a89d3045c35995d489a70dd4a5e44b38ae6501224ec49d0a22127a24dd4c70e16531c3838cba892b0ad419c94bb261e0092247c339285911de11f834f057609c48da8047004911ae1d98207052e267c1af832d2495116620c840d2279114e8c0885f17e10bc615a82f084af13ec6b7825710b6144c3e7875c889f0e542ab91c8887b0e4405b91b488070dd4711928c87cf0f9c198833318a90f9e555832f15850f2eae993a285a7077480b809c831b063416943bd98ee33d43528cfc868b0114a98813684ab15c40ac81c684a70d1412a82531d5206921b1c195117a14d21a4cd1909f6435a190c3951a790c2e1b888848613009409a813b016255c217dc39103610b5e06f829885034084262901e83ff07fc1408a5b024e2b22140c11f02462d020ffcb271546048462c405f8502) (ReplayFast.packedGroup 6 0x10b42ae818f0aee15f449b880518aa217c3d187b50e0611cc360850d09c10276a4085730b92214c04e85cb01b6035c09e85c1069a02cc05dc0bb038d02762e494810ae60f440639189038a0d340aa815b03ba02740d580bb0e7300fc07c43d187a21ce4558832f15490f461e8873915622a9456b8a850d4a0ab41c880b7289e507a429cadd15722ab4197836f055a1ce492b80c710ca21ac0e2879b0e6604fc9fa8852928f15cc23f85cb1bae036c07985c08be3251c1b143d186ea0f422e5c5550ae617c405988328b9315cc2e585c9016602b42e380bb038917262b985cb1336172405d85c7013927b631d87e693b33ddc92b49b395762a4c55e88d114e1266e1c6812f03550d8e2b986dd288a155c8e5948d0e320d8c2e849478ae6065438b86d90aae0e548e59461291a1744094927f06c624bc38c898291df14f447748c78cca2832412c8c7145510c62ae882e813b46241ac809d1065008601094d4849310c412446ad83f6012c02389308b67155ca4681b129d602220fac1f50bda010c11a4477845217b2151c233046e0104044420381c6080c151940687ff08fc23b42a381c6080c1519481266227ca151c0e304064ccc071820307fe1c1438880c70d5a16cc4d9867107b20e141dd95af05451ab6ad589f3075656bc4c445b3925223aa1ffc7110e0a0ebc1c29285128e19a433891d30cb633fcad5855f2b5e16049e68807144e47044ec421980a627b49c042038406038c2d991430431080e1018bf0843b46144124083810627ca101cd3b2902038c1d88385079a038c2d987050ae616f469c953907620e143568fc10cb6080c7618e450cfe0904137821d07760934ad783fe8433236c10c45b38b66038c9f380e309661cd44cd4d39874a34e22d9c0e30e220e1469e833d03da45e48bb83592ba609c42d9867b294d34f607187110965020e0418a129a771c1410c4825a81a209269cc3a9140d34de36795409a6b47fc69f82709a63306c11f821d041248146ef88911f920422693c3850caa349c9eb4d2d8e0e311a68bc4ff1a2d34ae3838d1a9a5313fc6164d27845609c2692c47f0aa614d2457c8af09cd348e2ae93fc9a3f18840164d1b96be4e6c63c4d178e0e333a68ac70715d9344e8df860b257d343e3838ce09a171c1c6784d0989f6335a2cfc2290b3e09ba683c4fb19ed34168ef86f50aa651fa23bc21308ee10141b54d03847e0e1494289470ce208741384d0187b253b4aa84cff847e082403388911f920fb24d9c23f070a26ca4f6c63313d90a8e11f827b049a08746ef867f1a7e41ac82282a3211111de15e821508ed32fe29f9058990b4e24aec4c59813251ba619c5ab238930c60f7932c915f121436a44b788fe12dc4578088896f010c01f84b6915f01aca02421b8436138a3b9c1ed115d015e0ab805687ff41ac82d8773213d080e1c285731f264e3c0e3815529920ffc1014c2b993e2efcaf98aec945b28b45a04c1d918a2bb24d9d1d3136609c224bc49722052fc6a9180e297c305cc7744bc780e201a411b416982d23ba477f817d1e092f160cc91fa975707b474a91aa974b25dc9b44b798a7a14ec56a405b8d12016c3364a2d8b0620148c08a2d0ac248c46098c1d04ae308a516ca2d16f12d0654c8a8f0e562a7a593c2750bca09ba584c53d0a7630c2461c241118528b65bf8b7304ae29aa071c5771242038a510c6212a95286e2bb849a93330ab408f955c81c7038c518477b8eba476c68c40e3933228840718a1b145a2c2432a838b2a7256bc4f1855f0b021dec5274a2d8cb6038ca9c8a2c961308fc1c582711d9654f20f5c1eb212d28fe4818716933326642bb84712b5e428a4ccca3f09da038c4cc85770e2e195450d80e3071615cc5849549299249dc4768274961315cc50d918915930d6440141eba3fa07aa4ccd53913312b1e9559232843308644f94a3f944228fa52dc729148928fe35690ac9453284c3328a449443286c51095cb14512886880857708e256bc5104a378716380251ad441218528b6ad78962809f0fc42f3804e945315dc38b4a218a1a426250dca312b5e038ca9c8a1b0ac256142c080c7100a20448c087330b0a04fc50e836f0d4652f45128a45065a034ca598a12943727cc50e80e313c654e4522855d0b02201c40887530e66523c3519481138527ee1ac8e44939b157ca4e49c9a71209ca24bcff3092e43d203fc23f00fd26d629f853b169126ce0239276933715dc286899a93630cfc1f39086935f089483249a5934a102c88c49a5a11a106478049a38332530a4cdc13922023f8c3ffc7ff13c2273408f8a1a933328c452289f31426034ca3c4997948e118c521499580de47ca4c7c391035d26262b09582930f0f9c19f907c93074e4c665497b8c5625ce04c843287cf25cc1f38c7e92e70f9c4b9415f82be055c0124973956e0cd4627491d99c2318c569825719ad0c361998c9085d3327c1998aec84c3315465d86a51965038e356830d01c61784518826105d216fe29d8a4085d30e7c7e085bf0cb6291451286652a76284a130c26101c74404071421985d22912071ca3f14620c3407182190b7e289448e8a13147e3284327c80510be495c52245bf99420be42df8a1d06de25ba174c5bb1425086618688f90d56038c5188a3f10f21b042ab8391035e0bec09482e905d622444b9815f064e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a36aaf86ba87c70dd41b98b4a87a3118c56d43c7823e57b217bc3811ef6201a16ac37d0eb1028e2318cb0813b028c3858c2901461c2c04e41518ac21cf42be8145100a2324648409d814602743c487291961027604e8b9e81c718d431d87fc818b17e43e58191085a032c32e87a10d261b341f18841088618fc96e40a385aa0f4406284c1013a2c240a880a305ee0e742b0858110221ccc1a38c2f182e15840718c47105e2f3a071c5610b02201c8c280e3016e311cab3863324cd0bde5848b7516fe0e7c2af8581105e201c4088b61230a1ccc07180b72ace0d1c319926716e5054654f8a6b073e157c4b195850b02201440388112302461439981bb00ba0012051cb0901462df42b0839d02a1028e0518a6a818b0b54062853b185d03161e383d10d1a0e742b082d50b0220443998347182e0b5461782f70bc21a341e383d105aa30dc1ce85610b0220148c081bb0282561402e88070fd61f2c4e689630bf2064421687a10d26249c61d84fb01890f1e16a8a9c85ef0b5417b853f0a762c6a17bc4c105aa0f44346839d014615840a8c581100a201c40891810ea61ccc0dd83c71645028e1ce8561152a222c529853b139a1604ac28805100e20448c087530e6606ec8b395c5003e040c02e81510062028c17b468d85aa02745be449fa3221a3c052c84311e2029405186350c7620da062c53b019619741f18443018a18cc04f8ccb12621a8408b849e878f0dcc8b3816f29790b5604e82d50a760f1c1f2c5bb19a50f1e29d8bae85ab0b541cd809d0abe258c2c08665100a20443998629078e0f9422988ef19e10f962af858116de1cbc5df43c785aa0e6c346855f0b02204439983470c5220148c089630cca15dc1f2845329ce0f1c0bb8c690f4630121f2c09d17650f8e1f283e3106d1e8eae587a28f8b23e405b887d12611e8e286906c8bef04fc0ab818503ba17da3c6c05703b91a363d1809d0d1a1e3429d85bb15991e363d1809d0f1a1a36539853b0d1a29d23d1c09d13651e36ac280d315b51cbe1ba88071022461439995670dce22e430e83c28d6f15745d944739902510c5ef4431957648c463d43d198520b56654809d0a76157c16a858085fb2bd46bf8b8085ab20148c08b9f245e32c2163cabb158a20bc54041f78a7614e4567415d8666007a06dc53b07a1027604e82fd1435027617e80db013a30bc669855d02ba0b542c0853d0d7a2ffa0aec55d01c61f54ad6957b19b1027617e80db03ee0b1c04e843102ba2f2461c855f105d057629d855d246a20443998c4706ea20bc8758bc3073e273449585af076a0574360936b1781027629d880b0d6e027423987c4813b0e6c2e4809d29021cba35bc86b180d172e5e88c2306e24b0a218ca7d152e10c454f4473900e4614201d44313fd0b1e06d82fd03ee14ec071957b0b9252041cf809d058e100c3d887cf0f89100e1a38c1321d63062163ca9f15322a3c2018a90813b52042e4853b013a202c163855f0b022044399834721d6312a163cc6b19ca324c19a836f09f658220fbc4c1058e11cc42989370a76157491a8807230a07dc59288cf160907de29d855d246a201c8c28753100a217c2168d4f22ce4fc45e888e50232258c4e6948903ee559c32e86930f1a27b2239c80b0fcd0b1e26082c70b9630dc29d855d246a204439986b7164a11cc1ba839f139a24ac2d783b502ba1b049b58b168d6f14ec2ae9235100e46143a98805085a13040c7916727e235fc08c8c472ace4a343d1863b0d221e7c41d86a68b9714ec529888b152e2a7c0c7855d085a258c4e692350cba198440288070f461d4c8c2869322ce559c94681050c7612442e542c7858e202c5a8853b073626846348cf10abe160435b8806843b0e2c10e42c7873614ec40582c715ba157c3198918926f2f2461c91af1639214e53e8a53235e2a7a3f3cc0519e246bc5a845f185422a2a239cb2521d62c6217ec0db0e16036c17e84730be21f9c6178cd30d7a27f23f3c2fd0be2284c29d82fd08e6036c405855f0b0220443998c050c530e6c43245f18aee17c217ec0db05fa30bc31487e716161af45a247e78a7e1f9c4358bf88c532d24314839b0a7e214c3f3c53f0aba1f5616a85808c532974566853f0c510bf606d82fd0a761f9c61b855d246a201c3a987d4910b29f46a78a528fcf14ec40587e7161a21ae1b882a11109219615094b885fb14ec06d82fd073e30dc32a82c716a2214e32a855f1342160440387532b8a027c13981ed18d10b1e52f818f06e6157c4b188850b0209fc402880710221e743a9873322ce57141e1809f058e499c55242fd872614ec06d855d246a201440388110ea61ccc32a880b05fa195459183930dba15cc0cb95c527e2027c13a8241048610cc6928c3a85fb294c0c7837322ce57141cf89cd0b5e027c360832d04ea08ec3ce82c705fa2a3c9858a90901714ec34647e792ea30123eacb231a9e2f3a397c947130d172e3c687e681b732c46548c290aba036c6558577093648d416ac2d51009036e2bb80db0be228c2239d40301c5036e06d8ca887a3029c82c40db985214ec5618573167a32c42ae866501b631fc99e80c71a461f543978753101656a46bf857d0caa3154a7288d881b714ec1d48665102a1c1459e818f01b623642a987b522aa31545f795a906f20ab4a1240db8a760ea433288150e0a) (ReplayFast.packedGroup 6 0x160c3028bfd28ca3234967875f08ba4f9c6314605800e335c569809d0abe1c1439a91570caa2d24343868b024218143278c8d259e1d7c3a99605115249ac631464f800e1c1404e9127272619b22c1c007013a54645d78ad30e0a160a2aec00702a2027425f9519175e2b4c2af87050c9e335c27d857d0aba2012327d519175e2b4c2c1d13318c601e45a4948f0ea215768c0922f19a512fe0a88d0f000d016e02d868a85ab08f416a8d4e84234b649674151800e1c1404e81512aa6054400387070e0a084404e445d875255d2108c45d0aae51146aa8651042247a499d83ad07aa472ca0480ad00f21aec44d947f2abe03bc8fa88be8423296c4f94079a88a194439a86ad1aaa192c03c8387239649fc0ee861f0422021411a445d8abe33c438e8bbe81370e2436e85730762065c23f91330aa6477c37b85350c9610cc04c809b267a1a620a8c0070e0e1c1404e815108ba29e43948ada893f346c39e9127028a327a0a8c09d000e1c14383845d02a20aca22ec55f2a32548c7c98cf116be3044063842d08c619946a790cd08b90ace2af870511ae2c045d984630566561c5db918301b632fc5c68b6f013e195493342b38712450c2a9922116dd05461d480070abe1c1c382809d03221ca46788b51093e242c159918302a2449c634449f871244cc8a18c69180a523c1bc823d0e620d2c15694651921124629e8ce087cb14fc5a44007800e30bc04e800709220f94a8c8ce08923001c61780070a7a1244232c46519a512461d488150cca334a1f2c3e5175d119e2318c36800f1cbc003405b9b56016a159c467198100d654584fb1811001e003803504060acc50a89f7105e1574507448d988e510c5e74439949e510c4fc43db9406293c8d789e2856700d432742a78aba476c44541058d6e1602046c439177d00d604e84c1054e0234276874b08fe00d424883b10ae63e4c0e38155214627c42e380f520ca009c78784170f7d00d629d808d006a0e9c4c480d307b50236153809d000e023408293e7097e1caa082c08d054e02740038105056510e6a218b6e8567160c402885f24ae2eccaa995230fcd041629d8583100a46040da848d11dd02362c18807230a1d4c153809d000e14ec1dd84c1075a449c8f4808d0e562c8c0c885611a9e243c44288f12782210c8c88fb7087211048ff87a1020a43e2046d4810b06201442f82b30b06023440242a78a760a9c01a83a9102a19941edccc109fe2b6a153c2a7013a001c1ed849f0e564c8c5be472b8b0620243a78b7d076215cc7c9938f038e055409f85c70e5616f49d281dd16820cb48cc960a8e57160c4038b23121e22140f78fb6893f027400382a707b6160c402885f24ae22c424f8bb319e215cc2de8ce30e5631a2458d3231765127e2c1880510be495c24f83b10ae63e4c9c781c702aa1f9c2e3808f010e07bc3cfc9490201127e2c1880510be0aca1edc5830a760f6c4588805230215dc1d589d729ce1b0409f84bf093e358c28684e6893f160c402918129ce24b402e853b07563f044eb85f9100e46143a98a9d2be60504489849f163112fe29d88b1036a160c4039185145a12fcabd879e91632a7caf98c228f3f14eca218a8b2be62f0a25fc583100a4604a73892d00ba14ec1d58fc113ae17e440391850ea62a7459188b10282127c48743db8a760e9c2c18805230248bc0a88ada854f14eca4082a709da00d42af83a9137e1604360880507b612465d484ff14f10f6e8c095bd29cd0a9e04e8737054d0ace92b8bb28207160c4038753100a0e049e095ef0f3a040c34782cf05650a9e2c18807230a0274a4083ad000e0cec153917707b6510c8dd8b6e854f027419d84bf0b05041615384910d2204143cf8782921f2a7c9d58c18910b160c40387531a9e22149d58bc0897f20141d683cd069e48ea246c3a702a10f6e53d8b8f27562c0a003c72f000e027401a853b07522054332855f0b0220143889519011a2eca01acd291539001e04e800708be119c2318c2d0e2215dc01a95190e2214ec2bb855f075215fc7e08805100e196c3a986870d121954325848d0a1a183430483db018e203c5b48d4f15ed123688384531745001e04e8711000e15dc01a4007813a001c38885772a3242b428691430b06201c3a9880510be495c04680d196d6353c57d408d88a641e2003c09d0e2215dc00380358aae355499d84bf2159001e04e95190b06201c3e58753100a217c38883890a7613042af8917091a154c899914323be24544428633085a361c22180351162243c0c883ab1a42262439e93370d2602340688141000d243e57893ab16e522c645893ab121d245e2bb87c08437086c270478b81523a2a327c53b0abe193c2c040078f16001a48acb1d1a9e2f2247cc55d11151d2eac9874b159523be56d8a79245e2a72474c3ef09fe32f2472c70b139922061c888808b5f0e7c2d748c98a7e2fd2445c53b24690d0e19a834290fb0de44cc44ef89de24fa12ac3b504a913e626084f890d713c448b4311874a0c421f7c70b07dd214e1c989149083080c5254837876625f201cc5d500711ff619e86b88fab0dcc49d47a3873a23a2386c4f526410c460a48310829b1c1c0a644b58e1a12d20cdc38b03351d661998c8c813b1d646698759013a11962328cbc8eb30274397c46708c63302010c335004212ea366c4631765)) (q (ReplayFast.packedGroup 6 0x17e068825700bd160e1d98299290e084c05044bf816e214a0d9c3b30aaa460442f952f124a0d44122821301421e340d9405f80be001a100c0a10d5e1aa406e8213113d017e29d85770756017c38b820111b257cc407959b1f82275c063813f0cb61b04a8b8c7e8403472c05694610ac202841008805111632c2100d18110be0824492405f8aee41e402f8d6311b21f0202fc27b13620be410382a920ca1e0c076805f040218046c142eb86e60bac46494bd0ea205dc47a42fd8ea62e8457a91b305f910eea97834d23810bae8b38373119205f4a5e42e78f02119a068c57704ae001c06884bf05ce1c1424d869705d615843858c7f0c0a56a2175c5771222214c32a915722aa17a42a985bf07ce0bac35580e50d0e03dc286816885cf10ec173855f0e5e2dbc6a78b0085cf10ec068825705cd10ee003857704ae040c12b843b0a76157c346880710221d4c3998b8d129a0bf221dc00704ae034425f858310a6027c2b0853b0876572c2df85fd0afe222c48545fd900a201c8c094e30ea6539c0b781a1166916fe2bb850d2b2641fa21dc0070caa24443718561049a14ec13d83e72106419c1528785105216fc4028581087647fc83d45bf849a460442f892528ae088431195bf2101160e00385770e2e040c4d844bf81a2095c0038577067e12fc382849b0d2e240c3da85610b7d12fe00380d104ae0cfc1968577020617f4173c56105ce07ac4454103947e040a173cc91196230145a8837d06c107ae2b088050b06460459e8bd51669040e83c82c304f6093411f81ed07160a9440190531a7e07ac3c240d1800e095c1738697097e040c02b855f01a21cbe3a988070d19034629d80d1056e118c4b188e50cb61b04a3141038d2e0ecc26081030766081ca9d8c1b1a6e2884334802c8d2f1c2c5cf44bf865a130425f80570bfb2dbc5cf8b01073e350a25fc57707661c5c25f810382062efa25fd07904f6093410382a520ca547c3c142e7800e0b9c02b856104ae12fc2ae84ff0e1632922aec7050aba1ed42dfc70b17de2cf46588697196515763858b3d18aa157465844bf800e0b9c12b872f00ae15842bb85fd100a16fc25f472f8ac214ec395888b18d232c45a883ab134117f642f9181076654bca738d21124a091c09f86c1042a02a42fe80ab03ae539428689608e572014392c85f2302081c49240578dba0ecc11f839310a6000405a80af01ba00945e2805685cf001c12b82e70aee126c2b082070e4a222c3f347258aee126c4c2880485cf15dc24d953e84af001c173825729e62efc38c9587075e47a438283d916de17345d943d9875e4e948f48387087a34c433883d88e3b0e1cafd927f03b9095e173800729e60ebc8f487050a76095c39b87191a0e30aa12bc3af23d21c149d283870e6e1c6419e82570a761c7434c95f3189d095e12b871d0d3217aa38ecd31264d1c661d791e9070e57ec93f81dd0d77082406e8d8b0d6f19e414c46998ac200d44178463121517ae1bd814d0c823022173c00701960b9c2f5469788c6036a2f5d4f311ad127e112868885cf032c173849f000d160e402880723021d4c9188d4f17d1127ea7983ab0e0a14ec67884631a2e127a16ecf9705ba18cc32b80531c62393c04780dd0bd5032e00382e70b06032c348d4f31605032e2b0858305ce032c25fc88b16a1032e2b08805230248c459a8007075e2014a97885f23022494123824506a208ec25f950d066e085410988052302539c0a0814310be3484a2b892d0ac248c440387cf0a7613045af8711039a04e402b8025004e2cbc2fc83ab03222d4421680cb0f421a4c58983770696075439288468b07001c17385830abe11f434688070ea6353c5b7468d91162eca328cd7f1a9e2d8a23ec55f075e14ec11f847d100e1d4c6bf8b8d29be2efc327c65505b9184e38891268b07001c17384bf0ac20ebc2df91812a5e160c91883510c26222c64846138a76201c3a98d7f1a9e2f4c5f58711067a53ea2dfc5610ea220146a7888b1809160e00384bf0ac20ebc8c0885f2a5e54344928247066e08542c1888b0eba1f9c67187110c19160e29d88070ea613ee6bf8d4f17b512fe2b083af047e25e423ec88b0eba338c8a18cf088cf0e0429d8612869305141d183c685cf1c1c00384c10dc60ebc17381038abe1f9c2318103105e0d24589410781fa03fc01e80c28207157c29d842d08c6222c4178805100e2c4c5b7918110be1d4c8c29489031e0e04a6583ab2a5e539c69081a323221a44083847d047605c408142e7a2d20e141d782e711162d44a858bb285cf08fc4028807238254bc58041518e220e248ab8655228609c42f482e70d1a349a04ecab7055a2aaa003c151185e14ec0a88a13000e05446968705013a546423381950aae51146aa91e90ca20eb48e583d50e32502403c86bb0d2e156454e8b7d1842305c25f8c3a88cf34b43828389153a2c8c5be8467179e353c3a89181259e519461044678756157c54e9143187613ec233873d2306051460b9127184105460a885bf0c9e001c3828151120e1ed404e80790c9e054429d85832b31193eac581508c0b4b6491842639a9e029c13142cd86fe19046a780a70ea21d5c9cc879d0efa0b322bcc087046915762319182897f13ec4a94151897e054452044bf813a12fca8c838902a2001c3828ad3175e06442ae845f0af2) (q (ReplayFast.packedGroup 6 0x1c1401a8007000a113c082d5ad075e2ebc2488203020a0b0c5fe8ce106fe264c5a48c8d115a532c0a28851254e23c4af586c90d8a173c27fc637107d12465a4950b19c1113e8bb8baf0e0a1c441e7d5ad0476080e3a8918110be24b46e19456806b00d4003800503d71c1ca798ce0820b56b411d403581b600145698005000e00d41d791e907ca00d4003800500460ebc8f481050406157c2c08805100e460442f8753079e2ebc5fe952f246224941238b3103d622b464443cf800a001c01a83af23d2157c2c088070ea6449c11dcb491afe318a082c0230abe06cc4029181020a157c0d98807230a201442f9181075e47a4ad680230406130417c8bfd19a62ebc0c883ab2a5e24b4a2b8d210476198432e84550f423384349837f0dd21e7431e81d50ff1080e2af83af047e53cc0d988052a5e2eba06dc005148100d60028a41000e008c0028ad30e22001c002855f006a06cc06d871919b234245d795f3191906ce248858081b745dc0028711100a2ebc00280070366247201ac0050abe1c44ad68581100a460401a80db020b2ebc9188c8c81b7157c38895ad0b02201c3a9880522ee56b45a4885f230235fc5c2892d08b6515a04dc781175d00d66698005800a026c01a84ff0e162092002c007000a00d404d94f30ae619143838996813700d404d80db0e162b0a06dc09b006a0414003409b806a13fc48f820309fe001401a8705000e0edc2af88db01360e241e7955313c60e246a780db0eaa338c3c98dbd0c6657d4a32833d0d42325c43e8c6e840713fc1018a02806b13fc4e784ff2b5e00d427f82030a76160c2af858110221ccc50183710b5e06161998a24806b13fcad7803481a319c40eb403581a20014003858309fe00d42ef853b04060edc63f93cd0cb6113a01ac2030ae600d42af882f149d00d65f7853b0abe1604404874f076e16f49d281c7006a0cb409f818526ae17ac0918bda8bd733dc2f58bd681a3034427f8203000e14eca79808e81a313fc06843ff92f60ffc2194583a902001204dc7110dba15cc0cb855301365164325892e89ff00142b98645000d10e64088733162605745f4408f930256a202fc08f10a5001602f800514f10806050820101ba355466586710b0504ae098812b0b050b1e3a9805c800b001402f800705571c2c5618105a9e6345202eca8b1a9e2992002c05f020a0aac0028203000e25ac1d585610a76160440a865b00ba0b1c5458ac306e225bc4e142c78766113a02ec8070ea626f46a789b8800b080c29d84c112d60eac2b08581102a26241638805100e20448c091850e66539c02e800513a10aae1558007020a017c1e884390ac214ec2c088050e4a2b0c1b8896f156d10e65458057097e214c04f853b0ac210e42318a5f1962185455844398b02201c56187532b8a2992155c10500be14ec155846300be2b6a155c4c1075626242b08581100a4604a73805d10221ccc4039185102a2b0c0028aec820b041402f800729e6080c2b08a8b12d620bc4e84105800e017ca79810507a215844178aec820b2a2c1d78561047e0f64a9788051116297ca858adc819719aca6740938e0e304202fc09300be247c003809300be0ebc4f788da8127017c082805f13e6017c065809305550f6e1d992608127472c1ca82030aae39940498805000e46042b0923110022892155c80523021584918885f29ce24b4a2b8d21027e031c32d86c1100e461402f8203000e545c21c4257a9e6001a0f5c71104161832065c05f019604162af888b1489032e02f8203100e1d4c4f2805f0406001c065872b03d5034610183da80bf034402f82570d2e1c2c2b0853b020a028c2be410589fe3292068c05f01a2095c385857709361c14a228633100e1f2c48d8cb080bf017c08285f70556017c068800710221ccc29d860516de0dc42d78333172d18164039185072202dc25f860485570aac02f81058a761b3408245e1876606541c8823f016e46d4593880d021203948f542ab8bee204439988090e9e201c8c2805f01a2001c34686990bc2561c1554699873e22e2346c53b011a0e4405b8605a36a18ccab38bbe8bef095c02f8b9e87ff091c14b42ab872a155c1d98195056a17a492a82ab03ae02ac24286cf0f150aae15a83b30cd61b4414c89550646037419685f6828704c4095c12b0283036406e8024825b081c8678746805300a41ff40c590a2510a02fc0d104ae001c02f812d097e158429d868d018a15fc4458605073a15841b787c3192103161ce8561100a201c40891810e6648c41a382ab0bc246042c28141028615841ce81bd2462217c26094571a42158429d80c485570f9c1558bd28d1b0e742b0853b0e5615fc44587250f520d1c302cc690bc2242a2f4c6dd032a0e541d982b506d6091492a8215042602a40c9848e825b001c12b80d100be17a42bb87170ac214ec096857f1116160422f868d0c0a358c34c8d068c0b15845ee83e70c0a1cbea6a863316ed1a3605b843d0c6618145b3890a8c0b0e742b083e71ba631e464f836f0f8504b62f4839d0ac214ec2608805100e20448c0885f0e6648c42c2892d28ae24946908347027e050c0a08605189e04b4062cc9108c6325c4ab80c517d104b65b3812d04120772302c805230215849188807230a10f43199567193d17a61ce87250f5221441a3953f0c3616fe63c944317b5) (ReplayFast.packedGroup 6 0x15417b42f18d660bc217bc2f7076227bc19b830109ea157c29d857f100e118c4ef8f7f132d09d613a827306be09040f7815906490cde180855f09ea14ec2bd880510be3444512830122ee13d42af89e323062872180c00514950bf65e58d4f163d0bde0028a4b0a76026c4f942eba886310215bc0df011909de08b86b3285907ae36e81c3a396523412580ad02b225a2046c3b52312070c28c808c839714ec082c46313b1036e22b8b970d9640d2039c38727ba037c32289690a32023499d84cd00e64832047cc01288633aa046c5c305a6054c0ee883501f200fc0d6405580aa14ec0028577011e02342af957d0afe2014403885f230a036c06f8969196e344408291cb291a02b40ac8c7e820b094c38b8473215a0b4c28340db800a0154047808d196e14ec082408d875e47a404680df0c8a25a428c933b23ae042c0ee806b00e701cc35b80fe811b0ebc4f783d90a76157c06d84f50afe201c8c2853b0136023206dc55f0406201c8c283af13de0f640f5408f8aee001402a80db2afa072c129853b011e49f42af857f100a217c6888c7f04ee092e8e580ad28c20e542ab8195076a170c0ee80a103b2092c325898284ef1c5c12bc50b2159094ea01957b0e2e1b6a047c55f0afe201442f808e839714ec00280db020a2e6c61287291959041604d8b9e81b7015400280db2a32041412984f50a76156c2bf8807230a201442f81052a32344439b81cb0919094e2af8203100a201c42f91850fe6510c620925719d504161d893a52aa602dc6b2957b2c161464a3581c701ae0044180803f0f3d036e2bb80db09ea041429d855f09ea15fc4039185100a217c04d8d11172e0eb44f7808c820b55ec39b850702ca115c80640db8abe14ec0828203100a094c38880db20f1094e403918503d733eca218c0c820b157c2bb957b11321eec2bf880501b730fc2298bb880ab015400280db167a0414a8c820103d613d45a88b130b9a2d7a082c55f0a7604145ac84f5013615fc5778807230a510c3484105875e14ec11f810501362c02082cafd169a54bc402888a81b70154002810501b614ec2af957d0afe201c3a98d7f01be0edc0cb95a9047e47b462a81f90716040e72780e481b7041402a95190402001406d893d09f2201c3a98d4f02062fa206dc00501b5080606f95231a064cca082c0550a7600142af81052afa15fc40387531afe1d4c2bb927d0a7632dc27c809b17222e0415b83b3047e066c32782fc820b041449e88070ea6353c402885f0a76026c688820116ca194415a8383066e449c68e871116e108061c291c108f9041600294f301b6157c08283850abe0804101c88b19d1080640288070f0247045df41eb96b62d34587855f0c49026e1d5896c80ab14ec00280550135023e4228c2480ab14ec0028055011e54642af957d0afe201442f8c2924ae32c2047c53b011e157c0f5893d100a460442f88a31a222e5a0f5c57719362ee465b92312be61d7c44c8753226622d2047c53b011e24f4402880723021d4c4518d7f173e184c5c6408f85c232da02ac53b000a026c00280550a76157c0478581100a217c43a8d111842072e92b8c90820b326c5dc8cfb2462460423341038a76036c49e88070ea6353c27d95a9231a304206dc7ad19f5015629d800500aa026e5918b59075213d47e0866516a101562af853b011e160402a880706820ea43a991850346311c6148d7f2322045c2f78c16811f118c6748cf105ee24f202ac55f0b02205440387531afe252c8bb8c170cca31a2002c005020900d61cf800706ea4654183825311e1001e3d486192971001601a80050f12036c0038023011e015400280070136040c0d9836f047e02dc8d58c6283672ff41b88103975e32342b080af873a1f0a04dc08f000a001c5d787250f52253430d8c62811f00d40028ca880fb51848e580ad040101560028a41006a00143c4805480af201c3a9823a80ab001c002803500aa023c22f8057032e15cc06f933d01360f9436e855f00fa15fc2768d09169232a423f85530eb20e7c4d088ff0a6a13a4631409b8abe15dc38b8bfd169232a4670837d0eb20e7c3978dd280fb204439988070ea601f4ad4405780ae023e02a855f000e001401a80af10221ccc04d80df267a023c29f8b3702062c2a047c0050abe02bc4088733006a023a081c75906e216ba04dc005000e157c057809b175d02be1f28580813720148c092310e4a3232047c08f00fb2d243ac801e80af00141f28035000a2ebc66980570405015602a800508c9015e5a482eb19510156003809b10a602d40578055076e037c0e54055800e001401a809b10a6027c02b8911120626c44c3833f07ce1a0407980f7020642048ff8fa11dfe14e488d907b00aa01f2081c0350abe00142c08baf100a17f48c08431246223a4598409bab5a001c11f855f006a00140d9809b01be046c99e865b12c64f3463d409b900a00d42bb8717000e0014081809b136104160028ad2806b0014569800703d600145208105006a001c1d7800523d21c14388871919b234245d78cd304070eac13b880e820b001c08281eb8046036a082c007000a07ac1018035000e001408283e5075e2ebc64682572be644cc6844257969208ec6318c8d06f253a2101c007000a07ac1019127006a001412b83cf175d080e00380050406008c52042038e22)))) (q (q (ReplayFast.packedGroup 6 0x14acb87050caa511415991570d4245542a98655288a14ec0a383ab11461cf43af876508be21a4343865b299a0c0489384368603228c3af87eb0a760c045aa9563165d0c06451875f075614ecaef830118dd0ff665b94f3177230fc3948ce887f7001402a88d70ef2051c27a853b05fa0f3e2318d0a85fb0eac39e42f78ab62542176c33927450bae15a83391d4909fe0a4814713d509de1c1946502c909d66b18507201a45dc0b24253800a32da101cb011afe2e3208cc2b5067207b417694b11af5038e05b833903da46ac44b824103260214106942e814b032ca5988f702b1023e1fe83fb08f2029202ac0e300aa14ec129808f09ea21e43658119144a14ec27a8ca110221ccc43c86c1140618a441b8a128233015429d808f09ea32844088733100e46141cf8fc10cb621e4365809b04a6038c08c8275040618a4a2182770aae30845cb83b701be39a4a4381d884ef2e642e58e69076e037c32294870a320762101c53b09ea21e4365839f1f82026c2af8b651ac62f9423a82031786037c5f1842d266e116c6be427581c60154129808f023214ec27a8ca110221ccc403918510f21b0404d82750c520dc4a2185af065a09dc13f83b30bd2484213fc6dd04962df213bc837056a2dfca5d843084eb038c02a8253011e046429d84f5013609dc1cf853b1f82196c13a8bcf16de17a416b42758a76328413b88790d82201c8c2827484ef202c60241198a7613d465088070ea621e4365811904ee353c59a42778a7610e4650420390162f8a08cc53b09ea32844088733100e1d4c43c86c1023218a46a788371645046608c82030a7613d465088110e660e7c43c86c105862c541e282a50f0a20f441b8b150a7613d46508807230a21e43618bd1160a250437483010c761a9a13ac8370919046608c8203871e14ec27a8ca1100e1d4c589830122ce0ce413b8c0882330e7c29d84f51f82197c65088110e66202c40391850ea6201443c86cb0d8e1b0c1618b15078a09fc58a853b180e2c3447d86e9031e459c31d879d02321c8c3f2408f84a60154002808f0abe09d43d887cf040509d660683710fee16ba047c0e300aa001413a838d0a7615dc04787ab0f6246143e78ca1181a510c67d889902661acc247408f84ea0ad429d8577079e0bac61f8c0d06e216bc19688370d82430c472886308c646140478ea511310bae1cf853b10f23f04360865b05d630fc2f483b305321da44aa42eb8a763284403918510f21b0441b82eb179509d613a844f0f521eac42f875321860bdc17e444f889e30fc5ac801f02fa20dc17186c11469113e29d887919421b044038753106e0bf213ac53b101609d43d887cf19422d644ba8fba879f202c13ac6291801094e07180550a7600141298275079e13d443c86cb089e500c512444f8a760f3c27a8ca1100e21e43658437ab96100e59a8301192d0f3e52585772b9619543fb889907de1f145ac427584a6038c02a8005079e14ec04d86dd04ea500c44089f284eb572c29d84f51942201c3a9827514924fc44f142758caa572c29d84f510f21b0413a43cf949614ec2bb95cb0caa226443c86c10f8a09d20cdc6dd233e066c2908b1084eb07b419c9267146e2c1c05a923326e1094e0718055000a09d4129853b09ea328440388790d960e7c2af8c9f230a0dd44a086e90c3a0b42129c27509ea094c15a8a4f0a760f3a129c27509ea0eec2bb8253080510c642481530b8e0232201c53b1942201c3a9840307162d7c1b99167034a07b419c8117013e4dba201c2b5079f32844039185073e157c1ba894105a21a841968d7a8683088490842758abe14ec5258275068233ec8758c9a84eb0f3c2af840304ea201c10144038bc230fa1e7c80b19d10d063d587b10f9e32842c0834119f63dfc5ac4341816e2d9cabf4275a30a1d4c15a838b03da0ce417782ed0d42045c4a0916716b5038e02a800501c60d041e78a1d0a7613d443c86cb013614ec65088110e66201c3a98c4f171a09d45ed84fb0c522cbc15b8c1684eb2e341da8ca1100e1d4c43c86c1077615dc1c9865504a62cbc1b983ef034a0cb404f8274879f31cc1a0c53b0abe25343d887cf06de0cd4445839f05a213d467440e380aa14ec00280e309ea32844088733129a201c8c288790d8e1b0c1cf834112b221cc1ba84b5029a510c31a863b0e361e0c152880b14310d0602a853b000a038c27a8ca110221ccc4a68807230a16fc02a800501c613d41dd857704a614ec27a8ca110221ccc4a6839f1f82196c43c86cb06823144a9d88dc8683093429d84f519422044399894d100e46141cf87cf10f21b1c361855f06ea12d40a686e70c6a18ec1a0871b0f0620ec15286a710161dec595434183a6075426588b681c70eec2bb8717112a31cc071845f073e157c29d836f29aa33ec32d88190975038e2af853b11ca16044b185f9100e20448c28733129a250c63a837521d61ba407186e683971ed436d405580aa072c51842f78d8220da0e5c05505ee001452584f5039615dc3888d55066f221ca304325a2ee28920e5c005149614ec2af84f50afe201c8c283250396118c2018996864b0c942af8a4f105e280a192c0050397292c27a853b0136292c29d855f0afe201442f8d11144a27cc8bb855f09661f4c52281cb14250c063f5875309ea14ec23a81211152522421b849885ef) (ReplayFast.packedGroup 6 0x29ec6a780a71a8618543a8832d2a1a2ae2157c38f0dee477c35886ab01ca02ac344828b8c120a6213ac37127a211bc2a883cf15da0e7c384944310a2217439983c31b16078c19683e72a1a29e20f8d4b307cd078e1c68de1025207860ee81b0836f2bac0f08ad3153a27140db828b137906de4de81e304ea0a8411e839b13a226e42a7870f0a9207c46a58633036e477c1c789c083c70abc2b889d10e1e0e54a228d550a2213cc2d981e3138e19f44d242af937a0a844dd8017139507860f082af15762a0c54a87090d7a2b32157c1e1153a2a2c561828b8e12072a0f0caeb03c210045764263954a2a8c1fc8aa683c32bac0f08abb15062a5453982a1002e2b320f0c1e10516153c38783cf14f22aac54e8263071e477c3198a6503e22a2a0f0c1e105172b145468a9f14f60a8400b8adc83c30f3c53c846f03c22a741d3828b0be22b0a145c28b15022964053823d0a9206da145ca8b14ca08f41a041e18e1e078454e85f104c72a0452c8d4f0ea246049178abc83c30f8c0c883a7058e224c5408a5906ee08f46a78263078a15b43a887310c6618fc31c81e10696460442f877f0d0e0ac4157892d0cb6033c064828b0e061c9c30085a4858f0e9c1b783bf058e1eaa1f1ca9314fa26a452943cf8e1e11bc16f83eb0b3a15bc28443c5814e50cc6a7438386e21c24af141cb8a8e072a1a0c549014e06dc6a54337a49a50d2188c11111c10c0619f823885eb0ad417a42fd8a92571217bc3930cae019a178cae705a713e455b42b3847e0ecc48442779e4a241444742759372029c4de424ba4ae2b6a11dc32d09a5072e150839b126506ce1cf8e1f28ae0dd431683c50ebe576a09ec13f0115026e9aa8ab880af5744a75816280ab01545948123168d015608f812118bd000e04d89070006072c0d98055027a001466e80571ac6318c4d58c8c80af000c0d9805500ad06ce00181cb013601540d987050f12241c3da8079148106ce002805519ba13d429b8577120e08ec654824b05d6572c0d9424b975e22ec631423b872a1c4419b86f684071c4403c41cb813614f402a8ce082331e5c188409b8232000c04d8055039604f609e87888397026c08c87050006015400287890406290208cc09b00aa343a04dc00301360e5402a81cb0476092c27a82f710f2201c40886c10d961fac3998c8d05d6335c41b8119185e18a45fe41c38dba500c0e1423b839601540028cdd05ee2044399894d18c5072e02a800519ba09d4654813d8e22555204dc13d00060154002839f0abe0eec2bb871719ba13d404d82f710f23f0440388110d821b2c32d91850e662ebc6708c8d129a0dd44a09567076a318c16886a10c660e3415a832d0d060d04177413d800604f402a800519ba0bdc402885f195234448bb8c8c827b001402a8cdd05ee201442f8d11191a01540028cdd01362ebc48e805781462902001c05507ca000c1dd80550f1201545a4800500aa000c02b8cdd09ea0bdc403875322ce045c1b988110e664b0c9f883ef065a08ec64682f119ad015e5a48cdd07c60bdc40887332586201c3a98d7f27e2461427a839f10f23f0436186c7027a0fbc1968ce1191a015c37382b5231e2ff209ec93918ca053437386231035015e1cf855f244e32840a688070ea64b12001c05507ca015c00180550f120154a8c8d0e80af01541258057027a32a4002857709ea072a09ec05719522d2417b8807100a217c688838319c2406c646405780ae0bda001c24b04ee1c142af8055136a343c5a48baf05661ed40c784f5027a228c3af876719ae1d4c3f58475024222a445685170932112c00142b38756577c631427780aa0f94125805504e9072e38881ca84eb0bdc402918111462eba125c00500aa3372049c14923450156049870b00a904f60a382fc81b7052436591a28147170c16980d7027a1704050834f016607740ac941881270acc02a8705000a024c06d80a32aaa32dc2bb89210dba472ca4684f9015a31fc0ac89690495028e00280550566036c29d82750d2e55f465b81470756028c39e427580aa001404987050406292c27a853b13e6051c1d589670e79080e6aa83950aae15dc8f493f326760f548e5948d075a4854a0480ad02ca1b5c03c889b243e00acacb91f5201a417422b88d481b7036c00280550566024c2af820309ea157402a80052a32024a101d519196d036e00280550566024c13a84f50abe157400280550566024c13a800500aa13d42af80930e0a15dc1019133224e141c13b84570dae036c81a88a30d96100c3af420389ea14ec101857d08c62d441c487050a7613ec3a891810f2e228c5c6831128ca2e5a101c805100e46043a988a3040509d665b83890e0a30345dc8b591a9e1d448c092cf28ca326a049c7050aee126c3bc84f50126554c2bb849b07621c14162853b079e34aa049c77909ea15dc24d809311ae051c180827501261de418088d70aee126c3828707114631e43b0879b062247a41d68c9e8603235c38388a329ea2d7a159c00500aa0acc1fd83010e0a45542a991570d421954a2283fd0ab614ec59e8cb3031e04846c6870d28d210d43de87ee87fb0154382952287f71c14a918cb68603015438285772a46126a159c3fb00aa1c148aa85530caa511400285772b2e141c1fe82b30d2e051c80687d124662cf44468cb28567015438291550aa6)) (q (ReplayFast.packedGroup 6 0xcc1cf810d1d5a337c67a81cd16ba0fbc6a5875105421fc462180df076e024ca4c813f25de466a049cc9d29f233e42b28092839b1ed467a83630dae53e467c8507281213c488e410d814a02ac0f58cdf16ba353ca40875b00fa1ed467a818f19f2159423a88e719d9029638280ab021a0e7c0528ead19be350c5ae40a581560e7c0868705032e01f41c786dd056a0ed470d81cd1886037c92a824519be2d746a1832d014907361cf82a119be55e45ae410d80fa070c2e483c4815732e403e8033021a02ac64e825b0e0a1ed415d41b7836e2d72055c10d0066073403e8c43049e355435594450156032c06c80dd0326518212dc37104b5093e1b8870504b507360ca8ead00fa0e3c36e827b077207346aa944528c2472c1608266839b09ec72f870510ca1ea442f925706e207341b08bb0821b093c16d810d18850b6e127807d0aae0e546aa86b10d56310c1d985e901ca0b6c14c80dd03b10e5603e824f0e0a2eec30d8c42802f0a8400b42db81b2521a127c3fd1775084611e879c80fb01f460741b784220fba03ec07d036e00cc1c487112a32093c16d85530dee1a841ca8b2d171653dc630439580662d7443e878f0f2a460439892cf1a9e2eb216dc24f2a3200cc15dcb5d07de1d448c082ba849f1c44a8c91e90aae4cec74d8d5507aa0e5c08b86a1065a31dc1bb82ad05b61e3c621823d0f3a06445dd407d80fa32720dbcc0f18ee32e40db807d15d632741cc8b5d049e337a16bc3770f22514c39f42bba59e2eea14ec13916a63f720dbc1b7181d073660f87b9191d06de63b807d07c63ab419f81b7039a2bac16b82bb0e0a3554a2286af0d52192c016861f05390aee1bb81b705750b5e16b87051aaa1a8465c8bbb19ea327409192cf2a02267216bc377057732e412dcbbb06c232720e6c07d07c63ab419f8403036f155c36e91cb291a410483383c504b615cc2e88503210501f6170807c804b081c06f82d70b8625a43a38153048a009404380f901fe011ca5f407d80fa32e2056c3ab015901f603e86490862081ca8d82bb01be0b5c0658747267a196c334835119ce303ca6a8705039a31dc5ae8ced19be33e40db8cf4857710c403e810d873e303c5ae8bbb19be15b46a78751015b460442f892d29ce031c09f947124ea04b203ec4310766081c36e81950aae0e5415b83e300fa51848e5810d2aae02b437d82bb021e495421985350aea136436886cf0bf6188411a80f701e210d69778fa68863546c2188434886f15b437844359972303c621839f05422d746a58cde8863070c201ccb91776310c60783fd8542005c67643fb8e0a4f9a1f7c8ad1a9e33521f2c4f71999093e0c78371023e093a096c3b302590f8e1ca855728921ab21e2c6d729f200aa16cc39f0f65093e2a480a72bd21d543c98731065e0ab416c824f1a950efea018b5c83ab074c0ea879c86971b2c55b405b8cca016a195c37b0702295217ec70915d90b3e32082cf28850b569c39442859f381442c426f959245e20fec1fd053102ee2b980ba836f063c9e98475174d0436a30948d0766555c947810d040e0caa02dc0d30fad00ce575803300b606dc38a9406836f06dc4e742638e2a548a0dbc263070a505438a846f2a4654847dc835914f22bb4532826f10861d448c081b7153909be04f826f04520402143c4cf15cd098ea0889ce80b700cc57589cf15a6016c9e88a7900b6185c131875100b9098e02d871527ba0eac2b683511f7211bc1d79181037a031c0d9c29500f3088c07f405b95a6273c125807904c61c5423782871f720cf402d822f01fe0404af0809101de279c2a681b315d9098e200826307d50a1e2a8825f0b36098e537856f09f229da03cc24b075606447dc871508de0cf403c8287059e06cc2ca8a65153a2a2c13182cd847a0b32167ca67155a2a7c54682d515710a1e7dc833d07560fac2b78a65153a2a2c13183791a9e1d443989181032208f4917834b055a2ac203ccfb9067a092c1d5856d0e2a4ffc23785510b3615bc03c805b045e03fc06381bd0ebe098c1d58191153a2a2c04e956080f301e4284424b86763ee20d9c6b90272299455588c51fd6049c570403395d600cc0d98ac3139e4f4453c941528222bb4384839f047e54fc532824b07ce134c3d4843b0f55092e1438f4d100506ce5698ac3139e2bac0199411282a0e7c0d98aed0a8e0dd43848a9d14ca29e4125809f016a0bf47a389a70ed61d6c319832d07ce217476388cc84971c241cf82871556387c1254287a4ce0a1c319832d1bb10a1e0f691ab17563dc444b41b3873e5044a0a819115da151c1ba8709153a2994455839b0dce1ba442182e30c66027c9338aab0366387c16787a928ae1e748c0828712590e6e1cf87510ea6114c90741b7a45e2b6a019caeb006606da1a0c351048a3992158d56f2c050abe35580aa8067273c5698ac300662a2a13ad20924361a2a019d3d104ea00cc57685470c821c24ab391af10a229448c0885f070624941038a56806709d401941f19a9e1d441cf85b51a8500ce2a782b1073e4f442378a7914ca01743a8918129ce24b409f80c7055e00cc19681f0806711bc2a782af155604fc9e88a791a9600cc55b809d029e2644573859515c100ce06583b3040e51c43a3866906be0d44019832a858f02ac8ef42b1a7a21c1438782b1235e2992158c39f14ce) (q (ReplayFast.packedGroup 6 0x353a16cc75105a7460442f84c929cd00be1b986a3005e1ea2164c2ad065e4a0a128c377073e0c2c12885ae83cb08f40c781e484cf0dbc13342ab9a2245b43514267865e0b62132c5f30c61053e0a7826483a718a43d782c880630b0c018402f8ac214fc4b78581073a00bc0e9830684331c5c88f419b80de535a068c18d148102a652584f9144900c60a580310006034410c8705033602a4641419b8336345210cc0310586052c068857708a2099c30187170c0649f4716419ba9be0ebc1c5823f0dba0b72068c00300620b0c0a5821901a2180c0cd8c8284330b0c0a580310aee0344301927d0432467a068c0311082000c169403180621c14001800501a2345438587b50556184c56142ab95ce15dc283959714f21b5c0b2834b07c62ada143c00507ca2ba2018c005050e000c1558fbb00622b4c57691af1ac62992018c00505563eec143800301a20b0c0a59133158600c41758a7915a607c4532403180060a1c8998005158603446b182d307ae00c456842ab8abe0a1c00182ab16f215fc40387531ac6000c22742ab85da0a1c17582aa85db03441438d6305d90f9600282db15a22a1c3128ad880632984543803115650a1e00182c3029609ec06880052b2e0a1c1f78ac3055607dc1cf8a7907ca17a47e089d7101e46e4acd43e5800a0f9429d89d706962b9a1f7c0052b2e0b0c0a5827b01a2000c14382ab0e223a6a155c55f00060aac2bf88070ea6113a143c3ef14f2157c0c8857f100e0eac8c28fc113ae566c40785f915da2a2c1bf814d0dce385c31b85cf0d1e4b74418866708aa0a1c99b43ef8a7a14e457143e58006001420183e487b70fbc56842ed80060aac2af857f00062014403885f0ea60f6c176834b1a410bb600283e505da29821edca7314a2353c534438f810a082403a42ab8a7e14ec52e4257aa0a201a0ebc0412b3d041e0b78be081a30b0c0a580d100060aaa068c1bd0982034412b4103876e065c11f81f90716040c1ee40d18586052c06880df05390346161814b032e11442bb91770db2467c00183b72312034428c8717071e0f6c12281d7020e273a0ebc679114e075a068c38d032e0edc15a92550e2e155c2f482990cd60342228c00305a606f2227c05d15a5075e33f867903ae112e123829a88770ce4a59435fa26e1344813411186be044221ac8af09c50fbe1f78a608327064c0d5414b837a0acc1658435000610ec38284c11a2a44ccacb8a79074e449c570814b156d10ee21a9177059606f40018a7926aa2ada21ccfd51ded10d61c9870b00060acc1658a79086316ec56d4403a6aa2aba1fec14f156d0fbe54391af15d106f600281bc87db001466e43e580062b421ebc00314ed06f60018ae682971b2c1eb4031814e1852017c5612302217ca718585037a515c86d88ff02961144018802e87c7053c81a436391a6495a165c2cb06c50efe11b803b24790ee6a64960287431b2c59a43958d9628921c9c00315850de6216839285970b2c1bc4393898652221bcc00326462b0a1b1c00315550b2e16582b285db353c54342e3810e040216dc55b0fb50b2e0018ad310162b6a164c3710542526a160c80b15b10aee541880b15090ace0018a9c853b000c4e742578aee560412b42658d9634443fa88fc84b7011439c4243818603e20f2c54b06ee029c0f2944310a2216c3ce87310595090615683a12ac24d020f5c3a7281d079632080a704ca510a0e6c34f0e4105767f18fd102ea3ba206dcf31082a3cba05dc04d07e902ae0058922814b0f9467c407d80fa036c0f680a5015619544019267160e090405a80bb078902aea0181ea814b036c05293e70e22029603e80db12060292054d3df047e1954429915722aa1aac28e80e50c621a0c34380a90c1203cc14c40a580fa036c05287b527be07b41c980ab0dea499c13886ab048600b430f868307da0aca055c65500f9029612d80331d5a01f406d81ed05860e4c38280ab02ba0eac32a95cb1006499c121809f039a051414e81e527ca1bbc05486fb0c3e0acc11189a5014a33142b38ca283cb195412686e310de2b1c808900f2006175c0f2876d1056190c311924282bb07b41c98b9d15fe2eb45ca8e5f02ba159c4d387ab176a027c3a986b323560b8c1af931e839b31f472f81cc856701f406d81ed046a03c407b804f0a1a10d214ec3930ee62b1c80342678dba00048cf80dd0591096e06d807d015607ae32a880304860d64ae5865524ce07b419c80b5146e3a5491980a9041e0bb2052c0a51641036e0f594f303d6099c63b807d006644fc29b86550726545462183a901b63274156825a84cf01f40f583932779093e004813483d732e403e81eb04f600cc12686e30caa12fc42981b72a36027c19f839f049e420c833855322aa1c1415287851052168c4d38b5c84b7047c1bc818f2a06068c0ef875129fa09c20f5ccb9015631dc0198c4300fa19541c981eb0e0a455c8aa8d0516ba154c08f8139272633b4336850d25de19947ff41eb873e00cc1a387a910be495c5a781eb19a1093e09c829d1fba55b459641eb8a9226820e6cb33134e322a0dbc00101ba017c16482b282a353cc086c71107aa183c0a840db877e01f2055d40300f902962dd8b4e80fb01f460740938aca036a03ec07d012644cca8c8711224e00cc3968bbb036e3272049ccb9015601f41b880a50f6a) (ReplayFast.packedGroup 6 0x549c0248235046219d433b832d146201fc15189db121a277423089de80ff000401982b3033e1d4c3d5801f00fe20b20cfc19f143d0696000953b017a09a41c5838506da316c04f80c7040e037c07980f1016a00cc11a82310cea0cb41fa81a505560aec2b6899f015a20b43a8819e85772efc159c39f0e1210fa155c2a716062bdc57c8afb0e12118448642a7933e0a8e3848b5e834b32ec59e854b034a1d448c0892d173d02f662d80912a7608fc1d9829d04e2019c02380e5017a3f240a0429d8c66194c0298002850f03942f9829a84cf1b7c370802c84af0dcc94d93f084a70d349a5425180020f1210ac00116b9080e2a88de08387000435c81c283ef000466641f19bea00b20e1c3bd218106f62b486d2836f000464e414f847e0d020a6c001181d052e51080e4824b00045dd410f800231da086d317038e0d3472b41058aa215c4426884b035d03760008c42819f0004a7c40c9800233d2062c001149902760008cb881370004657408f800233f2010c37b073e008203fca31149e23cc4e7402982c210d2001c23f07662034072823f076620348e382150052042413840018006000414e4073821e04ea02fd2d90bfd0176a598bc7054500161d08b588007000c4e78005037900c61d893b0805f0d3caf24005800a00c4a79802e80630014018810d005d00c600180050e0a34541c49465000a3454a8c8031156e29e46f8844e80631c1401794450aae1b740ca84c10aee0014a8c872d23ae4cec1019557021e2272017c0031a2900163858392800301cc0178001000a000c018805d1536017c1ec828680bf2ba41ed950b14c101760008031000a000c02f40318062000c555807f000601cc017800100ba0f645698aed15160dec176405d805e01fc0398001075e000c2b0805d15a608fca978aed08ce299203fc03100062aac047802f0e6e01fa047c073000200c400184530ac22a745698aed114a299419584672302217c169892d28ae34840a68257019e0324331865f0d8618ec092407f80060d2c00083ab00e6052c0c8800500fe55ec5768a9d15160274690837b0f4901fe1a586d70aee1ae4acb8507029e23148ae4073805e53cc03f405d80062b4c5328a8b00e6017203fc001000a000c03f808f005e1c440008005000606d40b2834b0dae0ff481d408f85c200ba03fca9b00bf0fb44688ad8805f0e4c0018ad30006017c229807f00620004002802f154e2ab49aa83751542023c06e80c514fd00be001805f08a601fc002809b15d20a1c0008005000600bc53085e1087a2acc319846a805f09ec0008561000a000c017810508cd026e04d807e81bb0b4ca86832d05a1026e1b780dc811f000c02f845300fe000404785e1087a026c31982eb2acd023e03f805f00024d542b08003011e11cc2318add05ce2ac202fc00300be2b4a082c7811565017e03f8031000a000c02f84bf020a2a9c53f837101b90416000800500060dbc06e8ad911f220141f7885f060e2aca06ec001000611e4047d3550a760eac2b081910b0226fc402918105a6161416884cf065a4cdca86842d1561017e03f800100620014001805f14aa2a9c9aa8aa1011e07c453f405f800209ec002800300be29840178ab3011e07c4543405f80020eac0019355011e14ec00184791312031c02f408f836e2ada03fc001000610c4159407385b20f5a000c00314f200040398001000a000c133810501460bc2000c2dd000201fc0028003056e0bc203fc003158601fc00182cb000200140478a9515a22a0c31482a10f621f3c2778acf014607da047c003000a023c1608a9a811f14ec03f8003153a11f42ad858110221ccc15d407f800255ec0e1400185ba00c400182671556000400182a701be000c23c805f80be001400182db04a22a2a02fc0050006298402f82ab0cb651c452b4001800a000c1ee865b000201fc55d889304a6296455e8ac511f210b440394890ea6461423d808e80ff26d4001805f12c601fc231838f15a901fe1c78adc80bf26d4239896280030edc06f823f032e01fc00082f701ba1ad415f805e854f2aec5408a59054e2af215dc0030c520aea133c00315a6000c1e8837883ef2aec1338aae820b01cc15980052b2e000c0fb8ad3000a000c16d810515b5070e0a580030596070c00280030aee565c28387170d7230748af41c3a806001400181c309190b760018a7880e753cc100800500e6000c1888ad30006123c53282dd15b5123e0018aec8623000c5454001847e00041884379936a000c1bc8a6485bb029c16e448d82960f9c36b833f0aee142cac090f1223a0d2c54d8abf05422a1a23ec00308f30f44569447394ba118c52f4379800a000c1598ae7000a000c16d8ad315b627641bc92568597052c1658a6c86f30de4431446b86ea21ea1c7c70918910c2e1b7830a81bb03741c74465aafe3ae222ac74b25dd07de0fb803280ff065c03f445396f200ca228c2b31829052e161814a880714649294199833224ba1f7c70b12dd0f8e1f183e59efa097451943e3a1aa3b5c87f42578ac2095c2bf414f99ee053c64f43d78ac214ec0538b3e86ef32cc1f08ca485a3157c168430b873254d2176c2ed28850b461cf82d0860f515c32d846a84a314fc12842ed8c820bae42882d302990b763208741119d09462c0880710221ccc3a995c522ce063c12842a7854e))))) (q (q (q (ReplayFast.packedGroup 6 0x45dc1d783cd26664bc41a88747289a03643058675046600ec0fd815f25e513d62a7807c86470cec191436fa886150c1b744ef926a51cc0b14323876649a41a78207064513a608f812316a9137e0538a0089b31c2466744d3a6d24d3a267c61f1a3d132e92985988993443c2068f1a830b061451844c386660cd41c744bf873e0ea40ac44bd89361c5c1de9438857b048415e437180fa0312040c3710e1202041e141c38936070a10dc123043512ee67d859519ed12d625a84111e6d12d620780db81b6105c79742f587160bd21fbcf0b07ed12ce87484d120310e9e26284c7206d02e62598411017105b68078f0902da3f9a0bfc17f209e1754821417f8bb2175c849417b82fe40320aec15d074e05b40bd900c874f3c140b88ef281a70e9c2b580d3037e199498e44b38172101c2098f26892f034c3b181ea89230dcc3234337873e0cda247c47f090e04ea246c54f11950fb62a589a0862301f404742d185a20fb418889ab053911f68b0841522c511ee32285191ac911e626f89010a6911ce90489c8837715b41d58189037511b6092843983ba08520bcc8771de605e47e8417d88da10e40bf817d1dcd11b677a901f02f63f4a231cda91a1a05b46e444058e2a4f7212fc07b080a0d941a980530c6609c44af41dd84be0774062421b86620ab435286ea83bb118c1d88573038e05542de938f1f26097c1c380230b8e07748f4846d035606c4080804b0a361a04286821b046911b601f803d2c1511ae23282a288cf420c78481791fcd118e39b825f04a1114609a82e501a611421d0c2e701a60e8222cc07d0935070e38b81c281c7038c15142b7a4ae03b2071c3fd065a027419a810f018a01f415b849b01c50ade04e8335021e031403e808f07fa053415b821509361c5c1cf800710be116406e82a120f1116641b80ed0d82315a15bc2b7024a01f4047809d0936186c06e81cb07890ade03e808f013a0adc1e280dd0936072a071c07d011e0ad46bd838b03da038c35092fd1eaa0852229c5dd0bc61a2a227c22b0d0910fe20f843c800300045a940a58002029203ec00100f900ce0008032877b00041de443d800211b2218c0012a390ff60008eac87df000464c43ed80022a221eec00117990f6e0008b7a87af000462243d1800233421e2c00119bd0e860008c1e87270004599438f800231321c4c00119150de60008c7c86df000466a434180022b7a195c00119290c460008c0a85ef00045ab42f18002336a176c00119690bae0008bac85cf00045ca42e580022e2a170c00117390b760008ac085b7000465342d98002328a169c00112890b460008bd88597000463042c180022aa215ec00118d90aee0008c708567000462942ab80022b92153c00115690a960008a6285470004575429d80022f9a135c00116d909a60008c0284cf00045fd425580022fb2102c0011675079e0008b2c83a3000467741cd8002323a0d2c001187906060008c3482b30004613413d80022ec209ac00118cd03b60008cec81c300045de40bd875615b429488630ebe34840dd86c1027900e67ac923e8043002400a81e705f500460ff80bc8007000c9c0823f235654ec62d8207076609ec60d807f01ca099c15e880d12ba0e1400886710ce609ac337802101be08d469980e1167a0a8c01c40e1800200cc0708039105a28c201cd0b32146104401c40e1823e022401f80bd9ea63f6c7eb83e91fc9008600082070766000c9c0823f2a7601fc072880d002209ac337823300660cb411a80770ce618cc1c2836d1836099c15e895d2356316c32d80c7004202f40708bbf01da20b4a9f40ed873a047c0c0813f028e07343678cfa81c3000401980e111e62e145c38b830e120e7c23093ec81c30e743848dd8817b0e1462d80c719762e7c62a950f0bfd008659e82a715f62be45798b030e1215a42a380208073414c8598f6f20f20b94832401198b60044070953b000601fc07280d90072006c1398229002602f48ff89a5147100e662d953b000601fc07283b3057a0044009801b01c2081c01c40bd857a081c1d9822b007334dc0b192948023000c13981ef2a7601fc07282bd18b6081c008822b0cee08b494a810103490046000800304e607bc1d99381047e54ec03f80e5101a0e1460d8267057a25748d58c5b040e093413d80bd0e8634dc94a823702b200440d280f500661a2c8ff87050e2e03b42a6858f007103b61d98003270208fca9d807f01ca20341c28c1b0cd21a2c38b870504e647fc10395410d360af469b874304ce25748d58c5b12f6093413d81d1097a162401cc0392a7e081201cc03909fa13dc67940398df200e4152849719ad00e63c2878323ba03b46b990e71fde00e487040bd8002000c13981ef07664e0411f953b00fe039440683851836099c15e895d0cd246ac62d8207045200cc09a82690d161c5c12a8101034a039c0e6894f017a292a134c67923fe42e47b790651e1e11643db9096826b000401982290e0a126c34591ff08de06940e686950d361b3c12a9247026a0a7425e850904d10a762c6854d04d309dc0ff815c834b05648d8407f8ca65532001cc5b012201fc0ca8391053a019c00140bd946202f4a9f89e8817b22ec4f9407f817a09a41038c5b033e08d4310807e833f0244078952680ff54ec05e826907160e141b68c5b0122027c10381a524ee) (ReplayFast.packedGroup 6 0x19e433a801f0a16009c05282a2804b4f4404581030046037c4b4807d004a38f466180db004a0edc06f89690046022c08880d92312149c28c8197071a37846b181e306d61334642819b01fe07f633b81e7934a007a06dc24309360af2045c02512d204fc01193d10316022c16082dd054e0aac38482c881174f440c580230116531406d408ba7a201f424d93d103160edc06f91890ab225a409f80230116037c9e8802308f60b44261818b073e0edc8c4855912d204fc0fe40d9876e037c8c4855912d204fc01193d1065a00940c5830303ce11ec01980d9073e0b3416881fd83fa0e3c1c483ef10d6510c195885110be1c0432d8e690536059c1a8927e83fb0acc17882bb28860ab4428885f0f2e1c04187865b03f90ace4d582d50595036606c809a83cf0c0c011896927a200940c583b701be46242ac813f059a022e0f3808b05820b7415382c90555022e2a580db073e2684169808b071d036e15980db05d9079e0f3820507260b2417b4303804625a49e88025198638f406f807d02064a0424d80cf0dae0c0c15e82428607358c019850708ca458213bc01f01f201242858276859b4f4422c42bd80464f4403e8025003e0af4940822f0a16033c36b847c857b1c5c1fe80cf2245044615a8110817302e400f428784ee007a0fbc3e1003d075619c86ec81030e7c1a387a910be0cd42b688bb1a4202043d1408b86661c241cf837507da159c6ec87d5066e0754a6a4081827e1b040458a4a803f07dc00f8ccf0a9e28e4237870f287e07dc00f8ccf0e1e0d045d48287194a0ca46648081198e1ed462e88bb1595020623a8cbd0a8207dc00f8ccf0e1e28e42378341175215b40c88287194a0ca48518cc1085a239c3d0876710c6158a00fc01f17ee0d045d48287194a32f41cf82bd0101007e6608287194a07dc1a08ba9065216ec616801f282a333a00fc287194a0ca451c8341175207dca088b43003e08fc8e0834d071654bc166401f90c61d7c3d594571a4224b4a73801f0cb6031c18191ed0766321a1a0ca39050e3294194839f03ee4f446168cbd0802333c1ba81cb17ee50445a18cc10ad2199492b94d510c6387c196821d18b90b363d4862d18b90a1e51c81f708de1c541a08ba90ada0b341d68c87050e15bc2ca943f07d62b2c6638551199e1f745a142cd86822ea40c881f70e2a001461683a923d254844f782c516862fdc6678c5d059a32f21a0c1f70e2a11bc1d881dd2a32098c4f382c51686333c65e8bf70a9a3174a238cc6865307dc26c834103ee1364a0a8bf7065230b400b8cc0865307dc26c832906832ea42008a38865307dc26c941517ee153c38283290ea21fa451c846f197a353c5a18d5505be51843508cc7022e504ca1f854109da4694664432994724604a7384d903ee02b4988856f07d502b62b680ac857b1c24196944303960e0c4288c872a1a30b2152c15d0065041e43b810702f1049e29285988003000415282c1024e0d02000c001057a079a16cc39f01010b0e219862b08950aa61fa8a3b07e50a1e36b87df00550956065828683ff03742dd80ec83db04f492b83da83d3199407641d58d1e188c364881a80d3154442681af26d201a40e441bb8ada1e8a0bfc18b0376031437183fd093605fc08184bf03da085404e8381103a0f020bfc18b0376075410a86c103661b8c24d83fd02fe06cc1d2809d0a961b041e094230f52217c37f856904d219041e8417f86f205fc0e641d5831606cc371871709360ff40dd82c3221a02741cf83c11cee1ea43d581d5230a08540db91910d1e23c42e7839f054605342b386c909fd06ee06286e30b92358c01984650a0e1c5c06786d7093645820d9c37506fe09520c5c371011d05fe2b483368283217c92b809a82470264254405f80be48ba06dc9ab06f1036617683f905b100e622b834a804f451c20891508023036c20984b4801f06344bf8bfc800b11bc019800f075e0f4c01d818b06a20b141ea940723d21c4c9e8827b077606cc06c80110202030c01392ab008e00e411282970cde048c9e58005172605b48048ef3087e402a002c6d7135a05b40a0802b0ba6001408f81ba8247048c4d686b902fe050413d84e9037707a43b6876f0f0e0ca415490050fb23bf20a0d04508263bea091c1ff087900e608081b301b2030c02385792632127a008c3af07aa0f4c1a8803b0366003c9fb818b069e47a49e88077045208bc043822301e2050400893cb02ca5062008c3af07a60d4414b859d09da00cc1a783d5065a0b14389827b07761ae4284945b027e4bb42778011111203942e280390246047c09081bb1711048e5aa8123165d00e628b82a906da1e148fe80388a2f3fc42088ff486db0aa412c87832a3e3d5a0d1c4e917b5003e0d1803b075e062c1e98351069e0f549e883f327960594a0c8141001d068e04380490031062e0c583af23d20b1409c84af27fd062e1d791e9058a04e42a685a1075e0f4c1a883d50316003e14a8223001d062e9ff83af23d20b1409c93cb07a60d441a7803b0dae49cc08b836d07aa1c4c2768587065a127c98c80e50c421a2c2f28235006601dc36b802b031600143a6875303464f042a48ce0893f127c14b443d82da26b47f0843d1fbd140e09c84a9279d13ee2d588268647218c8c283c528860532119c37b03f71ba42a383c480774eec19d82070646)) (q (ReplayFast.packedGroup 6 0x30341bf8709015e326a1e6c3e107990bfe7f08fe505fe3ba21edcf2122260de488b43cb8aa2078a17bcf090656423a179cf0f0656425a159c313227506360538bee82170d3c78140d1868e3c1200cc48d00320f6c2a6820101a2163c2c6818d0672073c232822d02160bcc2ed8496831b06341e582b2831b0eec04540d1891a153425d848d00320f6c1dd820101a2022c17b40d1891a03442c8801907b60eec100849f01160576215909681a312342ce870505ee127c246854d0032167420780330e0a0bdc0c6815d068a19ec068418d891a153400c859d081e1c1417b847b0b3a00cc0b483452466012c33d897f031a09cc4fe43db80321234019854d096a45dc1ed858f097212ee19c95b88973422c1608a2e87b70f6c8bb84b5003212342a6820101160aca1edd17700321234019854d040216341ed808b215912d68bb8ca9091a153400c81f7145d10ae856801f1e1d0f2e85183791e1d0b361668ca88567425c851921b039e42cc17f8f0e803312342a680190b1a0f842c791770066103c100846505020f2c84483411e02042c7ef842b05662cf2215c2cd07060b2a1e5c48d0032163c2c6854d07c20a0423291770066103c10084c1061e0cac781810b1fc20f2c16681f70e1212ea1e5c2b30855055e19c94dc821712342a6840f0402146428d8227294a0ce4116815709d6176c1e54019891a153400c847b2b71006624680190a660bda00cc0330a32146c24f833902d2006408584e28033127c24680330a9a103c0b48137008a006224fc48d0a9a103c10085190a360f440ab84e108f652942ed94dc892f4bf41a6822724210f869cf81cf02010bde1f0859105930bdc164447b8a32146c23d448d891a08048bb8716891b0ce4246446588ca0ccc187908c891b449c10080e30839103e2aa8551040245dc22a850d056a12342078717093644e2246c38d1b221c7cac8447d86563c8210cc4550a1a086223dd27b09c108162a38205013610b41fc44738a92353c9e383f880031ae40008139200111968448329213511861d7823f070a34021d3c34b07c50e961d38329074911661a692f483e304240f8444b8482062a224c33f08390bf617e8ac2887f0ecc11f93e8887b10f42688820887b3f2c2638f9888572ce40fb8b368853114c97044278cee0a62212d25125610e2e7a0838b1e59108e902834d23d9108679e83471e81107e20f8f8d06263e1220fc34706523e0a20ec7170936421a16ac22504561dda157c2af05a9106e024927688330d3c7b34417809202e220ac22502f1104e048927111d603a2208c0eb01d201bcb03440f819207dc1e242c9a11a0b248524281a1460c3c84b423b8502131c268911c843b1d7c8c0821d0f5208ea0baceff20fe05d4803440d92b61ffc35c8fea881715b43ee4409847a0532203ca41140619045274401949e29044f18a49288e280a1d0c3a103990ffe32083c487fb19040a643f9814e190422343ef84a647b21f5c5990cf2165a1edc2c119650ea61d4903322b90db61ed90a50626423217bc2f706da0e2c84c42f7a1160bdc84442c98592426a1f0d0ad212e0e2c85943db868e0ca484543d18a3622821e0c04307820fca1e6c3cd22560c4c8a243cd86620c3c89a43c18a9a12e2093c51d024d0ea626384c520710e9e87b831321f90e961a390f4803f108c00f438f884a007a1c5c421003d0e0e230801e86f3107c00f436d883a007a1b5c4f7003d0d3e20c801e8697105c00f4347882a007a1a0c413003d0cce208801e8663103c00f432b881a007a194c40b003d0c4e204801e861f101c00f43038856007a17fc429003d0bde213801e85e315ac24b402187220082171d39f08e5064e1c68192816b02d417142df86e24a0216ec3eb00f90b5e16f807c85ab12341b842d3880201f201ac54b00690b4604c83fe859b1c2467042cb8e1233c2127c015049d0b2620d801e858313f400f42bda3be0bfc3794241842a04942b681b70692043a0f5c3a7206213448a840d38ade132a049c09309f2292a049c55127b235940698705000a0be436b856d03ba05941d181450322045c15e81eb048230bc5e78c37085a0b040998c3b012611d47a542c1874605140c88c17055a21c4198879905ae4072120c1450322219c60293e718d20cc412041eb8ada30fc67494a903d50af60c886cb181a30fc67481eb0ebe11749f38c7281a70be436b81dd02ca051438a800520761b2c61f80d319d10aee0ce846c854f28c419a8a1c82fb01ac9a2886102c505e60b4803282ef05f40bb817884b7012c153825a85670484659417d82fa2fcc0b881751dd50aae189801e804f009c00f40ef8036005407742a7816a48140554277a82a01f20bbc16f02ee05cc77841a18a9211240d0420189ea153c062411b803e436484b411187f2007a081c11f074605142b695ec81bf0e5452540db8cd6187ca4b40d99afe047c9df408b949e1c2451840278992101c2098f18804b06144e740118022007a011d3d100fa008c012803b019e1b5c013808b0a0e115419e87fd077a4572045c025007608040ee80df004625a404580d9048a330c12140d9a7a2009401d8969004608040ee80df01fe046c33b82771c7a090a045d3d1004a00ec01180df076e462428c852312d2330c266850b0971009e9e880250076008c36b80cf076e0f341ea83510236) (q (ReplayFast.packedGroup 6 0x10dc522407d80be007404f84930791017e00e847080b7153c1634059839e11da01aca3d142e283402f8a4280430dacabb401d88de007403e849b00420074382846f00b200d407681b700020eb4893803323d2043c10a805f024900d602c80b300420074237845f006603b411e837f0e0a19941e28547085a00d4092846d0762063c1fc82c50f924f54087405988be11bc00e80210166016402d83c480b31c1406e8e9b042a11cc1e24035828a0bc2010c46f06210076237818b016611bc00e8021006a026c16d836302b100d6010846f01ba072c07b402188de00740108059031606cc01180f500fa117c070803505b60e241b08032806b11bc02c818b01ea008422f8035039a0a740c4864128860e4c3d380f2806b11bc02c818b08be008403e80f5003a008c07080f9042a0534a21803510b21f3410240f988de00840a6846f01ea062c320944310b21f3407680f38aaa11bc0c5854708be10b4221844707be027c97b81b102860d341a8829b0ce612e2070c1b305ce0b8417580e104d604f42a382150c82510c2168d6310ae216442e82e50f261f34399832f055a111c185809f04b2550c97b401d88de00740798023024903ce2378021029a007423780f708be062ca2188590f9a214442f854703da03e421c401d81ee11bc00e818b0a8e03d4010845f036a06441d1815f2bf61c746b1856d013e054c01980f3028a0dfc320944310a221648c087cd037e111c228842d055a08440c0415f81ee11bc010845f042a05340c58547288621643e680f987f2016e21680ec803b03dc237807d0042117c07c8215031200ec00080e1075603cc00e81d100b60f5a00ed44310a245dc42f80dd03ca0072070c54901c209ac0af813c831315240c581cd053a057e21693c281f303d4237871d02a603e415d41538d763a6a07cc0f708de117c07c805b01b903e62378737039903de23783c481eb11bc1e2846f01da11bc010814d08de062c2a3845f0c82510c42c87cd088607dc06440f384ce09a413583dd00b70eac02d40b388de00840a640a388423cf490d84b480b3016401d846f00fa126c286845501c6086419c84bc80b3016407980a301ee00ec13d846f00fa126c38b80e31ede42cc83c841d07d208a482940a380b202cc01080f90146090c02481e701e719dca3840a39bda016601d802102a60a4414780a308de03cc07a807d0cfa1a0424d8f6f20ca3c3c83c90bd217201647414153814604ae33b887e814703d410380a3046902ce2aa80b301e6050c0d640b38e8e15540ca802308de0d441b38245048e10cc0af80f701e602cc0d781e10256084c33b81530aea12a4258828682bf0d44ab8415382be01d209ac0ed0b76542c06e40efa45e0492067c56b028a0624918405b885a016a046d1ff050d008601086790ce611bc067838504de1f848f383d30066023412940cf88de008433980cf042a038c32d807d0936023c04e80ed0702207a067c07d016e55ec93381c281770a6410f8422804302ec2378021049a038c03e87170936107483c90bd1e1e0d3c6b589af216502ee23780bb042a008403e83c501ee021c071807f07ea1c5c24d808f013a0e7c215909681770084237807d0e2e126c05b957b017603d4042850d08aa230c0c984bc81770b8c237850d02b9029623e9112814747fc0f3402188de028c052833d070a01f405b81dd07b206acafd850d00fe008406e80bb04b60c2435c83bd08aa03bc24f822305110296237803301460cec19e813501ba112c0a98f93019e1b5c28580a5220a45641428fca82a70e148f386810cfe11bc07a80f301ae09cc8ff81ef050e076c285413588de00cc011844a8147028c1ea867f0d02499c07b87c6814711bc019838507aa19fc8dd934d277a0ec4046c0b70895007692b813480030314a40801d00fa126c00080a301c60854011808d01ba02741b981e90be9023610a82ed034a03b41b981bc803b0cec01180dd076a46ec1ea8705003a0c42032c0651e39007619182b68003023400e84750dc65204000408d88ea45dca4086e309361c5c23586da803b0ed4062808d0b86035c26181e3092a054c00e44c383ba520423a86e30d72126c38b83bd08d6141c8af4475818a0b4c047418389e215140908475028e228c3af87610fd61d3c24c832b030511ee8d7814c80030ef4283846b00010ff61fe83c4879b14341e64417882e0402192ca45064a00cc264814509862904216847b14260e0c17844c983ba27ca261c47b145113064638a3c88f7185c06243cb879611ea086c5510ae204320f0c55524fe078225dc227052d12e633b908f065242ba159c4b9068e0aca25cd13106524532220c4412111125e24b90f2896b0d2c1898f2c893f44d41958f3888f711ec894449786563c4a246c7050b22144a23dc32b1e6511061958f028857376422089a6881f0d0478043cf861e423a1e5c30f06823ca2057c4650b260db2049c46f15ce154400b8cb70e2a279c1c383d317720eb40498c9a802f005c38283cf08de2b9c2a88d65181a33ec0578823109e0f2c66e809f1b160b3c61f40af879e15446b280ae802f0f3c2a88d65002e358c44a80af981a33ec16c8cdc802f02bc1e78ae70aa235942078c0d19e633a467d89b7002e1c24639861b187d103e23784f3177102be23784f317721544237859b0ab20f3c5738d6519f6) (ReplayFast.packedGroup 6 0x49e400041438ade00020a0c589000104f62c38000826b141400041258a9a000208cc70f000104562b88000821f1c5400041038b3a000207cc59b000103d62cc800081e7164c00040ed8b1e0002071c58d000103762a88000818f0cc41899088818b0cc41a3909a816f1b2c64f4079800214b428f852706d214c4039848d0b3101ce0008061003a0d742c986dd07a6022a033c535095201ca001c001000615444948207041201e42b7806728aa16e436f80b7018a14140cc813a818b00040018209040e09f403c806728aa02dc8f98485114102de00086df0b7215bc1c885512be206644484067800201e40018209040e24a41c8827d0aa2019c0d780010ade47cc0714067800201e4a0a8003041224a41c8850500ce1ae4a398891027657c203cc00122d6000400180b704fa081ca08816500660824494803b0722224406280c7067e01e2063c209011103160009415018a019e10581091bbe0884033800101ca03542c98684818b122415f869f2772045205bc2070dad000e01980010076023c05b80c500060f9c19f80c701ba08dc118827d02ea26548ff82990cea029206ec001046e50441c8870501ba19dc33e8299236a0a3403c40e3891e1392062c001018a5044019808f000600ec13e80e300020594525833f07ce164c13f808b2045038e0009411000600ec19f83e7018a164c04785050d72256c045912081bb08fc69a808b07b50316001803b067e0f9c05b8391047e34d401340b7800224a405b9411072208fc2a8960301120a6414a80c5035d03268128329205903160008357002a24a4001803b0276141425284af067e1b5c34f814a816f0004062827d28220e442a881b129a20a64001803b0192377c11480b68193000428786710b3902de1f380b6818b000400180c50ade031c01f848f09c5031e000839128350316000839104fa15444b29376816f292c0b286d7047502761ca827f2041000e001808fa82a0002032c0f300c901e607980f48077185c00040318e120dd40dd4001807601e4382803127ce00ec0008125036e062c087808f042a040c151408f807600c403c8705018a062c1e28547021e0dec0db808f003a0a8c04e868b0c6602dc07f80850e3a086c06440b7818a0dc498c80b701e257ec1de86b9079902de1368234813b00ec01880790e0a03141ea818b078a47a4047801d0cde08bc1158b070202053421486410795023e03c87050076062c062801d00021a240188125036e06441d582a3028a0fec08782ad020608548f48e9b06b20f5406e822f045603fc0b580c7029a55843af81b880f30004092803b0316023c03c800104820a8a03cc08f007600c40c580c5003a02dc087823310a246148c0885f013a24b44928817018e01e205bc0c5011e062c05b957b07f902de1b880f8811f00ec018818b018a007404782151ac6094407180b7029a0ffc1bf803101da0dbc37440eda30a4d5c04e40e39ac603148eb80fd018e360c360850d0805023e01d808f031502763af892d013a4b3c151409d80020e82047c031026a11ec1e2403b811e45dc04783ad018a00ec06e809d0e0a043c8f4821503160a8c2ff875101da460407140efa19625ec07e40e3800203ba04ec001011e0494062803b03fd023e04e8001024a0eec071856d0776062c1ba837109361c5c1cf80c5003a0f0ca6a87ab0cb64614343863303f5018e1c1907c80630dc424d800105460274092808f00c606da000c03126460dc4071841d065a00c416f814104560314000818b027a08542a58381006205fc1b8849b004612fc08c809d0786436c3d5825d1f6e053208cc13d042a0dc424d8118828304f410a83710936031401184bf003a062c34586331bb2027209ec031000203142e482508233031401184bf031623c46ec88510282056205ad0990666429202fc08700bd00c60628001031604640ee82150a960e040c7801d0046037412881b700623e4c0aa85c7016a00cc08784092a89046600083710862112207cc3bd0d72115428690a881ef08e411a833f040e0834945405d840e0efc02e406580ca3bda07acef3131a05d2079c07702ea05cc0bd40eba446136a070d1350652453a04dc31b09cd007e181801f2279020e1c58f3c80b71c3c02d407d80fa0e0452080330106031438a8a410a9206744f98a250762098c16283c9143a047c20081a727961d4408c8a4a8107031438a80210ada28943ee8349259e292450e875f0eca16543a9886914961b5c6a794cd0572280c32d86870d121934267407d8496031202fc049020100d61b582c1149615bc9e58a0b13c1008603e803500be0084222801d01823dac38a8fb9036a117c04d83d306a2020c9ed829705623b7c1128418813701f401a805f0042111400e80c11ed6117c1d7808381361302010c03500be00cc38a801d0aa20e1c9ec83251cca3ee41e981172ab60cb41cb93cb0042292a01ac01d00be505438a87e101060e147dc8405067a00d2041c715036a185c19280eb01524f2c4ad86b901063eba03ec05f013e038403e83850e2a167c7dc40e1813e01f4070805f092600d4933867d0f8d03861c2805f0e2a06d400e94fb236a19cc230403580be50540198715003a117c3f080e1006a2772070c56d01c203cc21b89df14320d2452340f393aa28541a48a0481c3288c21b8a068167290422f809b9426)))) (q (q (ReplayFast.packedGroup 6 0xd401480e301e602cc00e82b105321a0c036846925fe237c0d680bb079206aa01ac01d016619dc06440298166007415880330052010c13783f50112292c2f384fb041201ac1b583a900563a8c259843d03d610941ad40298166007415880330052292c1b5803501120824035850f007a10fca5995650452094a01ec6d703d60ca41084035806600740148a4b06d602cc158803d00821f4412986730a1e51c411186d7004a08ea014c0b3003a0ac41d280cb006a022446f800d083e00a41038c5b1406143c12e82b2806b0074102814301960824035850f053211640f4843509ce19a433c803508760a0c4a786b900b102ce00e80b313e509c60798f0e81670074059426f839e081609a820484db1424008426b8cea0992134c3351059099e00e81c884cb00740024029828600a2131c01d0e0a040a129c27304a508660e7836c816b1b5c1ca80b50431096e33d822d001d0966072828b0059094e1f18a0280ff073c6c8939f07e248240b6825303de01fc2034253a412073c0b6811905c6101a128cc330a0211e2126c0450825090e1d5895b149e1f544f1410b8486042a11fc23f088106ae7b183291ecd035e08080fd02b205fc04380d7069a06aa0fbc2af03ed092e06e810f0391090e1a08242844f16dc232410b8216426a05fc98f017e0562064c22705620a6205bc0c9061e02da123c4d11e3d0856024804d02b102de10a80c8807300e405b90110dca4052106c07101cd07ee0fd820c80fb278c03e8a4e848b04940ca92f7131e14d4024922284870ccc7834241822a03e211bc237092d08fe187840e818b0074062423d803a037407c4237861e0d04788416d82da3c241a0909c82db3c240b6834f215d05b60b682f6846327d403e89d282db3c240b6834b214d086e1d38a0282db4b5c2ee801d1c120fd400680090066486c0b6846702ae04d40b382250fa20c5c0bd82d1299105c6071813d0a6a055c35f85ab07e105260a480090026033c219862f244625dc4c788031135052606e8976806f3f9c0b68171026a403c0b7908320e2086c00e822f149642bc0a482230452417c8258749006e1dd48fe939d0ff63da41269564843705b484e823126020f3a0b8d00f02e2429a0fdc333061e3fea0a0c21b246d03160a08004816b0d2c1a38f3e8023004400e80c50022007405a4035a966204c01a4191861a32c201ad4b31b6e0c9a008c011260200d2008c035003a017c971801082cb04949cf4035803a00d20abc125027a1284067411389ae044c0be4147a122116c7d1411f8286049423f80ce810747fc11a407b827a038c0058009086601ec067401f8106007c8a9838f22710366297852d01b1024e0498329069e3cb206cc4a30915033e0fd853501ea01ce1aa8072818706541a98365116609c4af040939e820cac89e40058362005c04989ef075a1b5c3da8277018600cc00280cf08ae0364088929e819f1f8c61f8bb9181a31cc64d875f03221172049c01707aa0cb40d881030066001406184ed023e024c5dc87e319d233ec5ac875f0ea6210c2ff809f18e604048938077019e326a08fc1b1018604445d981110362005c019812501f215640a38cf10756047c36b8c910d96036208fd127075a31a48f483c716a103660d880c3002e05948178341066606c4061801702ca0f5481b822f1df1005e0d88017196e06c400b81111961005e00b80c30206428c14084ad09560d041998f0f2166047c08880d915b5047e674858b177103660888bb309f222ec648815718d1005e00b805f0465005e01987090206030c09280f90ab2047c2768111002e33ec5ac87b5112a31cc66e83830a92422419580d8823f13b41658bb30f6a4bac1ce8adb19d231a45a88147023e0cd4471423388a60fd20b2d3bb02c9030e08a810301f20494284409181224e0c05c4091820203fc048827728c2105c0614231a15e0ccc84e421f8906142210dc00b28dd08361068ffc842b0ccc814412382b2048c2e0420b841619ec10a80f308c9082e3198053023219ec10a814101da03cc3828061270647fc90485e3265611a41058159026a12ac25080330a6a189c32c82ff01520bd44f1811f1439085610a867f0cf60b2210ac4690429086679d834f22a1085633f867b0021084e3e882a484230d7c26284c7205503461a780d0841b0ca47fc420b80be48da102c143024a12da016c02d01ca0992101c313068e3fea007c273001d070e2ee81c283ff09cc063c97f140500d6063908b061e4262000c0350001016e02d800083f71234000410d821a00020fbd1e1000107be8248000802f005c000409381260002057c0af000107b61f5800083d30f4400041e5914200020f1c3c100010786208800083b71dc4000417d82fa0002040c0810001049e093800081a7034c00041d1855200020e6c503000101a60348000800b001400041c9a87e00020e1c3f7000106fe1018000817b02f40004105820a00020dec24b000106ee37e80008373098c00041b78ed600020dac4f3000106ce28880008363165400041af8e8a00020d5c2790001069e4b88000834b34bc000419d9bce00020c9c4450001063e9ec80008317581c00041899aba00020c0c9e7000105fe217800082f721540004175a79600020b9d411000105ae98b800082bf3ee40004159909a00020a9cf0b000105360e480008297) (ReplayFast.packedGroup 6 0xc08a8197019e01cc00e80298cee19f401081150c3e188401484cf0c6209244fd4021890a0082014c115032e464c01684db00431204284401387ce3bfa005c52b01c603cc0008003022a065c00e8021034e0534014800b0ce65254865922523be19b403d80130116169c04483f50125002e00e8003000203cc071802100521a0c0a0946f0016004c04481e680530074000800302f60ed40128359029a04540e280e301e619f48ef808b04e22e94117923d045a496c6188a02804314ac08a809912e625eca3785b90b621a0c01080e91c8a0ee4037834d076a477c36a808b09d6037c7a1402192e618bc2d885a90b720264a37897b076e0b4443f84bb044a009436a8f1f1e42022c06f8135057900060018115003a043c1ea818907620f4c1a883550002003404c897b1c8a51bc00dd45f044a1a0a000ca410762043c1e98355058a06e4060951907aa04540cb803301ea049c28d8125039a1ffc00081e3045e1ff44ad820301c100067788edd0582137c000400d80060ec40c58115032e038c26d81bd1315002677183471dc1000e0598003004200ec00e94f30461000e001800d00520aaa001c01b003a01cc09e80090096000c25491cd006d000e025801d0006038c09e80f300e6006c00680290166142409c89a3026e55bc01e404b803a000c004801b001a00a405991f7006e0d140f3801d00b100f606581f70073022c1794037803a0024079801b001a00a40598175095e292c94981e70cee19f4a38816d03de1b5c01b40038012038c09e80f300e6006c0598033003a06540a7800302ea04cc05084a914964a4c04c87470dae0cfc1f3809c80070024071801b0166007401c8045007a488c04a81d9000500f60598029001a14240ca80e3027a014c067403980121424059801d01c6053c0ca813d00e6006c006817f23960d341c6955b0d72039c01c80cf00ce1214025803d0ce60a6a01ec29b0cee17b40724039803a002400d817f071a556c073834d058602ca004c0f30036003401480b3003a00e401e801301c60074026852b086651bc2dc85a90012000c732834d04a900260ca8009002a038c09e801d0266052441a404d832a002400a801301c604f4039801d019e12a40338509106a136c2428e5900ea07e410b80e503e100e6006802903fa002400a80e3027a01cc00d80b3007201340ca80cf0952019c284883509aa121439d81f901b607c2026c0f300360034014801d007b53c412782f30f6a022a01cc013003a083409e80f3003600a4059946f02da00e41d982d0807310cc2d885b928de14ac8d886d509d6292c28484af03de00de01c802a8037003401480b30066007401e813d01c6006c02b8037020e118c067804d002625dc912946f03ce08ac16a80c6809b007401e813d00ae038c0148033006e118c06791f7020e013400680b303ce016633b867d0532088402c403780ae007400d803d01c604f401b800d005202cc0f386770cfa066cace80cf23ee0a64110932900b30fbc0634057816614ac01e8029001a015c284805389aa12140f3867d01b6014a02bc52b0902079c33e861f00a718840164051890e087a026c01d0036003401480b30182079c33b867d05a9006e01e80e3027a01cc01b8029016600cc00e8195131e02fc0d6814f037e004c00d80950e7614d402681070e8e0cfa026c4d702c500f60598029001a00f4026801d033601440739247293e025c1d98297063205e2028c0b3005200340268299082a0a1a026c677050d00f601482a4806f00a401b82a5006e0074ab7800d005202cc01981691b9a013201bc01d2ade002400580b3027a038c01e80372556135c1d982c304be033a01bc037003a55bc01480b30066041c096801d001a00a4059833f037e07cc02880c103ce19f48ba403d806e0074ab7800d005202cc01985090fa2041c065812d067e358c0f982b900a203040849174806f0074ab7800b005202cc0198037027a038c01e87d109f61b5c23183b304aa0b0c34d80ce807b038c09e803309aa13740838463019e10cc91285b90b6218bc36a83b306360a7a01bc01d2ade003401480b3006600dc01e817725560c7c026c427050d00f600e956f001a00a4059803d063a4aaa01ec1e50a56121414386770cfa096414c809b186500de0148212801b00340ca80290166007410a81bb11060fd400185a9006a00dc253803d0286047c026922302fd01361aa834d003a03740a7819503da14d44b9829a807b00a4006801d149600f4019836b006a085491b816d0166220c00191ff07ca280a01ec03306d600740598883000600d401b821525c603740a781950e7606a4a7580792526019418a80b4806f08540e8815900ae0a9201ac1bb003a01cc09e938309420912006c029006a18cc91b920900a6002c006946f02ad003600e956f009a002400680b300660a940b487d102c2373418e86b701a500d600e91ff006a4dfc0ff40358166007401491ff047208d410382092b3a00dc0798a0927060cfc34195a1006900de06890a506963c1a01ac0b3003a0cfc08e83c9032500a60598033003a0ac401a802901e600f433980591412073c021826f27060fd40f7923d149613ec01b802b025a00e202cc035005203cc071803d0ce602cc00e82b100b2082422c91df00d7022c08d4059807a19cc00e808911be010426980c6807b)) (q (ReplayFast.packedGroup 6 0x51419d8c90801b002c658800300020ec4a8c818103720b14678812519c6334c602944718d1002e56d800300020e7c0058cf1148a0b4c5d9800d19c606c43da82d719d231a45a895df0a92334a006c00b19e229141698bb3011e30141cf8adb00262d449f8875123024b3c64880ad186e0a8400680a719a5004e1698bb304022b6c00180011aaa518466986a10392045c2a0886d19d100360058cf1148a0b4c5d9839f07762b6c001825727e2060c248832d03221d446748c69230207dc10794e70da2509a005ca4506ea2b6c3848003000200345a881b517660d846488173000a41e46028ce305420d0c0058c36801b1c241dd8adb00060004522800d002e338a001ca4515b6043c658839f0e0a0464678800316a20fb46348001001a338c00d8c05002a2ecc10e8012802b04940a5813503aa005200dc705023233c40018b51235e334a00acce909f23242009ca11017a33a2006ccb1073e0fb4634837527d6159c3a887530322217c3d581d51d9a30141508c3700460c1c5d940038e0a04646788adb021e32c41ba800317660d846488a4502e63014669944305b2072c428832d2a1a30da005c61b18d1000e0008705023233c40878cb1148a05cc06b8023180a334c04f82cf186d00060008077002a079c00a800300260ed4006800b000201dc8ff8a092706568418040158006004c00a801d0016003400083b5069a038c07980770cfa477c04582f324364b8c09a8cc2802b000c00983b7069a003400580e301e60074000807702d6532400a867d25c6477c01c40158006004c1db83b5001603cc00a86d71a2604d400d8682802b007400183b702d653241da800b0056037c09a83f30029006e33e9209002b000403b81e68027000c0bd801b18b2002c0018013022a071c014800100ee065c00a401b8026002c0018115038e05ec0798029000201dc0cb868312f600560b881e68027002c0018115271e05ec00680e301e600cc0008077003a19dc33e802d12e602642dc85a90c5e03a414b887f044a0614009921b057a0102009c01d001604d4054400d801603cc0148003003a0f540c483b1001a0f4c4bd897301320d44313801b03c1002e001800b264600740018001001601dc00a801f0cfe0a1c8ff801300424e7c027821a8027007400180010016004c00a801f0cfe01dc0198a4b06d600ea00fc115036601dc07a80350116007a01ac12523fe059402792090435005600e8003000204540d980770d0203d4045812524360572005c003022a06cc0148013032e007400580f5024e0734092840c8017000c0008077021e002a009c00100ee000c0ee8013002a0694005c681001600fc19f40158026000c0ee80dd0066000403b801d01e600d41538015006e00f41a88e56802b077406e8115034e05ac419817b020a0c141da8d550029010604580a4807b004c00181dd0066000400e82a7006a03cc03b80370642022c01e80a501265324095833e807b0074001800100ee00cc014801301e600d40ee82a7006e043408a81970e7601040ac403783ba023c0ed801581160cfc05240138006037408a801d1ac606fc094812f106a004c28488eb007a3b0c0b5810d06b20934038804280270e3400181bf025e04a406e8115003a069401b867f1cae23b440140018006007400081dd0012004c0d286810016005401fc00b022a0ed40e3831901060a1a009c03f003a000c000800903ba03740228105131e06b40df814f250e011c07b867710fe004a022c01d0006000400481dd008a04bc09885092902004a022c03f003a000c00080090052077406e8115032e01048c981c7021a55241ac83b505f622440388043067e04ec1f381351dea292c36b82468087000c00e8009100619f4729404181ba01bc1468123107100fe00e8003000200240ee80dd022a069c0b5883302f604141da8045006e00f4284813300270cfc009403d805203740cb801d016203aa01bc00302f60ed400e800903ba0694340800b002b0cfc44182868017023411c400980d200fc460960302d50006019801d0012292c1b580010016000c08a8037024a03d433f803b002a010c1b64015822a580c04481c5002a05f201dc003022a007414391ff04a6106ca998977009206dc0b381c4806f00cc1b582191e0900a61aa807880130004005801d06da09bc00480218006520408a8197024a047c0d794050a620942004c2e3273e0f2400440018016000c08a81b3000200cc00e86770cfa1a0407a851b024a486c010948103ca034c0ad81550c0e176c36a869d006e070401d81870556067c116822f25fe134c25d9595005100ee1dc82aa806f045407a8125243600cc0a682ab174a0224020822f25fe134c0eb802992fe0f9c0d18fdc804300cc00e800114960dac0058003022a1a0407a81250cfa06cc0108029033e08b412940298116028a010c17b076a02a2005c003022a065c00e807301c6002c0678021038a044c0b8802903cd008601b801d0002002c01686730042532491b83b903cd008600180f301c604540cb80cf00420144039801d1cd2464c0b884db02ce081c43f805d063a0d44308805b00d500de0718003022a065c00580cf005a008402880f300e61a0c01b919301aa061c14984db01b207d201bc00b005a038c0018115032e033c00e83b9299200dc25081e6806f0fcc0f3402d81c6) (q (ReplayFast.packedGroup 5 0x4400180010012043c07c80dd002601f2004c00305f202a400880031462004c52783750732273c17c80250002054c524801513c6037407c8705117a0d8450e89f3071a06fc004817f025e23ac509800f00fe02e2007c0110006000406e800901f2003c33a867b004e113c11b8ec305422c1c50140158006054c5248a310116159a009c0110002080408c80f88023000c0a18014801f08540e1400b800627ca002c1df03a5000e002801d08ca000c33d8005003a002c116800f0016000c00280108007000c005401181e20082005c005003a08fa002c011003e001400e800b0046073c234870501da12843428061010a033400b8534801747fc00f800500220074005870501da082c030805f07c2040407f868507ea12844bd80c30a69002e8ff801f003a09d421482330d12049407d85790526006c05540058022050c062826c8007004c0118005001608bc00e801900c6000a011c265003a089c34540138402099c0094005803a00140e7828080331c1400e8005003209b200dc01d048100660a182dd00160cb438283d50036050c11e82fd04c613b400c8b3d196632ec1bb8545024234643aa87ed0932127428a86a104c21b9415a81a11af6063200cc32d0e0a0f5417e801b003a09a400c81c880370cb438283d5003a008c00d82d30052002c00183770706422200dc32d0e0a0f541f380110066008c0a1823d003a00ac36e820103ee16c430f8091033252949bb801b03f500ae3828143047a0cb41ea8029167a31fc6598b9f081632ea014c70905d1008e00e8274803705bc05b400d801a005600d8a4a801b003400a800102150036000800d003e008c19590888047003400a80011e0500361a0801f002a008c0068002804709ac136401f8c42000402f83f4802b007c980801f010e48dc136812500220314042801f019a1284000868b0e0a018400a8534802f005c86580fc803f0004009802301e2007a011c0130043000405786750006051c18785ac803f096c232401b8222000a00bc00104164c044bd8684802b0004105930101de1a12009c26504d90036226830f1e55002e0068001059a1c1400581b104ea092c019815f045e0cf409c805503f5003616680330002002c12587050362003419e8055027209d40098fdf06f23f82009c1391dde0c3c776400b8e0a0004005850902050036a2e82cc80171c141328a408007000c0008adb001632c40068b51031e092c0da83d5070e040c1e9811719d22ecc19684ed072e55da006c003000200340028a44801b004c0068ce28027002c658838106fa33c40a88c04801b002c658815f065a000c000810309da00345d98adb2336) (ReplayFast.packedGroup 3 0x18009144a000c0de8a310006273c0018013001e06f4006808b06ea0004002800b000e0a9c52489e30c3634641cd8a12800f000c2b68375297a0cdc01882430f561b0409f8339056a00bc68e89e280030044001800d037a00140078001024a067409a80f914961c1400a89cf00060e7c4f189f307da284450e918103aa001c5014015800628c2002c003037a28c40088003001e003400080dd01f21c141ba89cf13e6005452485430686287419c861b071a0ad4509817f1156027c94686a11af60bbc0028a02802b000c6b1808114390036a40800c801f000c0098a4e8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35536 : (runProg 6 (evenMask 217) (s35536,get4 s35536 0) p35536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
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
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h35 h60 h63 h76 h80 h84 h88 h100 h102 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s35536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,Z7275,(R u1 Z3 1)⟩,⟨(R Z958 u20 20),(R Z4806 u8 8),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u35 (R Z1788 u33 33) 35),(R Z5482 u103 103),(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u49 Z2590 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R (R Z4040 u8 8) u60 60) u124 124),(R (R Z7438 u16 16) u80 80),(R (R Z166 u8 8) u20 20)⟩,⟨Z1154,(R Z4955 u76 76),Z1154,Z1154⟩,⟨(R u109 Z2115 109),Z5661,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2883 120),Z6508,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4342,(R Z7669 u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1369,(R (R Z5070 u60 60) u124 124),Z1369,Z1369⟩,⟨(R Z2263 u60 60),Z5942,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u63 (R Z3235 u61 61) 63),(R (R Z6783 u16 16) u80 80),(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4578 u60 60) u100 100) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1510 29),Z5236,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2459 u16 16),(R (R Z6112 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3542,Z6987,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,Z7351,(R u65 Z31 65)⟩,⟨(R u84 Z1019 84),(R (R Z4839 u8 8) u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1832,(R (R Z5529 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u120 (R u84 Z2667 84) 120),(R Z6356 u88 88),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨Z255,(R Z4100 u76 76),(R (R Z7466 u16 16) u80 80),Z255⟩,⟨Z1203,(R Z4979 u76 76),Z1203,Z1203⟩,⟨Z2164,(R (R Z5709 u100 100) u103 103),Z2164,Z2164⟩,⟨Z2946,Z6602,Z2946,Z2946⟩⟩,⟨⟨Z472,(R Z4390 u103 103),Z7731,Z472⟩,⟨Z1407,Z5110,Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z5990,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3321,Z6838,Z3321,Z3321⟩⟩,⟨⟨(R Z693 u16 16),(R Z4644 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1564 29),Z5266,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6156,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3594,(R (R Z7071 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3852,(R (R Z7400 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),(R (R (R (R Z4873 u8 8) u60 60) u102 102) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,Z5575,Z1943,Z1943⟩,⟨Z2754,(R Z6404 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z297 u102 102),(R Z4156 u102 102),(R (R Z7487 u16 16) u80 80),(R Z297 u102 102)⟩,⟨Z1304,(R Z5007 u76 76),Z1304,Z1304⟩,⟨Z2189,(R (R (R (R Z5765 u60 60) u100 100) u103 103) u124 124),Z2189,Z2189⟩,⟨Z2999,Z6644,Z2999,Z2999⟩⟩,⟨⟨Z513,Z4442,Z7798,Z513⟩,⟨(R u29 Z1468 29),(R Z5150 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z6036,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,Z6873,Z3373,Z3373⟩⟩,⟨⟨Z767,(R (R Z4738 u8 8) u76 76),Z767,Z767⟩,⟨Z1628,Z5418,Z1628,Z1628⟩,⟨(R u113 Z2519 113),Z6216,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3644,(R Z7111 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3881,(R (R Z7419 u16 16) u80 80),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1116,(R Z4915 u76 76),Z1116,Z1116⟩,⟨Z2031,(R Z5620 u102 102),Z2031,Z2031⟩,⟨(R u63 Z2804 63),(R Z6462 u88 88),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z340,Z4246,Z7590,Z340⟩,⟨Z1345,(R (R (R Z5039 u60 60) u76 76) u124 124),Z1345,Z1345⟩,⟨(R Z2236 u99 99),(R (R (R Z5814 u60 60) u102 102) u124 124),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6724,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4518 u102 102),Z7832,(R Z559 u76 76)⟩,⟨(R u93 Z1494 93),Z5208,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z6074,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3463,(R (R Z6935 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z900,(R Z4761 u8 8),Z900,Z900⟩,⟨Z1723,(R Z5444 u100 100),Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6278,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3697,(R (R Z7194 u16 16) u80 80),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R (R Z7297 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u84 Z968 84),(R Z4815 u8 8),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u35 Z1820 35),(R (R Z5491 u60 60) u124 124),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u113 Z2605 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4064 u76 76),(R (R Z7445 u16 16) u80 80),(R (R Z189 u76 76) u100 100)⟩,⟨Z1167,(R Z4961 u76 76),Z1167,Z1167⟩,⟨(R u109 Z2128 109),(R Z5673 u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6528,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z429,(R (R Z4360 u60 60) u124 124),(R Z7683 u88 88),Z429⟩,⟨Z1377,(R Z5092 u100 100),Z1377,Z1377⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z5960,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3268 63),(R (R Z6788 u16 16) u80 80),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4592 u102 102) u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1530 93),Z5240,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2467,Z6120,Z2467,Z2467⟩,⟨Z3550,Z7000,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,Z7356,(R u1 Z36 1)⟩,⟨(R u84 Z1029 84),(R (R Z4849 u8 8) u100 100),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1837,(R (R Z5539 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z6364,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z268 u8 8),(R (R (R Z4112 u60 60) u76 76) u124 124),(R (R Z7471 u16 16) u80 80),(R Z268 u8 8)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z4986 u76 76),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2175,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2175,Z2175⟩,⟨Z2978,Z6610,Z2978,Z2978⟩⟩,⟨⟨Z491,(R (R Z4410 u60 60) u124 124),Z7743,Z491⟩,⟨Z1411,(R Z5118 u102 102),Z1411,Z1411⟩,⟨(R u109 Z2321 109),Z6004,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,Z6843,Z3328,Z3328⟩⟩,⟨⟨Z714,Z4676,Z714,Z714⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z5274 u60 60) u100 100) u124 124),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2507 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3614,(R (R Z7076 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3857,(R (R Z7405 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z4886 u8 8) u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1949,(R Z5588 u100 100),Z1949,Z1949⟩,⟨(R Z2760 u56 56),Z6418,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z314,(R (R Z4180 u60 60) u124 124),(R Z7505 u88 88),Z314⟩,⟨Z1311,(R (R Z5014 u76 76) u100 100),Z1311,Z1311⟩,⟨Z2199,(R (R (R Z5776 u60 60) u100 100) u124 124),Z2199,Z2199⟩,⟨(R u63 Z3017 63),Z6660,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z522,(R (R Z4458 u60 60) u124 124),Z7802,Z522⟩,⟨(R u29 Z1477 29),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),(R (R Z6044 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3427,Z6891,Z3427,Z3427⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4742 u8 8) u76 76) u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1632 u16 16),(R Z5423 u103 103),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2524 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3671,Z7154,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z115 65)⟩,⟨Z1138,(R Z4922 u76 76),Z1138,Z1138⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R (R Z5629 u60 60) u103 103) u124 124),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2817 120),(R Z6470 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4316,Z7616,(R Z349 u103 103)⟩,⟨Z1349,(R Z5045 u76 76),Z1349,Z1349⟩,⟨(R Z2240 u99 99),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3182 u61 61),(R (R Z6749 u16 16) u80 80),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R Z563 u76 76),Z4532,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1498 93),(R Z5212 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6081,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3488,(R (R Z6941 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z907 u20 20),(R Z4771 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1734 u33 33),(R (R Z5451 u60 60) u124 124),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2557 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3707,(R (R Z7198 u16 16) u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R (R Z7304 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u84 Z972 84),(R Z4820 u8 8),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u35 Z1824 35),(R (R Z5506 u60 60) u124 124),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R Z2626 u99 99),(R (R Z6340 u16 16) u80 80),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4074 u76 76),(R (R Z7449 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1190,(R Z4967 u76 76),Z1190,Z1190⟩,⟨Z2146,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2146,Z2146⟩,⟨(R u49 Z2901 49),Z6544,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4370,Z7690,(R u65 Z446 65)⟩,⟨Z1383,Z5097,Z1383,Z1383⟩,⟨(R u45 Z2298 45),Z5974,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u120 Z3305 120),(R Z6819 u88 88),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4604 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),Z5247,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2475,Z6138,Z2475,Z2475⟩,⟨Z3564,Z7020,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3820,Z7377,(R u1 Z40 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R (R Z4856 u8 8) u60 60) u124 124),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 Z1917 109),(R Z5557 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,Z6382,Z2731,Z2731⟩⟩,⟨⟨Z281,Z4133,(R (R Z7477 u16 16) u80 80),Z281⟩,⟨(R u29 Z1261 29),(R (R Z4994 u76 76) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2180,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2180,Z2180⟩,⟨Z2990,Z6618,Z2990,Z2990⟩⟩,⟨⟨Z503,Z4426,Z7749,Z503⟩,⟨Z1416,(R Z5129 u102 102),Z1416,Z1416⟩,⟨(R u109 Z2325 109),Z6012,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,Z6857,Z3337,Z3337⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4700 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5287 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),(R Z6188 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3618,(R (R Z7080 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z87,Z3873,(R (R Z7409 u16 16) u80 80),Z87⟩,⟨Z1098,(R Z4904 u76 76),Z1098,Z1098⟩,⟨Z1987,Z5596,Z1987,Z1987⟩,⟨(R u120 Z2771 120),Z6428,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z318,Z4210,Z7524,Z318⟩,⟨Z1321,(R (R Z5023 u76 76) u102 102),Z1321,Z1321⟩,⟨(R u35 Z2209 35),(R (R Z5791 u102 102) u103 103),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3045,Z6676,Z3045,Z3045⟩⟩,⟨⟨Z536,Z4472,Z7821,Z536⟩,⟨(R u93 Z1486 93),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),(R Z6054 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3451,Z6900,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4749 u8 8) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),Z5429,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),Z6242,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3679,(R (R Z7173 u16 16) u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3994 u8 8),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),(R Z4926 u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z5638,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u120 Z2868 120),(R Z6480 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z380,Z4328,(R Z7636 u88 88),Z380⟩,⟨Z1356,Z5059,Z1356,Z1356⟩,⟨Z2246,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2246,Z2246⟩,⟨Z3202,Z6757,Z3202,Z3202⟩⟩,⟨⟨Z569,(R (R Z4544 u60 60) u124 124),Z569,Z569⟩,⟨(R u29 Z1502 29),Z5220,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),Z6088,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3496,Z6946,Z3496,Z3496⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4775 u8 8) u102 102),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5464 u100 100) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2576 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3716,(R Z7230 u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,Z7325,(R u65 Z27 65)⟩,⟨Z982,(R (R Z4830 u8 8) u103 103),Z982,Z982⟩,⟨(R u35 Z1828 35),Z5519,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6348 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4084 u76 76) u100 100),(R (R Z7461 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R Z1197 u88 88),(R Z4972 u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2158,Z5693,Z2158,Z2158⟩,⟨(R u113 Z2928 113),Z6554,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z460,(R Z4382 u100 100),Z7713,Z460⟩,⟨Z1394,Z5103,Z1394,Z1394⟩,⟨(R u109 Z2313 109),(R Z5982 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,Z6829,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4614 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z5256,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2484 u80 80),Z6148,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3574,Z7066,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7395,(R u1 Z44 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R (R (R Z4865 u8 8) u60 60) u100 100) u124 124),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1934,(R Z5564 u103 103),Z1934,Z1934⟩,⟨Z2744,Z6392,Z2744,Z2744⟩⟩,⟨⟨Z290,Z4138,(R (R Z7482 u16 16) u80 80),Z290⟩,⟨(R u93 Z1287 93),(R Z5000 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2185,(R (R Z5744 u60 60) u124 124),Z2185,Z2185⟩,⟨(R Z2995 u124 124),Z6630,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4433 u102 102),Z7753,(R Z508 u76 76)⟩,⟨(R u84 Z1441 84),Z5141,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2330 45),Z6024,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3353,Z6866,Z3353,Z3353⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4733 u8 8) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1604 u127 127),(R (R Z5300 u60 60) u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2515 113),Z6202,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3635,Z7091,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R (R Z7413 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1107,(R Z4910 u76 76),Z1107,Z1107⟩,⟨(R u35 Z1995 35),(R Z5610 u100 100),(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R Z2785 u102 102),Z6442,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z329,(R Z4220 u102 102),Z7551,Z329⟩,⟨Z1328,(R (R Z5030 u76 76) u103 103),Z1328,Z1328⟩,⟨Z2221,(R Z5800 u102 102),Z2221,Z2221⟩,⟨(R (R Z3050 u124 124) u127 127),Z6694,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z555,(R (R Z4502 u60 60) u124 124),Z7828,Z555⟩,⟨(R u93 Z1490 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6062,Z2382,Z2382⟩,⟨Z3456,Z6907,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4756 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5438,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z6256,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3688,(R (R Z7189 u16 16) u80 80),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4020 u8 8) u103 103),(R (R (R Z7433 u16 16) u80 80) u88 88),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1147 u88 88),(R (R (R Z4934 u60 60) u76 76) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2095 45),(R (R Z5650 u60 60) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2874 120),Z6494,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4336 u102 102),(R Z7651 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1360,(R Z5064 u102 102),Z1360,Z1360⟩,⟨Z2253,(R (R Z5854 u60 60) u124 124),Z2253,Z2253⟩,⟨Z3208,Z6777,Z3208,Z3208⟩⟩,⟨⟨Z579,(R (R Z4556 u100 100) u102 102),Z579,Z579⟩,⟨(R u29 Z1506 29),Z5228,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2452,Z6096,Z2452,Z2452⟩,⟨Z3505,Z6961,Z3505,Z3505⟩⟩,⟨⟨Z927,(R Z4801 u8 8),Z927,Z927⟩,⟨(R u35 Z1770 35),(R (R Z5473 u102 102) u103 103),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u49 Z2586 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3733,Z7249,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R (R Z7293 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z959 u20 20),(R (R (R Z4810 u8 8) u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z5483 u103 103),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u49 (R u35 Z2591 35) 49),(R (R Z6324 u16 16) u80 80),(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4042 u8 8),(R (R Z7439 u16 16) u80 80),(R (R Z167 u8 8) u20 20)⟩,⟨Z1155,(R (R Z4957 u76 76) u102 102),Z1155,Z1155⟩,⟨(R u109 Z2116 109),(R (R Z5664 u100 100) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6512,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4350,(R Z7670 u88 88),(R u1 Z408 1)⟩,⟨Z1370,Z5071,Z1370,Z1370⟩,⟨(R Z2266 u60 60),Z5954,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6785 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4580 u60 60) u100 100) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5237 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2460 u16 16),Z6114,(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3545,Z6994,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3797,Z7352,(R u65 Z32 65)⟩,⟨(R u84 Z1023 84),(R (R Z4841 u8 8) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1833,Z5530,Z1833,Z1833⟩,⟨(R u49 Z2682 49),Z6358,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z256,(R Z4104 u76 76),(R (R Z7467 u16 16) u80 80),Z256⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z4981 u76 76) u100 100),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2165,(R Z5712 u100 100),Z2165,Z2165⟩,⟨Z2956,Z6604,Z2956,Z2956⟩⟩,⟨⟨Z475,(R Z4392 u103 103),Z7732,Z475⟩,⟨Z1408,(R (R Z5112 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z5992,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,Z6840,Z3323,Z3323⟩⟩,⟨⟨(R Z694 u16 16),Z4654,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5269 u100 100) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),Z6158,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3595,(R (R Z7072 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R (R Z7401 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),(R (R Z4874 u8 8) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1945,(R (R Z5578 u60 60) u124 124),Z1945,Z1945⟩,⟨(R Z2756 u56 56),Z6408,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z298 u102 102),Z4162,Z7494,(R Z298 u102 102)⟩,⟨Z1307,(R (R (R Z5009 u60 60) u76 76) u124 124),Z1307,Z1307⟩,⟨(R u35 Z2191 35),(R (R Z5766 u100 100) u103 103),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R u63 Z3011 63),Z6654,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z517,Z4445,Z7799,Z517⟩,⟨(R u29 Z1473 29),(R (R (R Z5154 u60 60) u100 100) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),Z6038,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3375,Z6883,Z3375,Z3375⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4739 u8 8) u76 76),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1629 u16 16),Z5419,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2521 113),Z6220,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3645,(R Z7116 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3882,(R (R Z7421 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1119,(R Z4916 u76 76),Z1119,Z1119⟩,⟨Z2032,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2032,Z2032⟩,⟨(R u63 Z2805 63),(R Z6464 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z343,Z4248,Z7613,Z343⟩,⟨Z1346,(R Z5040 u76 76),Z1346,Z1346⟩,⟨(R Z2237 u99 99),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3158,Z6725,Z3158,Z3158⟩⟩,⟨⟨(R Z560 u76 76),(R Z4520 u102 102),Z7842,(R Z560 u76 76)⟩,⟨(R u93 Z1495 93),Z5209,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2393 45),Z6076,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3464,(R (R Z6936 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z904 u20 20),(R (R (R Z4765 u8 8) u60 60) u124 124),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1729,(R Z5446 u103 103),Z1729,Z1729⟩,⟨(R u113 Z2554 113),Z6280,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3703,(R (R Z7195 u16 16) u80 80),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R (R Z7299 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u84 Z969 84),(R (R Z4816 u8 8) u100 100),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u35 Z1821 35),Z5494,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u113 Z2612 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,(R Z4065 u76 76),(R (R Z7446 u16 16) u80 80),Z194⟩,⟨Z1170,(R (R (R Z4963 u60 60) u76 76) u124 124),Z1170,Z1170⟩,⟨Z2133,(R Z5675 u102 102),Z2133,Z2133⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6538,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4362,(R Z7684 u88 88),(R u65 Z434 65)⟩,⟨Z1378,(R Z5093 u102 102),Z1378,Z1378⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z5962,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3274 63),(R (R Z6790 u16 16) u80 80),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4594 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1531 93),Z5242,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2469,(R Z6122 u88 88),Z2469,Z2469⟩,⟨Z3559,Z7009,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,Z7360,(R u1 Z37 1)⟩,⟨(R u84 Z1030 84),(R (R Z4850 u8 8) u102 102),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1838,(R Z5545 u100 100),Z1838,Z1838⟩,⟨(R u113 Z2719 113),Z6376,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4114 u76 76),(R (R Z7472 u16 16) u80 80),(R Z270 u8 8)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z4988 u60 60) u76 76) u124 124),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2176,(R Z5723 u102 102),Z2176,Z2176⟩,⟨Z2979,Z6612,Z2979,Z2979⟩⟩,⟨⟨Z492,(R (R Z4412 u60 60) u124 124),Z7745,Z492⟩,⟨Z1412,(R Z5119 u103 103),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6006,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3331,Z6844,Z3331,Z3331⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4682 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5275 u100 100),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2508 113),Z6178,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3615,(R (R Z7077 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R (R Z7406 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1091,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1091,Z1091⟩,⟨(R u35 Z1978 35),(R Z5590 u103 103),(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R u120 Z2762 120),Z6420,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z315,Z4184,Z7512,Z315⟩,⟨Z1315,(R (R (R (R Z5018 u60 60) u76 76) u100 100) u124 124),Z1315,Z1315⟩,⟨(R u35 Z2203 35),(R Z5777 u100 100),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R u63 Z3018 63),Z6662,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z524,(R (R Z4460 u60 60) u124 124),Z7813,Z524⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5163 u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2339 45),Z6046,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3430,Z6894,Z3430,Z3430⟩⟩,⟨⟨Z776,(R (R (R Z4743 u8 8) u76 76) u103 103),Z776,Z776⟩,⟨Z1639,Z5425,Z1639,Z1639⟩,⟨(R u49 Z2525 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3672,Z7156,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u65 Z116 65)⟩,⟨Z1139,(R Z4923 u76 76),Z1139,Z1139⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5630 u103 103),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u120 Z2820 120),(R Z6472 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z350 u103 103),Z4318,Z7617,(R Z350 u103 103)⟩,⟨Z1353,(R (R (R Z5048 u60 60) u76 76) u124 124),Z1353,Z1353⟩,⟨(R Z2241 u99 99),(R Z5826 u103 103),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3183 u61 61),Z6753,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z564,Z4534,Z564,Z564⟩,⟨(R u93 Z1499 93),(R Z5214 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2397 45),Z6082,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3489,(R (R Z6942 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z908,(R Z4772 u8 8),Z908,Z908⟩,⟨(R Z1735 u33 33),Z5452,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2558 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3708,(R (R Z7199 u16 16) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R (R Z7305 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z979,(R (R (R Z4823 u8 8) u60 60) u124 124),Z979,Z979⟩,⟨(R u35 Z1825 35),Z5509,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2628,(R (R Z6341 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),(R Z4077 u76 76),(R (R Z7450 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1193,(R Z4968 u76 76),Z1193,Z1193⟩,⟨Z2150,(R Z5685 u103 103),Z2150,Z2150⟩,⟨(R u49 Z2907 49),Z6546,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4373,Z7696,(R u65 Z447 65)⟩,⟨Z1386,(R (R Z5099 u60 60) u124 124),Z1386,Z1386⟩,⟨(R u45 Z2302 45),Z5976,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3306,(R Z6821 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4609 u60 60) u102 102) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1535 93),(R Z5248 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2478,Z6140,Z2478,Z2478⟩,⟨Z3566,Z7030,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,Z7380,(R u1 Z41 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R (R Z4859 u8 8) u100 100) u102 102),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5560 u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2734,Z6384,Z2734,Z2734⟩⟩,⟨⟨Z284,Z4134,(R (R Z7478 u16 16) u80 80),Z284⟩,⟨Z1278,(R Z4996 u76 76),Z1278,Z1278⟩,⟨Z2182,(R (R Z5735 u60 60) u124 124),Z2182,Z2182⟩,⟨Z2991,Z6620,Z2991,Z2991⟩⟩,⟨⟨Z504,Z4428,Z7750,Z504⟩,⟨Z1419,Z5133,Z1419,Z1419⟩,⟨(R u109 Z2326 109),Z6014,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,Z6858,Z3339,Z3339⟩⟩,⟨⟨Z722,Z4702,Z722,Z722⟩,⟨(R u93 Z1590 93),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z6192,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3619,(R (R Z7081 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3874,(R (R Z7410 u16 16) u80 80),Z88⟩,⟨Z1099,(R Z4907 u76 76),Z1099,Z1099⟩,⟨(R u35 Z1990 35),Z5603,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R u120 Z2773 120),Z6430,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z320,Z4212,Z7525,Z320⟩,⟨Z1322,(R (R (R (R Z5026 u60 60) u76 76) u102 102) u124 124),Z1322,Z1322⟩,⟨Z2212,(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),Z2212,Z2212⟩,⟨(R (R Z3046 u124 124) u127 127),Z6678,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z550,(R Z4476 u100 100),Z7822,Z550⟩,⟨(R u93 Z1487 93),Z5173,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),(R Z6056 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3452,(R (R Z6902 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4751 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5431,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R Z6246 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3680,Z7177,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3997 u8 8),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),(R (R Z4928 u76 76) u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2083,(R (R Z5640 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u120 Z2869 120),(R Z6484 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z383,(R Z4330 u100 100),(R Z7644 u88 88),Z383⟩,⟨Z1357,Z5060,Z1357,Z1357⟩,⟨Z2247,(R (R Z5840 u60 60) u124 124),Z2247,Z2247⟩,⟨Z3205,(R (R Z6764 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z573,Z4546,Z573,Z573⟩,⟨(R u29 Z1503 29),Z5222,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),Z6090,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3498,Z6949,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5465 u100 100) u103 103),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2577 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3719,(R Z7231 u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R Z7336 u88 88),(R u65 Z28 65)⟩,⟨Z988,(R Z4831 u8 8),Z988,Z988⟩,⟨Z1829,(R Z5524 u103 103),Z1829,Z1829⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6350,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4086 u76 76) u102 102),(R (R Z7462 u16 16) u80 80),(R u65 Z239 65)⟩,⟨(R Z1198 u88 88),(R Z4973 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2159,(R (R Z5695 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u113 Z2933 113),Z6556,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z465,(R Z4384 u100 100),Z7714,Z465⟩,⟨Z1395,(R Z5106 u102 102),Z1395,Z1395⟩,⟨(R u109 Z2314 109),(R Z5984 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,Z6831,Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4616 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z5262,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2485 u80 80),Z6150,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3575,(R (R Z7068 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3842,Z7397,(R u1 Z45 1)⟩,⟨Z1042,(R (R Z4866 u8 8) u100 100),Z1042,Z1042⟩,⟨Z1936,(R (R Z5569 u60 60) u124 124),Z1936,Z1936⟩,⟨Z2751,Z6396,Z2751,Z2751⟩⟩,⟨⟨Z294,Z4140,(R (R Z7484 u16 16) u80 80),Z294⟩,⟨(R u93 Z1292 93),(R (R Z5003 u76 76) u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2186,(R (R Z5750 u60 60) u124 124),Z2186,Z2186⟩,⟨(R Z2996 u124 124),Z6632,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4434 u102 102),Z7754,(R Z509 u76 76)⟩,⟨(R u84 Z1444 84),Z5143,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2331 45),Z6026,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3357,Z6867,Z3357,Z3357⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4734 u8 8) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,(R (R Z5304 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6208,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3639,Z7100,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3878,(R (R Z7415 u16 16) u80 80),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1108,(R (R Z4911 u76 76) u100 100),Z1108,Z1108⟩,⟨(R u35 Z1996 35),(R Z5611 u100 100),(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2787,Z6444,Z2787,Z2787⟩⟩,⟨⟨Z331,Z4226,(R Z7571 u88 88),Z331⟩,⟨Z1330,(R (R (R (R Z5033 u60 60) u76 76) u103 103) u124 124),Z1330,Z1330⟩,⟨Z2222,(R Z5802 u102 102),Z2222,Z2222⟩,⟨(R Z3051 u127 127),Z6696,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z556,(R (R Z4504 u60 60) u124 124),Z7829,Z556⟩,⟨(R u93 Z1491 93),Z5181,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z6064,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3458,(R (R Z6932 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4758 u8 8) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5440 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6262,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3689,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4030 u8 8),(R (R Z7434 u16 16) u80 80),(R Z163 u8 8)⟩,⟨Z1148,(R Z4935 u76 76),Z1148,Z1148⟩,⟨(R u45 Z2096 45),(R Z5654 u102 102),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2877 120),Z6496,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4337 u103 103),(R Z7660 u88 88),(R Z402 u88 88)⟩,⟨Z1362,(R Z5065 u103 103),Z1362,Z1362⟩,⟨Z2255,(R (R Z5860 u60 60) u124 124),Z2255,Z2255⟩,⟨Z3209,(R (R Z6779 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z580,(R (R Z4558 u100 100) u103 103),Z580,Z580⟩,⟨(R u29 Z1507 29),Z5230,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2456,Z6106,Z2456,Z2456⟩,⟨Z3506,Z6966,Z3506,Z3506⟩⟩,⟨⟨Z934,(R (R Z4803 u8 8) u100 100),Z934,Z934⟩,⟨(R u35 Z1782 35),(R Z5476 u102 102),(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R u49 (R u35 Z2587 35) 49),(R (R Z6312 u16 16) u80 80),(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,⟨Z3735,Z7251,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u1 Z15 1)⟩,⟨(R Z960 u20 20),(R Z4813 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u35 (R Z1791 u33 33) 35),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u113 Z2602 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4050 u76 76),(R (R Z7442 u16 16) u80 80),(R u84 Z173 84)⟩,⟨Z1158,(R (R Z4958 u76 76) u103 103),Z1158,Z1158⟩,⟨(R u109 Z2121 109),(R Z5666 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6516,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4352,(R Z7671 u88 88),(R u1 Z415 1)⟩,⟨Z1374,Z5088,Z1374,Z1374⟩,⟨Z2269,Z5956,Z2269,Z2269⟩,⟨Z3264,(R (R Z6786 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨(R Z588 u16 16),(R Z4584 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5238 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2461 u16 16),Z6116,(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3546,Z6995,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,Z7354,(R u65 Z34 65)⟩,⟨(R u84 Z1024 84),(R (R (R Z4846 u8 8) u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1834,Z5536,Z1834,Z1834⟩,⟨(R u113 Z2708 113),Z6360,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z265,(R (R (R Z4109 u60 60) u76 76) u124 124),(R (R Z7468 u16 16) u80 80),Z265⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z4983 u76 76) u103 103),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2166,(R (R (R Z5714 u60 60) u100 100) u124 124),Z2166,Z2166⟩,⟨Z2965,Z6606,Z2965,Z2965⟩⟩,⟨⟨Z476,Z4402,Z7741,Z476⟩,⟨Z1409,Z5113,Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z5998,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,Z6841,Z3325,Z3325⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4662 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5270 u100 100),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6162,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3596,(R (R Z7074 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3855,(R (R Z7403 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1946,Z5579,Z1946,Z1946⟩,⟨(R Z2757 u56 56),Z6410,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z299 u102 102),Z4170,Z7497,(R Z299 u102 102)⟩,⟨Z1309,(R Z5010 u76 76),Z1309,Z1309⟩,⟨(R u35 Z2197 35),(R Z5769 u100 100),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R u63 Z3012 63),Z6656,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z518,Z4449,Z7800,Z518⟩,⟨(R u29 Z1474 29),(R (R Z5157 u102 102) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),Z6040,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3385,(R (R Z6886 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4740 u8 8) u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1630 u16 16),(R Z5421 u100 100),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2522,Z6224,Z2522,Z2522⟩,⟨Z3649,(R Z7117 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3883,(R (R Z7422 u16 16) u80 80),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1120,(R (R (R Z4918 u60 60) u76 76) u124 124),Z1120,Z1120⟩,⟨Z2035,(R Z5623 u102 102),Z2035,Z2035⟩,⟨(R u63 Z2807 63),(R Z6466 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z347,Z4313,Z7614,Z347⟩,⟨Z1347,(R Z5042 u76 76),Z1347,Z1347⟩,⟨Z2238,(R Z5821 u103 103),Z2238,Z2238⟩,⟨Z3169,Z6746,Z3169,Z3169⟩⟩,⟨⟨(R Z561 u76 76),(R Z4524 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1496 93),Z5210,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6078,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3465,(R (R Z6938 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z905 u20 20),(R Z4769 u8 8),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1730,Z5447,Z1730,Z1730⟩,⟨(R u113 Z2555 113),Z6284,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3704,(R (R Z7196 u16 16) u80 80),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R (R Z7300 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u84 Z970 84),(R (R Z4817 u8 8) u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u35 Z1822 35),(R (R Z5496 u60 60) u124 124),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u113 Z2614 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4070 u76 76),(R (R Z7447 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1172,(R Z4964 u76 76),Z1172,Z1172⟩,⟨Z2136,(R (R (R Z5677 u60 60) u102 102) u124 124),Z2136,Z2136⟩,⟨Z2893,Z6540,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z440 65),Z4364,(R Z7687 u88 88),(R u65 Z440 65)⟩,⟨Z1380,(R Z5094 u103 103),Z1380,Z1380⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z5970 u16 16) u80 80),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3280,(R (R Z6791 u16 16) u80 80),Z3280,Z3280⟩⟩,⟨⟨Z618,(R Z4596 u102 102),Z618,Z618⟩,⟨(R u93 Z1532 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2472,Z6130,Z2472,Z2472⟩,⟨Z3561,Z7016,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,Z7371,(R u1 Z38 1)⟩,⟨(R u84 Z1031 84),(R (R Z4851 u8 8) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1873 45),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2720 113),Z6378,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z275,Z4124,(R (R Z7473 u16 16) u80 80),Z275⟩,⟨(R u29 Z1255 29),(R Z4989 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2177,(R Z5726 u103 103),Z2177,Z2177⟩,⟨Z2982,Z6614,Z2982,Z2982⟩⟩,⟨⟨Z495,Z4416,Z7747,Z495⟩,⟨Z1413,Z5122,Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z6008,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,Z6847,Z3333,Z3333⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4684 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5280 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z6180,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3616,(R (R Z7078 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R (R Z7407 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1095,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1095,Z1095⟩,⟨(R u35 Z1983 35),Z5593,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨(R u120 Z2764 120),Z6424,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z316,Z4194,Z7515,Z316⟩,⟨Z1316,(R (R (R Z5021 u76 76) u102 102) u103 103),Z1316,Z1316⟩,⟨(R u35 Z2204 35),(R (R (R Z5780 u60 60) u100 100) u124 124),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R Z3023 u60 60),Z6666,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z528,Z4462,Z7818,Z528⟩,⟨(R u93 Z1484 93),(R Z5166 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),Z6048,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3433,Z6896,Z3433,Z3433⟩⟩,⟨⟨Z830,(R (R Z4744 u8 8) u76 76),Z830,Z830⟩,⟨(R (R Z1653 u80 80) u88 88),Z5426,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z6238,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3675,Z7168,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3954,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z117 65)⟩,⟨Z1140,(R Z4924 u76 76),Z1140,Z1140⟩,⟨(R (R Z2056 u8 8) u56 56),Z5633,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6474 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),Z4320,Z7628,(R Z351 u103 103)⟩,⟨Z1354,(R (R (R Z5054 u60 60) u76 76) u124 124),Z1354,Z1354⟩,⟨Z2242,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2242,Z2242⟩,⟨Z3195,Z6754,Z3195,Z3195⟩⟩,⟨⟨Z567,Z4536,Z567,Z567⟩,⟨Z1500,Z5217,Z1500,Z1500⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6084,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3491,(R (R Z6944 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u84 Z920 84),(R Z4773 u8 8),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1736 u33 33),Z5459,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2574,(R (R Z6298 u16 16) u80 80),Z2574,Z2574⟩,⟨Z3710,(R (R Z7200 u16 16) u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R (R Z7306 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z980,(R Z4824 u8 8),Z980,Z980⟩,⟨(R u35 Z1826 35),Z5516,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z6344 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4078 u76 76),(R (R Z7451 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),(R (R Z4970 u76 76) u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2151,Z5688,Z2151,Z2151⟩,⟨(R u113 Z2921 113),Z6550,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z455,Z4378,Z7705,Z455⟩,⟨Z1388,Z5100,Z1388,Z1388⟩,⟨(R u45 Z2306 45),Z5978,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u120 Z3310 120),(R Z6824 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),Z5253,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2482,Z6144,Z2482,Z2482⟩,⟨Z3569,(R (R Z7038 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,Z7381,(R u1 Z42 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R (R Z4860 u8 8) u100 100) u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1928,(R Z5561 u103 103),Z1928,Z1928⟩,⟨Z2742,Z6386,Z2742,Z2742⟩⟩,⟨⟨Z285,Z4136,(R (R Z7480 u16 16) u80 80),Z285⟩,⟨(R u93 Z1281 93),(R Z4997 u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2183,Z5738,Z2183,Z2183⟩,⟨(R Z2993 u124 124),Z6622,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4430 u100 100),Z7751,(R Z506 u76 76)⟩,⟨Z1425,(R (R Z5135 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u109 Z2328 109),Z6016,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3351,Z6862,Z3351,Z3351⟩⟩,⟨⟨Z724,(R (R Z4722 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1591 93),Z5293,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),Z6194,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3620,Z7082,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z89 1)⟩,⟨Z1105,(R Z4908 u76 76),Z1105,Z1105⟩,⟨Z1993,(R (R Z5605 u60 60) u124 124),Z1993,Z1993⟩,⟨(R u120 Z2775 120),Z6432,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4216 u100 100),Z7547,(R Z323 u8 8)⟩,⟨Z1323,(R (R Z5027 u76 76) u102 102),Z1323,Z1323⟩,⟨Z2218,(R Z5797 u102 102),Z2218,Z2218⟩,⟨(R (R Z3047 u124 124) u127 127),Z6680,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z551,Z4486,Z7823,Z551⟩,⟨(R u93 Z1488 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),Z6058,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3454,Z6903,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4754 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5434 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z6252,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3682,Z7181,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4006 u8 8),(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z139 u99 99)⟩,⟨(R Z1145 u88 88),(R (R Z4929 u76 76) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),Z5641,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2871 120),(R Z6488 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z386,(R Z4332 u100 100),(R Z7645 u88 88),Z386⟩,⟨Z1358,Z5062,Z1358,Z1358⟩,⟨Z2249,(R (R Z5844 u60 60) u124 124),Z2249,Z2249⟩,⟨Z3206,Z6768,Z3206,Z3206⟩⟩,⟨⟨Z574,(R (R Z4553 u100 100) u102 102),Z574,Z574⟩,⟨(R u29 Z1504 29),(R Z5226 u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6092,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3500,Z6952,Z3500,Z3500⟩⟩,⟨⟨(R u84 Z925 84),(R Z4782 u8 8),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5467 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R (R Z6306 u16 16) u80 80),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,⟨Z3722,(R Z7232 u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,(R Z7341 u88 88),(R u65 Z29 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z4835 u8 8) u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1830,Z5525,Z1830,Z1830⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6352,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z244,(R (R Z4088 u76 76) u102 102),(R (R Z7463 u16 16) u80 80),Z244⟩,⟨(R Z1199 u88 88),(R (R (R Z4976 u60 60) u76 76) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2160,(R (R Z5699 u60 60) u124 124),Z2160,Z2160⟩,⟨(R u113 Z2934 113),Z6560,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z466,(R Z4386 u102 102),Z7716,Z466⟩,⟨Z1396,(R Z5107 u103 103),Z1396,Z1396⟩,⟨(R u109 Z2315 109),Z5986,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3319,Z6832,Z3319,Z3319⟩⟩,⟨⟨Z671,(R Z4622 u103 103),Z671,Z671⟩,⟨(R u29 Z1556 29),Z5263,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2486 u80 80),Z6152,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3589,(R (R Z7069 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3843,(R (R Z7398 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4868 u8 8) u102 102) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,Z5572,Z1937,Z1937⟩,⟨Z2752,Z6398,Z2752,Z2752⟩⟩,⟨⟨(R Z295 u102 102),(R Z4152 u100 100),(R (R Z7485 u16 16) u80 80),(R Z295 u102 102)⟩,⟨(R u93 Z1293 93),(R (R Z5004 u76 76) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),Z2187,Z2187⟩,⟨Z2997,Z6636,Z2997,Z2997⟩⟩,⟨⟨(R Z511 u76 76),(R Z4436 u102 102),Z7758,(R Z511 u76 76)⟩,⟨(R u84 Z1450 84),(R (R Z5145 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2332 45),Z6030,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3359,Z6868,Z3359,Z3359⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4736 u8 8) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1624,Z5305,Z1624,Z1624⟩,⟨(R u113 Z2517 113),Z6210,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3641,Z7105,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R (R Z7416 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1111,(R (R Z4912 u76 76) u102 102),Z1111,Z1111⟩,⟨Z2001,(R (R (R Z5614 u60 60) u100 100) u124 124),Z2001,Z2001⟩,⟨(R u63 Z2801 63),(R Z6452 u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z332,(R (R Z4242 u60 60) u124 124),(R Z7577 u88 88),Z332⟩,⟨Z1335,(R (R Z5034 u76 76) u103 103),Z1335,Z1335⟩,⟨Z2225,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6714,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z557,(R Z4514 u100 100),Z7830,Z557⟩,⟨(R u93 Z1492 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2384 45),Z6070,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3460,(R (R Z6933 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4759 u8 8) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5441,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6266,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3690,(R (R Z7191 u16 16) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4032 u8 8),(R (R Z7436 u16 16) u80 80),(R (R Z164 u8 8) u20 20)⟩,⟨Z1149,(R Z4952 u76 76),Z1149,Z1149⟩,⟨(R Z2107 u33 33),Z5658,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u120 Z2878 120),Z6502,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4338 u103 103),(R Z7667 u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1364,Z5067,Z1364,Z1364⟩,⟨Z2257,(R (R Z5866 u60 60) u124 124),Z2257,Z2257⟩,⟨(R u63 (R Z3232 u61 61) 63),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u63 (R Z3232 u61 61) 63),(R u63 (R Z3232 u61 61) 63)⟩⟩,⟨⟨Z581,(R (R Z4560 u100 100) u103 103),Z581,Z581⟩,⟨(R u29 Z1508 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2457 u16 16),(R (R Z6109 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3531,(R Z6975 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z936,(R (R Z4804 u8 8) u102 102),Z936,Z936⟩,⟨(R u35 Z1783 35),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u35 Z1783 35),(R u35 Z1783 35)⟩,⟨(R u49 Z2588 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3737,Z7266,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3759,(R (R Z7296 u16 16) u80 80),(R (R u1 Z18 1) u33 33)⟩,⟨(R u84 Z967 84),(R Z4814 u8 8),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u35 Z1819 35),(R Z5486 u103 103),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u113 Z2603 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4062 u76 76),(R (R Z7443 u16 16) u80 80),(R u84 Z179 84)⟩,⟨Z1164,(R Z4960 u76 76),Z1164,Z1164⟩,⟨(R u109 Z2122 109),(R (R (R Z5669 u60 60) u100 100) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6524,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4358 u60 60) u124 124),(R Z7672 u88 88),(R u1 Z421 1)⟩,⟨Z1376,Z5089,Z1376,Z1376⟩,⟨(R (R Z2291 u76 76) u124 124),Z5958,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u63 Z3267 63),(R (R Z6787 u16 16) u80 80),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z589,(R (R Z4590 u102 102) u103 103),Z589,Z589⟩,⟨(R u93 Z1529 93),(R Z5239 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2466,Z6118,Z2466,Z2466⟩,⟨Z3547,Z6996,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z7355,Z35⟩,⟨(R u84 Z1025 84),(R Z4847 u8 8),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1835,Z5537,Z1835,Z1835⟩,⟨(R u113 Z2713 113),Z6362,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z267,(R (R (R Z4110 u60 60) u76 76) u124 124),(R (R Z7469 u16 16) u80 80),Z267⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4985 u76 76),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2171,(R Z5720 u102 102),Z2171,Z2171⟩,⟨(R Z2970 u60 60),Z6608,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z478,(R (R Z4409 u60 60) u124 124),Z7742,Z478⟩,⟨Z1410,(R Z5117 u100 100),Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z6000,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,Z6842,Z3327,Z3327⟩⟩,⟨⟨Z696,Z4666,Z696,Z696⟩,⟨(R u29 Z1567 29),(R Z5271 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z6164,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3613,(R (R Z7075 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3856,(R (R Z7404 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R (R Z4881 u8 8) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1948,(R (R Z5584 u60 60) u124 124),Z1948,Z1948⟩,⟨(R Z2758 u56 56),Z6412,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z300,(R (R Z4178 u60 60) u124 124),Z7500,Z300⟩,⟨Z1310,(R (R (R Z5013 u76 76) u100 100) u103 103),Z1310,Z1310⟩,⟨(R u35 Z2198 35),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u63 Z3016 63),Z6658,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z519,Z4452,Z7801,Z519⟩,⟨(R u29 Z1475 29),(R Z5158 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2337 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3410,Z6887,Z3410,Z3410⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4741 u8 8) u76 76) u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1631 u16 16),(R Z5422 u102 102),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2523 49),Z6228,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3651,Z7150,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3884,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1131,(R Z4919 u76 76),Z1131,Z1131⟩,⟨Z2041,(R Z5627 u103 103),Z2041,Z2041⟩,⟨(R Z2810 u56 56),(R Z6468 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z348 u103 103),Z4314,Z7615,(R Z348 u103 103)⟩,⟨Z1348,(R (R (R Z5044 u60 60) u76 76) u124 124),Z1348,Z1348⟩,⟨(R Z2239 u99 99),(R Z5823 u103 103),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3181 u61 61),Z6748,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R Z562 u76 76),Z4526,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),Z5211,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),Z6080,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3467,(R (R Z6940 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R Z906 u20 20),(R Z4770 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1733 u33 33),Z5449,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2556 113),Z6288,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3706,(R (R Z7197 u16 16) u80 80),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R (R Z7302 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u84 Z971 84),(R (R Z4818 u8 8) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u35 Z1823 35),(R (R Z5500 u60 60) u124 124),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u113 Z2616 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z218,(R Z4072 u76 76),(R (R Z7448 u16 16) u80 80),Z218⟩,⟨Z1186,(R Z4966 u76 76),Z1186,Z1186⟩,⟨Z2144,(R Z5682 u103 103),Z2144,Z2144⟩,⟨(R u49 Z2895 49),Z6542,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4369,Z7689,(R u65 Z441 65)⟩,⟨Z1381,Z5096,Z1381,Z1381⟩,⟨(R u45 Z2297 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u120 Z3304 120),(R (R Z6792 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4602 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),Z5245,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2473,Z6132,Z2473,Z2473⟩,⟨Z3563,Z7017,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,Z7375,(R u1 Z39 1)⟩,⟨(R u84 Z1035 84),(R Z4852 u8 8),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u45 Z1886 45),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2726 113),Z6380,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z276,Z4130,(R (R Z7474 u16 16) u80 80),Z276⟩,⟨(R u29 Z1260 29),(R (R Z4993 u76 76) u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2178,(R Z5727 u103 103),Z2178,Z2178⟩,⟨Z2989,Z6616,Z2989,Z2989⟩⟩,⟨⟨Z502,Z4422,Z7748,Z502⟩,⟨Z1414,(R (R Z5124 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z6010,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,Z6856,Z3335,Z3335⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4698 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z6182,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3617,(R (R Z7079 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R (R Z7408 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1096,(R (R (R Z4901 u8 8) u60 60) u124 124),Z1096,Z1096⟩,⟨(R u35 Z1984 35),(R (R Z5595 u60 60) u124 124),(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2769,Z6426,Z2769,Z2769⟩⟩,⟨⟨Z317,Z4196,Z7516,Z317⟩,⟨Z1317,(R (R Z5022 u76 76) u102 102),Z1317,Z1317⟩,⟨Z2205,(R (R (R Z5786 u60 60) u100 100) u124 124),Z2205,Z2205⟩,⟨Z3041,Z6674,Z3041,Z3041⟩⟩,⟨⟨Z531,Z4470,Z7820,Z531⟩,⟨(R u93 Z1485 93),(R Z5167 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z6050,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3434,Z6898,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z4748 u8 8) u60 60) u76 76) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),(R (R Z5428 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2527 49),Z6240,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3677,Z7169,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3990 u8 8),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),(R Z4925 u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 Z2076 120),(R (R Z5635 u60 60) u124 124),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2867 120),(R Z6478 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4326,Z7629,(R Z352 u103 103)⟩,⟨Z1355,Z5058,Z1355,Z1355⟩,⟨Z2243,(R Z5830 u103 103),Z2243,Z2243⟩,⟨Z3196,Z6756,Z3196,Z3196⟩⟩,⟨⟨Z568,(R (R Z4542 u60 60) u124 124),Z568,Z568⟩,⟨(R u29 Z1501 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z6086,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,(R (R Z6945 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4774 u8 8) u100 100),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1737 u33 33),(R (R Z5461 u60 60) u124 124),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2575,(R (R Z6300 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3715,Z7220,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3771,Z7314,(R u65 Z26 65)⟩,⟨Z981,(R (R Z4829 u8 8) u102 102),Z981,Z981⟩,⟨(R u35 Z1827 35),(R (R Z5518 u60 60) u124 124),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6346 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4080 u76 76),(R (R Z7452 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),(R (R Z4971 u76 76) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,(R (R Z5690 u60 60) u124 124),Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z6552,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z459,Z4380,Z7711,Z459⟩,⟨Z1392,Z5102,Z1392,Z1392⟩,⟨(R (R u45 Z2312 45) u61 61),Z5980,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6825 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4612 u60 60) u102 102) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,(R (R Z5255 u60 60) u124 124),Z1553,Z1553⟩,⟨(R Z2483 u80 80),Z6146,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3572,Z7061,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,Z7386,(R u1 Z43 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4862 u8 8) u100 100),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1931,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1931,Z1931⟩,⟨Z2743,Z6388,Z2743,Z2743⟩⟩,⟨⟨Z287,Z4137,(R (R Z7481 u16 16) u80 80),Z287⟩,⟨(R u93 Z1286 93),(R (R (R Z4999 u60 60) u76 76) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2184,(R (R Z5740 u60 60) u124 124),Z2184,Z2184⟩,⟨(R Z2994 u124 124),Z6624,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4432 u100 100),Z7752,(R Z507 u76 76)⟩,⟨Z1440,(R Z5139 u102 102),Z1440,Z1440⟩,⟨Z2329,Z6020,Z2329,Z2329⟩,⟨Z3352,Z6863,Z3352,Z3352⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4724 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z6196,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3633,Z7084,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R (R Z7412 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1106,(R Z4909 u76 76),Z1106,Z1106⟩,⟨(R u35 Z1994 35),(R (R Z5608 u100 100) u102 102),(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨Z2778,Z6434,Z2778,Z2778⟩⟩,⟨⟨Z328,(R Z4218 u102 102),Z7548,Z328⟩,⟨Z1327,(R (R Z5029 u76 76) u103 103),Z1327,Z1327⟩,⟨Z2219,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2219,Z2219⟩,⟨(R (R Z3048 u124 124) u127 127),Z6692,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z554,(R (R Z4501 u60 60) u124 124),Z7826,Z554⟩,⟨(R u93 Z1489 93),Z5178,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),Z6060,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3455,Z6904,Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4755 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5436,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6254,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3684,(R (R Z7188 u16 16) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4016 u8 8) u102 102),(R (R (R Z7432 u16 16) u80 80) u88 88),Z141⟩,⟨Z1146,(R Z4931 u76 76),Z1146,Z1146⟩,⟨(R u45 Z2090 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2872 120),(R Z6489 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z392,(R Z4334 u102 102),(R Z7646 u88 88),Z392⟩,⟨Z1359,(R Z5063 u100 100),Z1359,Z1359⟩,⟨Z2251,(R (R Z5850 u60 60) u124 124),Z2251,Z2251⟩,⟨Z3207,Z6772,Z3207,Z3207⟩⟩,⟨⟨Z575,(R (R Z4554 u100 100) u102 102),Z575,Z575⟩,⟨(R u29 Z1505 29),(R Z5227 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,Z6094,Z2435,Z2435⟩,⟨Z3501,Z6954,Z3501,Z3501⟩⟩,⟨⟨Z926,(R Z4799 u8 8),Z926,Z926⟩,⟨(R Z1762 u100 100),(R (R (R Z5470 u60 60) u100 100) u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2579 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3729,Z7241,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3794,Z7346,(R u65 Z30 65)⟩,⟨(R u84 Z1018 84),(R Z4836 u8 8),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1831,Z5527,Z1831,Z1831⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z6354 u88 88),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z247,(R Z4094 u76 76),(R (R Z7464 u16 16) u80 80),Z247⟩,⟨Z1200,(R Z4977 u76 76),Z1200,Z1200⟩,⟨Z2162,(R (R Z5705 u60 60) u124 124),Z2162,Z2162⟩,⟨Z2942,Z6564,Z2942,Z2942⟩⟩,⟨⟨Z471,(R Z4388 u102 102),Z7717,Z471⟩,⟨Z1406,Z5109,Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z5988,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3320,Z6837,Z3320,Z3320⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5265 u60 60) u124 124),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2487 u80 80),Z6154,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3591,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3847,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),(R (R Z4869 u8 8) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R (R Z5574 u60 60) u124 124),Z1940,Z1940⟩,⟨Z2753,(R Z6402 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z296 u102 102),(R Z4154 u102 102),(R (R Z7486 u16 16) u80 80),(R Z296 u102 102)⟩,⟨(R u93 Z1299 93),(R Z5006 u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2188,(R (R Z5762 u100 100) u103 103),Z2188,Z2188⟩,⟨(R Z2998 u124 124),Z6640,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z512,(R Z4438 u103 103),Z7797,Z512⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5148 u100 100) u102 102),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2333 45),Z6034,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3366,Z6872,Z3366,Z3366⟩⟩,⟨⟨Z750,(R (R Z4737 u8 8) u76 76),Z750,Z750⟩,⟨(R Z1627 u16 16),(R (R Z5310 u60 60) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2518 113),Z6214,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3642,Z7106,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R (R Z7418 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1114,(R (R Z4913 u76 76) u103 103),Z1114,Z1114⟩,⟨Z2030,(R Z5618 u102 102),Z2030,Z2030⟩,⟨(R u63 Z2802 63),(R Z6454 u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z334,(R (R Z4244 u60 60) u124 124),Z7581,Z334⟩,⟨Z1343,(R Z5037 u76 76),Z1343,Z1343⟩,⟨Z2231,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z558,(R Z4516 u100 100),Z7831,Z558⟩,⟨(R u93 Z1493 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6072,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3462,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z883,(R (R Z4760 u8 8) u103 103),Z883,Z883⟩,⟨Z1712,Z5443,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6270,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3691,(R (R Z7192 u16 16) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4038 u8 8) u60 60) u124 124),(R (R Z7437 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z1152,(R Z4953 u76 76),Z1152,Z1152⟩,⟨(R u109 Z2110 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2880 120),Z6504,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4340 u103 103),(R Z7668 u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1368,Z5068,Z1368,Z1368⟩,⟨Z2260,Z5886,Z2260,Z2260⟩,⟨(R u63 (R Z3234 u61 61) 63),(R (R Z6782 u16 16) u80 80),(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩,⟨⟨Z585,(R Z4568 u100 100),Z585,Z585⟩,⟨(R u29 Z1509 29),Z5233,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2458 u16 16),(R (R Z6110 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3536,Z6982,Z3536,Z3536⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4805 u8 8) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u35 (R Z1786 u33 33) 35),(R Z5479 u102 102),(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R u49 (R u35 Z2589 35) 49),(R (R Z6320 u16 16) u80 80),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,⟨Z3738,Z7274,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35536 ok35536)
