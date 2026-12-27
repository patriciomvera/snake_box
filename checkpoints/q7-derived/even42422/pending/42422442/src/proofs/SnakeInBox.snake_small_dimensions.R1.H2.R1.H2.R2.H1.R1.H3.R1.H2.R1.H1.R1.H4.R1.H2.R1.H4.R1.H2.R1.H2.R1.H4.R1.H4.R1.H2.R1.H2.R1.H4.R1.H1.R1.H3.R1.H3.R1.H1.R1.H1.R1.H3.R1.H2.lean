import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s30089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 127555697705040) (lf 57349)) (node (lf 131403384971407) (lf 117661435084876) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 1130531058946473992) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735787) (lf 792710503452688396) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1207006482449645572) (lf 3441021) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9002857884217955877012) (lf 8265105202209998159902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794711) (lf 1044925283906158628) (lf 794711) (lf 794711)) (node (lf 112434676557187077582389332) (lf 6493992585651732906004) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3691175943) (lf 1135001675037114412) (lf 3691175943) (lf 3691175943)) (node (lf 12953559213) (lf 1080959575597416494) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 1130531062973005892) (lf 942181) (lf 942181)) (node (lf 141303956283577) (lf 1153049058022850582) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7046750245) (lf 95669054717996) (lf 7046750245) (lf 7046750245)) (node (lf 125907840344261) (lf 9150548940839411433544) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205487820872) (lf 8560027915313891016712) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141303419248833) (lf 12348686374) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1089541) (lf 3375445) (lf 8707755023276515573828) (lf 1089541)) (node (lf 62126769446957) (lf 139652339056726) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845511) (lf 792718755963994124) (lf 16040845511) (lf 16040845511)) (node (lf 62129856946281) (lf 1044912086343876620) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1215997190170861574) (lf 12080930868) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 135801968418967) (lf 9297969755648862617644) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608356753915930) (lf 10402529318) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041812513980596) (lf 1044936278552674324) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1543675913) (lf 1116991674574110772) (lf 1543675913) (lf 1543675913)) (node (lf 8523341855) (lf 8855446060660679245876) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 127553751547984) (lf 1990891) (lf 1990891)) (node (lf 2072701) (lf 792723699739787300) (lf 2072701) (lf 2072701))) (node (node (lf 11745468587) (lf 109962840309806) (lf 11745468587) (lf 11745468587)) (node (lf 15503794375) (lf 9371954907919625748556) (lf 15503794375) (lf 15503794375)) (node (lf 109412288176133265261412394) (lf 9002803816279254106120) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3482023) (lf 135247849717798) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3342691) (lf 1071984262045827152) (lf 11074183301)) (node (lf 7717969971) (lf 9297933719155262193694) (lf 7717969971) (lf 7717969971)) (node (lf 1513271053890756680) (lf 1130511268139532302) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192107185) (lf 8560027918612425900046) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1171597) (lf 15033983072) (lf 1171597) (lf 1171597)) (node (lf 136352328261812) (lf 1008900880974118956) (lf 136352328261812) (lf 136352328261812)) (node (lf 1810525) (lf 891809493645049904) (lf 1810525) (lf 1810525)) (node (lf 140204444672231) (lf 1153052356423565332) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8191210140077751713934) (lf 1144019869408149568) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702576) (lf 7527172407557188288576) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241477) (lf 1130534364192292972) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544902529086) (lf 882795692287361060) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 97318390292645) (lf 131953475846196) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028807) (lf 1144052852273938516) (lf 7047028807) (lf 7047028807)) (node (lf 68726792233005) (lf 891787498379329544) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178789) (lf 1107986675215024176) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740197) (lf 7379562407478526738462) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 1044920335634071572) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 8560172033800502018062) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 1080953531370700830) (lf 14161207443) (lf 14161207443)) (node (lf 2056383) (lf 7527136368864564609070) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 138001864130628) (lf 15101321431) (lf 15101321431)) (node (lf 9150697582724241866934) (lf 828759098526138390) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88255274414894044026257412) (lf 1144037459110920227) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9445602264933595545776) (lf 8855401031261475225664) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927719) (lf 666607514191822856) (lf 7449927719) (lf 7449927719)) (node (lf 141304359002337) (lf 9076843009546522525732) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8707709976289488437388) (lf 12885590080) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 127556839325892) (lf 698140414741495816) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104127590605) (lf 1152999579327774732) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359031) (lf 8781695110963702595632) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 17181376592) (lf 1138821)) (node (lf 8781505959783715651726) (lf 138552156323916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 112713566560397) (lf 1130534357481406472) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734831) (lf 828759097855049740) (lf 17114734831) (lf 17114734831))) (node (node (lf 13758472331) (lf 3383707) (lf 13758472331) (lf 13758472331)) (node (lf 65424633258007) (lf 8855446048566051340318) (lf 65424633258007) (lf 65424633258007)) (node (lf 794709) (lf 1071946881670430756) (lf 794709) (lf 794709)) (node (lf 112434676557187076642734132) (lf 1153011674492731412) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 118208171532435) (lf 878301994572759086) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 9150593962542034059310) (lf 16980091053) (lf 16980091053)) (node (lf 843811) (lf 1130534361507938372) (lf 843811) (lf 843811)) (node (lf 9445854497302812360888) (lf 882795691481808932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3288637449) (lf 109962706092076) (lf 3288637449) (lf 3288637449)) (node (lf 1026932878649893058) (lf 9298239987019668127816) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136905372803301) (lf 792708304429432840) (lf 136905372803301) (lf 136905372803301)) (node (lf 9482770506746634698944) (lf 135252279214118) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 1062957271447371844) (lf 2483134469)) (node (lf 132503030849709) (lf 139653010145376) (lf 132503030849709) (lf 132503030849709)) (node (lf 122059348295822) (lf 1130512367516958732) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856913457) (lf 9076861010750892507148) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671480967) (lf 13422362691) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651925142) (lf 864785692092792876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 129752774836262) (lf 2056413) (lf 2056413)) (node (lf 69827109511255) (lf 140749837598740) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 253979) (lf 1116992774085738550) (lf 253979) (lf 253979)) (node (lf 17114341567) (lf 9371810780636921724982) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 138004682096720) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050138345532) (lf 9002803831672416895012) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8633859947400709554314) (lf 123156980039726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503909063) (lf 1008923970718318676) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 101164197216264) (lf 16040943787) (lf 16040943787)) (node (lf 3244301) (lf 1108015258624950310) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3309929) (lf 140753326932048) (lf 1105927)) (node (lf 12282388627) (lf 783713202218582046) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1130533258372415502) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 792711602964316174) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1450127) (lf 16912769148) (lf 1450127) (lf 1450127)) (node (lf 516147) (lf 9150593961442522431532) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 1044931880975925296) (lf 6241820749) (lf 6241820749)) (node (lf 136905775440055) (lf 828752501456273430) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15033958558) (lf 963880277192015907) (lf 15033958558) (lf 15033958558)) (node (lf 141300197744825) (lf 9150485886046581620800) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 1130538762775740532) (lf 15906676901) (lf 15906676901)) (node (lf 141304358953199) (lf 891802891542118436) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 130303739125901) (lf 105565330604086) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 9372062999808240975958) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091627) (lf 1044909887320621064) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309863) (lf 8560172052492199690288) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598025) (lf 3211639) (lf 598025) (lf 598025)) (node (lf 103916265447589) (lf 9371810767442782191646) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 140754333892628) (lf 135804116066455) (lf 135804116066455)) (node (lf 16309182643) (lf 1071934784022380558) (lf 16309182643) (lf 16309182643))) (node (node (lf 5704687637) (lf 783720904101576748) (lf 5704687637) (lf 5704687637)) (node (lf 1400987) (lf 9298023799943902789678) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 138004280049768) (lf 17114587351) (lf 17114587351)) (node (lf 66528440393833) (lf 1153018271696814102) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 810742502000967812) (lf 98966650126366) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 680003) (lf 9150593972437638709312) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 666607517010395144) (lf 16040927463) (lf 16040927463)) (node (lf 141304358969537) (lf 1153052357497307172) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 26941189316623) (lf 136352327729216) (lf 26941189316623) (lf 26941189316623)) (node (lf 127556839309448) (lf 137997836402696) (lf 127556839309448) (lf 127556839309448)) (node (lf 9298240007368016167116) (lf 6051207673089068548108) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359035) (lf 9076861030542101807152) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1071986466035187820) (lf 1138823)) (node (lf 3288719405) (lf 16107044948) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472097464516) (lf 140747891343368) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773485231) (lf 1153018271025725452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552835717) (lf 3506559) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578646) (lf 9298275992726942973982) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794697) (lf 140754334023716) (lf 794697) (lf 794697)) (node (lf 139104933028069) (lf 81369229475860) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 118209782210711) (lf 1116988376039227438) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592303) (lf 9372062977818008420398) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 138001997496390) (lf 1925349) (lf 1925349)) (node (lf 1153058410180968632) (lf 1062939679260983332) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1333122667527847972) (lf 123156845821996) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1026932878448541828) (lf 1080976068271833164) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9150666052579048063176) (lf 1044909887320277000) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3187075) (lf 1044942872669356070) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 1153051260133146692) (lf 4630814725)) (node (lf 12953460909) (lf 138555109113976) (lf 12953460909) (lf 12953460909)) (node (lf 1071978770662473870) (lf 1130531059214909452) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722499121) (lf 6051207674188580175886) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1302671) (lf 13691805772) (lf 1302671) (lf 1302671)) (node (lf 106115288719541) (lf 7527172396562072010796) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 134150821412902) (lf 2056415) (lf 2056415)) (node (lf 69826975162423) (lf 891794095449096212) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1302559) (lf 105564055699520) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 963870381587464246) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 17181925456) (lf 7047258181) (lf 7047258181)) (node (lf 141304224653533) (lf 891813892295540772) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 59926672416805) (lf 139649654702126) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 1080987063388209236) (lf 1646665) (lf 1646665)) (node (lf 62129722712141) (lf 1098979473275912200) (lf 62129722712141) (lf 62129722712141)) (node (lf 3244303) (lf 140753998102566) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 9076861061328427384936) (lf 2617368583)) (node (lf 1482805) (lf 9297942726354516951070) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 85222083575828) (lf 5704818709) (lf 5704818709)) (node (lf 1153054011731837160) (lf 792711605111881742) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1450121) (lf 17046683715) (lf 1450121) (lf 1450121)) (node (lf 1564861) (lf 9372080991117006307372) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 1071953478740197424) (lf 16980386013) (lf 16980386013)) (node (lf 135805995245751) (lf 9076536757075279380502) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 417827) (lf 112163272949836) (lf 417827) (lf 417827)) (node (lf 12953559225) (lf 8265060184905422045248) (lf 12953559225) (lf 12953559225)) (node (lf 9003074085041038983332) (lf 8559919828922833928200) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 140204310388927) (lf 1044925280483409956) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 130304812916909) (lf 117659958689846) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047094345) (lf 9372081019704308629600) (lf 7047094345) (lf 7047094345)) (node (lf 139104127639725) (lf 8781695088973470040072) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391789) (lf 8560181059691454447664) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006739467) (lf 3375481) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025317) (lf 9371846796239801221150) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108003719927611542) (lf 137999715450916) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329415253) (lf 9076861011850404134926) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 98966046916740) (lf 918828892922937388) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548349) (lf 7896107279136445759534) (lf 1548349) (lf 1548349)) (node (lf 17114587295) (lf 134152767889524) (lf 17114587295) (lf 17114587295)) (node (lf 1693419988264583272) (lf 1062950677196406806) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8412526040113556504708) (lf 112160789856286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 918844280784126024) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 828744803935240200) (lf 16040911047) (lf 16040911047)) (node (lf 141304224751857) (lf 882802288551657510) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 25841409253391) (lf 13422461000) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679563) (lf 138001058430984) (lf 1679563) (lf 1679563)) (node (lf 9298226494919463764140) (lf 738667307253137420) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3375425) (lf 1153056756349190192) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3178833) (lf 140753461772398) (lf 1204363)) (node (lf 7583703087) (lf 123159664394326) (lf 7583703087) (lf 7583703087)) (node (lf 8707854107422429315212) (lf 738675560435449868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 1062950676525318156) (lf 16040911023) (lf 16040911023))) (node (node (lf 25840603750407) (lf 13087522846) (lf 25840603750407) (lf 25840603750407)) (node (lf 135802102669491) (lf 8264925065921484406828) (lf 135802102669491) (lf 135802102669491)) (node (lf 778333) (lf 16845832230) (lf 778333) (lf 778333)) (node (lf 1135043461982863588) (lf 8560081965106489327636) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 963870386419851410) (lf 963869287243235380) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309023) (lf 1008905279020630068) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 1130534361642156102) (lf 1925351) (lf 1925351)) (node (lf 2072827) (lf 140748494520356) (lf 2072827) (lf 2072827))) (node (node (lf 3020251147) (lf 139649520484396) (lf 3020251147) (lf 3020251147)) (node (lf 12027736542807803314182) (lf 8265105227498765598796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117024664621465800) (lf 828759097586614280) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3293443) (lf 140750776483878) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 1107994367903793222) (lf 13221568645)) (node (lf 1080969475564880044) (lf 7084324430306089467934) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62128917192777) (lf 1130538755796418572) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488242360368) (lf 828752500919402510) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671480967) (lf 14362001475) (lf 10671480967) (lf 10671480967)) (node (lf 105565532897460) (lf 918828887621337132) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728667) (lf 101166882185264) (lf 1728667) (lf 1728667)) (node (lf 113038991888536552793096246) (lf 140747421122580) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10551960982613777399822) (lf 1008911880586788928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 9298122883533751631926) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1130537662458789992) (lf 7852564517) (lf 7852564517)) (node (lf 9445872513900345000124) (lf 1098979475154960420) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 90673421238059478307651620) (lf 112162266251316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 40136939708425) (lf 1135039055815114836) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 8560172030501967134728) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440927) (lf 1044936280431722544) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 1153055660864077932) (lf 9597689991)) (node (lf 11363464594523139899412) (lf 7379517371482252951582) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1761367) (lf 101165002088468) (lf 1761367) (lf 1761367)) (node (lf 1153054011731804336) (lf 101164599869454) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10134659219) (lf 878297595452440606) (lf 10134659219) (lf 10134659219)) (node (lf 2056381) (lf 8264961095818015064110) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 1107982275759226928) (lf 6510338079) (lf 6510338079)) (node (lf 135805189939383) (lf 882787994900414486) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 1135019267223158860) (lf 1351717) (lf 1351717)) (node (lf 12953526449) (lf 963875879145603136) (lf 12953526449) (lf 12953526449)) (node (lf 7047274567) (lf 6493893499862860808200) (lf 7047274567) (lf 7047274567)) (node (lf 9445881521099197104318) (lf 1107975676206120996) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8707709976289488486564) (lf 138550679928886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 1130480481410842632) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057823917) (lf 1153052355618258952) (lf 132507057823917) (lf 132507057823917)) (node (lf 3457327) (lf 1071953475720052784) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 9371864810638310735902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120885333) (lf 138001058660388) (lf 8120885333) (lf 8120885333)) (node (lf 66528305913909) (lf 828744804740546580) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2080563219) (lf 1008900885470511148) (lf 2080563219) (lf 2080563219)) (node (lf 4094074925) (lf 8265060175009817395246) (lf 4094074925) (lf 4094074925)) (node (lf 17248821471) (lf 1130512371275055172) (lf 17248821471) (lf 17248821471)) (node (lf 141303956300009) (lf 1153029266813255702) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6912663591) (lf 131951999451166) (lf 6912663591) (lf 6912663591)) (node (lf 97926090784102505085681668) (lf 1117002666804412488) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584161893) (lf 6493992579054663139336) (lf 7584161893) (lf 7584161893)) (node (lf 141304224686273) (lf 1098975073886666790) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 91277957880799342247591950) (lf 136352864600136) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1679437) (lf 1130512367248523272) (lf 1679437) (lf 1679437)) (node (lf 69826572574823) (lf 7305649320498383061004) (lf 69826572574823) (lf 69826572574823)) (node (lf 3506497) (lf 1062957276547874884) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 129754720993360) (lf 90117)) (node (lf 855780697969082510) (lf 123158993305676) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 59928551661581) (lf 1062934733338279944) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 101164465307660) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797121270128132100) (lf 3473789) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424645268) (lf 9150548917749667250206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 991319) (lf 1130531060825522212) (lf 991319) (lf 991319)) (node (lf 112434676557187077582389300) (lf 828752501322055700) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5838921751) (lf 1144008874291871788) (lf 5838921751) (lf 5838921751)) (node (lf 16980123837) (lf 8265105211006091182126) (lf 16980123837) (lf 16980123837)) (node (lf 827427) (lf 1062957274601717828) (lf 827427) (lf 827427)) (node (lf 136905641238713) (lf 1153051257046138902) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3288653833) (lf 98967589650476) (lf 3288653833) (lf 3288653833)) (node (lf 112713432342661) (lf 9298122893429356281928) (lf 112713432342661) (lf 112713432342661)) (node (lf 136905372803303) (lf 8707601867903835865096) (lf 136905372803303) (lf 136905372803303)) (node (lf 9482770506747171700960) (lf 127555697704998) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 872488965) (lf 3277145) (lf 8781541999571487998020) (lf 872488965)) (node (lf 7583834161) (lf 131956428636256) (lf 7583834161) (lf 7583834161)) (node (lf 14966907023) (lf 1130500272888872972) (lf 14966907023) (lf 14966907023)) (node (lf 62129856946257) (lf 1062926485121794060) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671480971) (lf 12215148598) (lf 10671480971) (lf 10671480971)) (node (lf 135802505322647) (lf 7084369473998944649260) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827037) (lf 16844980262) (lf 1827037) (lf 1827037)) (node (lf 1135043461982748852) (lf 1062950677062189076) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 188437) (lf 864791194952532022) (lf 188437) (lf 188437)) (node (lf 12953575607) (lf 9150593965840568942644) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 138004279394384) (lf 1925315) (lf 1925315)) (node (lf 14020088513050675347548) (lf 8560081973902582349860) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11611234443) (lf 112161863598126) (lf 11611234443) (lf 11611234443)) (node (lf 13490512007) (lf 9150666036628746534988) (lf 13490512007) (lf 13490512007)) (node (lf 16040960235) (lf 1153018270757289992) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 17180524582) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 140753058463824) (lf 13221666949)) (node (lf 12282405043) (lf 7084333437505344225310) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 137998239399950) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 8707601871202370748430) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11879440525) (lf 16107462768) (lf 11879440525) (lf 11879440525)) (node (lf 516157) (lf 1080958476085788716) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 1130512369932877872) (lf 6510321749) (lf 6510321749)) (node (lf 140204444672215) (lf 1153055654958497812) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1581215) (lf 1144019866924638272) (lf 1581215) (lf 1581215)) (node (lf 175926223028272) (lf 900825484228100160) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 1130537662727225452) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902398014) (lf 8560172045895129923620) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 130304007577771) (lf 136351522422836) (lf 130304007577771) (lf 130304007577771)) (node (lf 4899528713) (lf 9150593984532266614870) (lf 4899528713) (lf 4899528713)) (node (lf 110016824881924623630630956) (lf 8560181037701221892104) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260709) (lf 140749837828144) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740181) (lf 7896071241543333707806) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 1130531059751780372) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 1153029266276384782) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 1116982328389730334) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466539) (lf 864786791604420654) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 138001998348358) (lf 1843423) (lf 1843423)) (node (lf 9372063017957162926262) (lf 792716003158392854) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99517413499013) (lf 1135039058432458864) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 9150548936441364922432) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 6493920521460625080328) (lf 7986798663) (lf 7986798663)) (node (lf 141304359002305) (lf 1153049058962374692) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (node (lf 110514207752328) (lf 738675560167014408) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127590573) (lf 666609713215078412) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408183) (lf 9003056039848619868208) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1062977067757174888) (lf 1204357)) (node (lf 1071961176731410574) (lf 139651667968076) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 130306960629957) (lf 1098963530357309448) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735727) (lf 792710505600253964) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11610988677) (lf 3408255) (lf 11610988677) (lf 11610988677)) (node (lf 65424633159703) (lf 9150593953745941037086) (lf 65424633159703) (lf 65424633159703)) (node (lf 696393) (lf 1130534359360454692) (lf 696393) (lf 696393)) (node (lf 139104933028083) (lf 792714901499199508) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782145171) (lf 864786796906020910) (lf 118209782145171) (lf 118209782145171)) (node (lf 1135012671898681516) (lf 9298167915131978907694) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 942187) (lf 1130537660042870852) (lf 942187) (lf 942187)) (node (lf 1153058410315284664) (lf 891802890870767652) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7046832165) (lf 112161729380396) (lf 7046832165) (lf 7046832165)) (node (lf 918844288368394372) (lf 9298276015816687157320) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789388489) (lf 101164196872200) (lf 132506789388489) (lf 132506789388489)) (node (lf 9482770504547611443392) (lf 17181376550) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 140750642348100) (lf 4630618117)) (node (lf 12953460911) (lf 136355548954736) (lf 12953460911) (lf 12953460911)) (node (lf 130855441318030) (lf 85221547048972) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856716849) (lf 1153051256375050252) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11745222791) (lf 13423370312) (lf 11745222791) (lf 11745222791)) (node (lf 1107986675685277846) (lf 8265006130714777223212) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810587) (lf 138004547862566) (lf 1810587) (lf 1810587)) (node (lf 69827109511223) (lf 882786896194338836) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1302683) (lf 1144014371850010678) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 7896107283534492270646) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 138005084799056) (lf 1876069) (lf 1876069)) (node (lf 114852565098911132447113276) (lf 9076590807967389319204) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1417261) (lf 131953073193006) (lf 1417261) (lf 1417261)) (node (lf 14430036103) (lf 1117010363385823316) (lf 14430036103) (lf 14430036103)) (node (lf 9224444023324234301610) (lf 1044936277747367944) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326221) (lf 140753326932006) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3359083) (lf 140753461166160) (lf 2617319431)) (node (lf 16308953267) (lf 7895990176750040891422) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 1071941932995690510) (lf 16309182611) (lf 16309182611)) (node (lf 132507057856689) (lf 78070694592526) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1155209) (lf 16912449603) (lf 1155209) (lf 1155209)) (node (lf 516139) (lf 9298167914032467279916) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 1130531061630828592) (lf 8389369941) (lf 8389369941)) (node (lf 136905775308983) (lf 7305649325995941199894) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 303139) (lf 963880284506996808) (lf 303139) (lf 303139)) (node (lf 12953575601) (lf 9298059838636526469184) (lf 12953575601) (lf 12953575601)) (node (lf 16443547845) (lf 140754334679156) (lf 16443547845) (lf 16443547845)) (node (lf 141304358953151) (lf 8560181053094384680996) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 103915728511141) (lf 109963377180726) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028805) (lf 9372081014206750490710) (lf 7047028805) (lf 7047028805)) (node (lf 132507057873101) (lf 1062924286098538504) (lf 132507057873101) (lf 132507057873101)) (node (lf 3326247) (lf 8707746005082144538672) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13490004103) (lf 3252619) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447573) (lf 900806792530427934) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951430) (lf 792718756635082774) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9224480056519836713138) (lf 1098956382189256718) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 98966046916740) (lf 810742501865848876) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056363) (lf 9371810776238875213870) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 129754721378412) (lf 14967038111) (lf 14967038111)) (node (lf 8121147509) (lf 882806692101259286) (lf 8121147509) (lf 8121147509))) (node (node (lf 1026919682631049378) (lf 100066161770526) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 9371954901322555981888) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1153002877594271752) (lf 16577798375) (lf 16577798375)) (node (lf 141304358904033) (lf 1153055656032239652) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 61026184060967) (lf 138551351017536) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663051) (lf 792718755695558664) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167084) (lf 675616912469835788) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391803) (lf 1153051258790969392) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1099008063799459948) (lf 1204359)) (node (lf 35737416622125) (lf 16643981396) (lf 35737416622125) (lf 35737416622125)) (node (lf 990904631520952460) (lf 140754333794312) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943791) (lf 882806691430170636) (lf 16040943791) (lf 16040943791))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437512780695877238806) (lf 9372062969021915398174) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 991329) (lf 96767425511462) (lf 991329) (lf 991329)) (node (lf 139104933028021) (lf 140747420778516) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782145159) (lf 1144009973803499566) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592287) (lf 9372080992216517935150) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1044943975603830854) (lf 1990885) (lf 1990885)) (node (lf 1024123) (lf 1071946878649942052) (lf 1024123) (lf 1024123))) (node (node (lf 1333122667527831560) (lf 131952938975276) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1630279) (lf 1117004865827668044) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 1062924286098194440) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195139) (lf 1062957271447273510) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 1044943972181082182) (lf 9463472261)) (node (lf 132504104607917) (lf 139654620758136) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395977) (lf 1062934733606715404) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 1153003977508569102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433743) (lf 1335380) (lf 1433743) (lf 1433743)) (node (lf 136901614297269) (lf 900814489111822380) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826971) (lf 138005084799014) (lf 1826971) (lf 1826971)) (node (lf 69826975031351) (lf 1153030366190682132) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551816850382935736334) (lf 105558753960000) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325167) (lf 8265105215404137693238) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 1062977065811017832) (lf 7852630117) (lf 7852630117)) (node (lf 139104664527069) (lf 101166076264484) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 59926672416781) (lf 100067638165556) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453701) (lf 1135030259721961556) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722712109) (lf 140749837500424) (lf 62129722712109) (lf 62129722712109)) (node (lf 3326223) (lf 882806693846089776) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764852231) (lf 3244399) (lf 1153051262549065832) (lf 4764852231)) (node (lf 64324987412517) (lf 9371729702649489375262) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433429) (lf 137998641709076) (lf 7852433429) (lf 7852433429)) (node (lf 9445818464107210014896) (lf 8560081961807954444302) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 96766553849992) (lf 17047249022) (lf 96766553849992) (lf 96766553849992)) (node (lf 1548467) (lf 8264952088618760306734) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 1130534360165761072) (lf 16980353229) (lf 16980353229)) (node (lf 140204310323415) (lf 1153011674626949142) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351843) (lf 1008918473160097827) (lf 1351843) (lf 1351843)) (node (lf 141300197728441) (lf 9150503900445091135552) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 1152998479547695112) (lf 1892455) (lf 1892455)) (node (lf 9445881521099734106334) (lf 1062939679261327396) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 130304007577741) (lf 123157516910646) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416009) (lf 9372081028500401651824) (lf 5436416009) (lf 5436416009)) (node (lf 130307900154029) (lf 1153049057083326472) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457325) (lf 1153030368069730352) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5033287691) (lf 3424633) (lf 5033287691) (lf 5033287691)) (node (lf 134702591025301) (lf 8265060166213724373022) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553853078) (lf 792723704772952100) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329415221) (lf 1153052356020912142) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 98966046916740) (lf 918841537910636588) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362575925) (lf 9298059828740921819182) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 135252279517302) (lf 1843297) (lf 1843297)) (node (lf 141303956300021) (lf 1107986673470193686) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 3691372583) (lf 10603888670) (lf 3691372583) (lf 3691372583)) (node (lf 1613893) (lf 8855355999663247949896) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 7231799291609604079624) (lf 16577781959) (lf 16577781959)) (node (lf 141304224751841) (lf 96762392346662) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 61026049777679) (lf 117661166649416) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 882790748243132424) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007367613317292) (lf 6493992581253686394892) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3408193) (lf 891820490707484740) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335435) (lf 3211601) (lf 140753864425588) (lf 1335435)) (node (lf 62126769446959) (lf 131955757547606) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062970472097415308) (lf 1130493675819008012) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718383) (lf 140749837533196) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961448981879698046982) (lf 11544059948) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015777091735) (lf 9150368781461153497132) (lf 105015777091735) (lf 105015777091735)) (node (lf 761883) (lf 107762541953062) (lf 761883) (lf 761883)) (node (lf 9298276040563618513076) (lf 1153018271562596372) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 963870385950048390) (lf 963877534721294388) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341879) (lf 1080962874132299828) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 1130537660177088582) (lf 1990887) (lf 1990887)) (node (lf 2089211) (lf 828759099465662500) (lf 2089211) (lf 2089211))) (node (node (lf 7181017131) (lf 98967723868206) (lf 7181017131) (lf 7181017131)) (node (lf 98531217821732469624815622) (lf 8855446073854818779212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621449416) (lf 7231916385199915925512) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3318163) (lf 127550328799270) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 140750776565830) (lf 10000375941)) (node (lf 1466419) (lf 7527046288075924013086) (lf 1466419) (lf 1466419)) (node (lf 1513262256791060552) (lf 85221680922638) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13577312604388730732592) (lf 7231862345302922264590) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11745222791) (lf 15033172003) (lf 11745222791) (lf 11745222791)) (node (lf 1116998273120780468) (lf 8265060173910305767468) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056395) (lf 138001058758704) (lf 2056395) (lf 2056395)) (node (lf 140204444672243) (lf 1153049057888632852) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 86441664369572064459407374) (lf 1080969474624847936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702576) (lf 9371909859828724056118) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 1130538761970434152) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513899808129212) (lf 1107986674409717796) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 90673421184014633310388236) (lf 12080283700) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436416071) (lf 1144046255204073556) (lf 5436416071) (lf 5436416071)) (node (lf 68727060930605) (lf 8707745983091911983112) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473695) (lf 1062950678941237296) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3408241) (lf 10134560903) (lf 10134560903)) (node (lf 11363716799950764785700) (lf 7896026205547059920926) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 7986667591) (lf 101165472841748) (lf 7986667591) (lf 7986667591)) (node (lf 1153054011597586608) (lf 140749837549582) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12013707411) (lf 810737553727979550) (lf 12013707411) (lf 12013707411)) (node (lf 1564851) (lf 9150404811357684154414) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 1130538758212337712) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363734) (lf 82468741103638) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 3557138469) (lf 117660831105108) (lf 3557138469) (lf 3557138469)) (node (lf 141300197695665) (lf 1008911876090396736) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274535) (lf 7231763262812585050120) (lf 7047274535) (lf 7047274535)) (node (lf 9408965512754617893054) (lf 140748494864420) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8707655931444491223180) (lf 139650191573046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 698136016694919176) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091597) (lf 1153056753664835592) (lf 139104396091597) (lf 139104396091597)) (node (lf 3375413) (lf 1098975073886928944) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 963857187447930910) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 712789) (lf 882795697320525860) (lf 712789) (lf 712789)) (node (lf 68727329300565) (lf 675621313334919188) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3691175955) (lf 1008913530458210348) (lf 3691175955) (lf 3691175955)) (node (lf 8389107765) (lf 8855355985369596788782) (lf 8389107765) (lf 8389107765)) (node (lf 17248821469) (lf 107762542051396) (lf 17248821469) (lf 17248821469)) (node (lf 141303956299961) (lf 891795194960723990) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88859811120685952352403462) (lf 136350046027806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 1135017065582329928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 828752500516749320) (lf 66528037642313) (lf 66528037642313)) (node (lf 141303956250849) (lf 1107982273275625510) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 91277957943850287122137102) (lf 138551887888456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388921869) (lf 85221278613512) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897071) (lf 738667310071709708) (lf 62129856897071) (lf 62129856897071)) (node (lf 3522881) (lf 140750643200068) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 130854232637520) (lf 77978150488493595035746308)) (node (lf 1071961176731410602) (lf 131955086458956) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 100344827939109294114947140) (lf 1130533257969762312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735783) (lf 76971182964748) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1207006484530044938) (lf 3539325) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1499191) (lf 9298122870339612098590) (lf 1499191) (lf 1499191)) (node (lf 6510256201) (lf 1062939682415673380) (lf 6510256201) (lf 6510256201)) (node (lf 112434676557187077582258228) (lf 738671708118220820) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 47832447049751) (lf 810743601377476654) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 8855401021365870575662) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 1130533261996294212) (lf 876647) (lf 876647)) (node (lf 141303956185273) (lf 792723697592221732) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7046832167) (lf 100067101294636) (lf 7046832167) (lf 7046832167)) (node (lf 125907571875973) (lf 9371909869724328706120) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789404873) (lf 9002749773083725561864) (lf 132506789404873) (lf 132506789404873)) (node (lf 9482770506747171700928) (lf 129754720993318) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 1153030369411907652) (lf 4630585349)) (node (lf 106114751783085) (lf 136354475212896) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040648847) (lf 882790748511567884) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946225) (lf 1098955282677628940) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222795) (lf 12886237248) (lf 11745222795) (lf 11745222795)) (node (lf 855785096552530070) (lf 8264961094718503436332) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1810643) (lf 127553751547942) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 1071957876316946452) (lf 2023543) (lf 2023543))) (node (node (lf 188425) (lf 963870386754863158) (lf 188425) (lf 188425)) (node (lf 12953575599) (lf 9371954894725486215220) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 129752774836304) (lf 1925283) (lf 1925283)) (node (lf 14020088513050675347516) (lf 8707655926492527198244) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15772000427) (lf 11677630510) (lf 15772000427) (lf 15772000427)) (node (lf 127008023060679) (lf 9372026965513663807564) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 882806691161735176) (lf 15906726059) (lf 15906726059)) (node (lf 3383707) (lf 1062977062656868390) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 1071986461069115472) (lf 13221798021)) (node (lf 12148170899) (lf 7379481342685233922078) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1130531059349127182) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 8781388847497343172622) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1171593) (lf 16644333688) (lf 1171593) (lf 1171593)) (node (lf 499763) (lf 8265105209906579554348) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 96767425773616) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672183) (lf 738672804811276310) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1843359) (lf 918844288233209928) (lf 1843359) (lf 1843359)) (node (lf 175926223011888) (lf 7896107289032050409536) (lf 175926223011888) (lf 175926223011888)) (node (lf 16443613413) (lf 1099009161364930670) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544365527102) (lf 8707745998485074772004) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 95119232770189) (lf 138550545711156) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416069) (lf 9150666042126304673878) (lf 5436416069) (lf 5436416069)) (node (lf 110016382146554406048989228) (lf 8707754990291166740488) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3309861) (lf 7305793455477668479024) (lf 3309861) (lf 3309861)))) (node (node (node (lf 891795199122014343) (lf 3309941) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 99517816152213) (lf 8265006123018195828766) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164759) (lf 1062934734143586324) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880275) (lf 891790796914212878) (lf 16577880275) (lf 16577880275))) (node (node (lf 3556941843) (lf 1116999920575774750) (lf 3556941843) (lf 3556941843)) (node (lf 1466523) (lf 7896071250339426730030) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 16845832272) (lf 17114603743) (lf 17114603743)) (node (lf 9372058511608756486326) (lf 8560081966206000955414) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229502117) (lf 94568603549726) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 9371909865326282195008) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 828743704423596040) (lf 7986798631) (lf 7986798631)) (node (lf 141304358969585) (lf 9076861023945032040484) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 26941189349415) (lf 123158187999296) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044945627757707400) (lf 1130493675550572552) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307497500845) (lf 666609716033650700) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424567) (lf 1153049059767681072) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1071984267011932264) (lf 1335429)) (node (lf 1071961176664260750) (lf 14362001492) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121509793800333) (lf 1130537656016338952) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 8560081960708442816524) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758472325) (lf 3441023) (lf 13758472325) (lf 13758472325)) (node (lf 11437260579116744491030) (lf 9371954882630858309662) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 991317) (lf 1130537657895387172) (lf 991317) (lf 991317)) (node (lf 136905641320629) (lf 101165002178580) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 100615985488007) (lf 878307492130979886) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564735) (lf 9371954891426951331886) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1130538759554515012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933496) (lf 90165322498084) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7046733833) (lf 11543412780) (lf 7046733833) (lf 7046733833)) (node (lf 8412634141899923931268) (lf 9372062992111659581512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 882780298319020040) (lf 136904835899593) (lf 136904835899593)) (node (lf 9482761497348356702400) (lf 891820483057057830) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 1153049061109858372) (lf 2483200005)) (node (lf 132504104607919) (lf 138554572243056) (lf 132504104607919) (lf 132504104607919)) (node (lf 130856783528078) (lf 137998105182220) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722695761) (lf 828743704826249230) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171591) (lf 13691543628) (lf 1171591) (lf 1171591)) (node (lf 1107989974287310998) (lf 8855301941074556616748) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1827027) (lf 130852286480422) (lf 1827027) (lf 1827027)) (node (lf 66528440148023) (lf 8707745989688981749780) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269907) (lf 900825489529700416) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 9371846809433940754486) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 138005219033168) (lf 7315726437) (lf 7315726437)) (node (lf 141304224719085) (lf 1153018272636338212) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 26941055131685) (lf 136351119769646) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503777927) (lf 1135024762163740756) (lf 15503777927) (lf 15503777927)) (node (lf 1941613) (lf 1062950676256882696) (lf 1941613) (lf 1941613)) (node (lf 3162383) (lf 140753461166118) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 140753863868496) (lf 4764803079)) (node (lf 16308920467) (lf 8264925058224903012382) (lf 16308920467) (lf 16308920467)) (node (lf 1089988771729391762) (lf 1130534357884059662) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303419347121) (lf 1044913185855160334) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11879424137) (lf 16913031292) (lf 11879424137) (lf 11879424137)) (node (lf 417835) (lf 9371954890327439704108) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 1062946279485440048) (lf 8389369933) (lf 8389369933)) (node (lf 140204310421719) (lf 738672807629848598) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 319523) (lf 1117002671837872200) (lf 319523) (lf 319523)) (node (lf 141300197744817) (lf 9371846814931498893376) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547813) (lf 630578717172793352) (lf 16443547813) (lf 16443547813)) (node (lf 141304358887615) (lf 9076689887159191650340) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 97318390243469) (lf 112162400469046) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899512329) (lf 9298240000213807661152) (lf 4899512329) (lf 4899512329)) (node (lf 132507057873069) (lf 140746615816200) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457321) (lf 1153029268558086192) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13490004101) (lf 3277175) (lf 13490004101) (lf 13490004101)) (node (lf 134702859493557) (lf 7896107270340352737310) (lf 134702859493557) (lf 134702859493557)) (node (lf 999917328870719638) (lf 101165472858134) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007157) (lf 140747018469390) (lf 2007157) (lf 2007157))) (node (node (lf 10000416900) (lf 819749701120606252) (lf 10000416900) (lf 10000416900)) (node (lf 2056347) (lf 7527172397661583638574) (lf 2056347) (lf 2056347)) (node (lf 2089183) (lf 138004548485228) (lf 2089183) (lf 2089183)) (node (lf 8121147497) (lf 891813891356016662) (lf 8121147497) (lf 8121147497))) (node (node (lf 1026915284114751620) (lf 105563719991326) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 9298239982621621616704) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 675614713446580232) (lf 15638257863) (lf 15638257863)) (node (lf 141304358904001) (lf 1153056755543883812) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 34637904994319) (lf 139650862661696) (lf 34637904994319) (lf 34637904994319)) (node (lf 7181279307) (lf 1130500272620437512) (lf 7181279307) (lf 7181279307)) (node (lf 8855504637150434525356) (lf 828744804203675660) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3522875) (lf 1153052358302613552) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 1108015263054217324) (lf 1335431)) (node (lf 62125695688749) (lf 16912449620) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062962225558880396) (lf 1130481581190922252) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718439) (lf 101164465651724) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 10940039198) (lf 1171471) (lf 1171471)) (node (lf 11437512784544503480342) (lf 7379481350381815316524) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 991305) (lf 138000520839206) (lf 991305) (lf 991305)) (node (lf 136905641205941) (lf 828759098391920660) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 819742003734659206) (lf 819754099167117364) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523358271) (lf 8264961099116549947444) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 1130531063107223622) (lf 1876163) (lf 1876163)) (node (lf 1040507) (lf 1098968476816818212) (lf 1040507) (lf 1040507))) (node (node (lf 1400875) (lf 136350985551916) (lf 1400875) (lf 1400875)) (node (lf 12027736550504451858498) (lf 1135019264605585484) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1080992019110461640) (lf 1098953083654029320) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3219847) (lf 140750642249766) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 1062958370958999622) (lf 10000343173)) (node (lf 16174686381) (lf 139654889193596) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418185) (lf 1130533258238197772) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992432) (lf 738668406764765198) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671480971) (lf 688195) (lf 10671480971) (lf 10671480971)) (node (lf 136902151184567) (lf 7896107278036934131756) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728715) (lf 17181138982) (lf 1728715) (lf 1728715)) (node (lf 113039213253971786519593046) (lf 1044916484390387732) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 10551960965571011592206) (lf 963875884313002048) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 8855401025763917086774) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 1130533264412213352) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513900345131228) (lf 1044936279626416164) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 59926403915789) (lf 105565196386356) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899528773) (lf 1144037459110920276) (lf 4899528773) (lf 4899528773)) (node (lf 68726792478765) (lf 7305793433487435923464) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359007) (lf 891813893100847152) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 9076870070726705397868) (lf 4764917767)) (node (lf 33538661720085) (lf 8264952079822667284510) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 792718756500865044) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 1153018271159943182) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1204243) (lf 774708756708950046) (lf 1204243) (lf 1204243)) (node (lf 1548459) (lf 819750795330633774) (lf 1548459) (lf 1548459)) (node (lf 138553499295948) (lf 1098975076504469552) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204310323383) (lf 792716001010827286) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1400995) (lf 1080976071694614604) (lf 1400995) (lf 1400995)) (node (lf 12953559217) (lf 9298077853035035983936) (lf 12953559217) (lf 12953559217)) (node (lf 7449944167) (lf 6051171642093026263048) (lf 7449944167) (lf 7449944167)) (node (lf 9445881521099734106302) (lf 1071946878650286116) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 130303739076749) (lf 131953610063926) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 9372081032898448162936) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091621) (lf 9076861008551869251592) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359023) (lf 1044931877553176624) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 103915996881045) (lf 8855355976573503766558) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 1130500274499485732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867093) (lf 675621310516346900) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12080816260) (lf 94568939421740) (lf 12080816260) (lf 12080816260)) (node (lf 4362575917) (lf 918829987132964910) (lf 4362575917) (lf 4362575917)) (node (lf 6510338129) (lf 17181376667) (lf 6510338129) (lf 6510338129)) (node (lf 136905775554793) (lf 140749837615126) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6912598055) (lf 117658348077086) (lf 6912598055) (lf 6912598055)) (node (lf 46734412161093) (lf 1008916274136907848) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365787996358) (lf 675614716265152520) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 141304224751809) (lf 1044931877552914470) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 91276186993368266130636814) (lf 123158724870216) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1925323) (lf 1130511267736879112) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 828752500785184780) (lf 1957999) (lf 1957999)) (node (lf 3440961) (lf 107764488208452) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335443) (lf 3244369) (lf 891820483728162884) (lf 1335443)) (node (lf 4362477613) (lf 136353804124246) (lf 4362477613) (lf 4362477613)) (node (lf 16040681671) (lf 85221546704908) (lf 16040681671) (lf 16040681671)) (node (lf 9372026984762366017710) (lf 882782498147827724) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1215988393071165446) (lf 13087637548) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 135802505339063) (lf 9371729710346070769708) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007711) (lf 138001863180326) (lf 1007711) (lf 1007711)) (node (lf 1135043461982863540) (lf 891813891221798932) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 963870386419851398) (lf 1008905283517022260) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228243487) (lf 1116991671688134708) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 1130538759688732742) (lf 1892547) (lf 1892547)) (node (lf 2056435) (lf 7231916400593078714404) (lf 2056435) (lf 2056435))) (node (node (lf 3154468875) (lf 100067235512366) (lf 3154468875) (lf 3154468875)) (node (lf 12027736550504384708614) (lf 9150593979034708475980) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 792708306576998408) (lf 1925227) (lf 1925227)) (node (lf 3326211) (lf 130849266335782) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3260771) (lf 9076861042636729712710) (lf 11074117765)) (node (lf 3691421747) (lf 8264916051025648255006) (lf 3691421747) (lf 3691421747)) (node (lf 1513271052884082760) (lf 137998239055886) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507192107241) (lf 7305649321597894688782) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745353871) (lf 15033720928) (lf 11745353871) (lf 11745353871)) (node (lf 136351858475188) (lf 9150503889449974857772) (lf 136351858475188) (lf 136351858475188)) (node (lf 1663131) (lf 882802294390292528) (lf 1663131) (lf 1663131)) (node (lf 136905775538391) (lf 9076861015148939018260) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12819095703) (lf 1116998271643877440) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047702576) (lf 9298167919530025418806) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 140753058881640) (lf 15906709733) (lf 15906709733)) (node (lf 9335178535360133824700) (lf 140749837729828) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 90673421238059478307651596) (lf 117659824472116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874311) (lf 1135043453861691476) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129722466349) (lf 8781532959386884407304) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490079) (lf 1071957878195994672) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 11363716799950764785684) (lf 8264961087021922041886) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 5839052823) (lf 101165002874900) (lf 5839052823) (lf 5839052823)) (node (lf 1990771) (lf 7305793436785970806798) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 864780749256523806) (lf 14161191059) (lf 14161191059)) (node (lf 1564843) (lf 9371765740242601426990) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 140749300785200) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957968363702) (lf 1107967979624382486) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 6778363941) (lf 1080981569252753494) (lf 6778363941) (lf 6778363941)) (node (lf 17248559289) (lf 1116998268757901376) (lf 17248559289) (lf 17248559289)) (node (lf 7986864231) (lf 8559928836122088685576) (lf 7986864231) (lf 7986864231)) (node (lf 141304359002361) (lf 8707908128071660404772) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8707709976289488486540) (lf 109964048269376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 1130481580922486792) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091565) (lf 6051171644292049518604) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391797) (lf 140749300170800) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1116979577060229150) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510272585) (lf 1130511269615927332) (lf 6510272585) (lf 6510272585)) (node (lf 68727329300533) (lf 1153003977911222292) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3691241495) (lf 1080958479508570156) (lf 3691241495) (lf 3691241495)) (node (lf 8389107757) (lf 9150503890549486485550) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668572) (lf 138001863278660) (lf 140752589668572) (lf 140752589668572)) (node (lf 136905775456441) (lf 1153030366324899862) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288653861) (lf 138549069316126) (lf 3288653861) (lf 3288653861)) (node (lf 97926681115941660810297348) (lf 1144024264971288648) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121098345) (lf 7231862342004387381256) (lf 8121098345) (lf 8121098345)) (node (lf 141303956250817) (lf 140749299908646) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 131404458762415) (lf 139651399532616) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162629) (lf 137997836746760) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574767) (lf 8560027917512914272268) (lf 69826572574767) (lf 69826572574767)) (node (lf 3547567) (lf 108863999836230) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1106053) (lf 3293509) (lf 134152767570000) (lf 1106053)) (node (lf 1071953480082866318) (lf 136353133035596) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 130305886871749) (lf 1071941932593037320) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194343) (lf 140746883907596) (lf 16175194343) (lf 16175194343))) (node (node (lf 11610988683) (lf 3359103) (lf 11610988683) (lf 11610988683)) (node (lf 65424633258023) (lf 9371909846634584522782) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120967253) (lf 1130533259848810532) (lf 8120967253) (lf 8120967253)) (node (lf 112434528969722038816768052) (lf 8560027921910960783380) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 100615985488019) (lf 819750800632234030) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 8855446057362144362542) (lf 16980091061) (lf 16980091061)) (node (lf 942183) (lf 1071964473856475204) (lf 942183) (lf 942183)) (node (lf 1153058410315284712) (lf 101166075920420) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7046750217) (lf 105564659515436) (lf 7046750217) (lf 7046750217)) (node (lf 125907840311429) (lf 9150666034429723279432) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835915977) (lf 1153011673687425032) (lf 136904835915977) (lf 136904835915977)) (node (lf 9482770506747171569856) (lf 134152767569958) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1044942872669454404) (lf 1409392645)) (node (lf 11879702701) (lf 138553498501216) (lf 11879702701) (lf 11879702701)) (node (lf 130856783528134) (lf 1130511268005314572) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856913489) (lf 1153049057351761932) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171595) (lf 12885450816) (lf 1171595) (lf 1171595)) (node (lf 1107989974287311026) (lf 7527136367765052981292) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1810635) (lf 138004279394342) (lf 1810635) (lf 1810635)) (node (lf 69827109511283) (lf 1107986673335975956) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 172041) (lf 963877534855512118) (lf 172041) (lf 172041)) (node (lf 12953575583) (lf 7896071254737473241142) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 138004547862608) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675216444) (lf 8781442902787499622436) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11745452171) (lf 117659421818926) (lf 11745452171) (lf 11745452171)) (node (lf 118210990497927) (lf 9372081008709192351820) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 891813890416492552) (lf 16040943819) (lf 16040943819)) (node (lf 3195149) (lf 140753058463782) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3228009) (lf 1108015258624950352) (lf 7231862348606289805445)) (node (lf 16308936883) (lf 7527055295275178770462) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 1062934733740933134) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363505) (lf 1153011674090078222) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879440521) (lf 16643981379) (lf 11879440521) (lf 11879440521)) (node (lf 499755) (lf 8855446056262632734764) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 138000521101360) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440087) (lf 6493992586751244533782) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1843393) (lf 109964249694280) (lf 1843393) (lf 1843393)) (node (lf 12953575609) (lf 8855337980866691924032) (lf 12953575609) (lf 12953575609)) (node (lf 15906676933) (lf 1108016360619688046) (lf 15906676933) (lf 15906676933)) (node (lf 115457101795695841518534718) (lf 1153029267752779812) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 130303739125925) (lf 139650057355316) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 9372026971011221946454) (lf 57729796874309) (lf 57729796874309)) (node (lf 110016824868412175078228012) (lf 1153030365385375752) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3227943) (lf 882802289357127728) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3162487) (lf 1122313) (lf 1122313)) (node (lf 134702322573477) (lf 9150449838557864919070) (lf 134702322573477) (lf 134702322573477)) (node (lf 122609976533143) (lf 1071941933398343700) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880243) (lf 1044913185855504398) (lf 16577880243) (lf 16577880243))) (node (node (lf 3556941829) (lf 1144003926154002462) (lf 3556941829) (lf 3556941829)) (node (lf 2056371) (lf 8265006131814288850990) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 127555698122856) (lf 1827031) (lf 1827031)) (node (lf 2039929) (lf 9076590800270807924758) (lf 2039929) (lf 2039929))) (node (node (lf 125905692565637) (lf 95668115193886) (lf 125905692565637) (lf 125905692565637)) (node (lf 614467) (lf 8855446067257749012544) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 7231790284410349322248) (lf 6912794663) (lf 6912794663)) (node (lf 141304358969569) (lf 1153051257985663012) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 26941189349391) (lf 131954281152576) (lf 26941189349391) (lf 26941189349391)) (node (lf 127556839325832) (lf 85221278269448) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127393965) (lf 1153002877862707212) (lf 139104127393965) (lf 139104127393965)) (node (lf 3473719) (lf 8781713125362212110384) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 140753059119208) (lf 1597573)) (node (lf 1450033) (lf 15033172052) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 1107970729612066824) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 9076590794773249785868) (lf 17114718443) (lf 17114718443))) (node (node (lf 13758734477) (lf 3473791) (lf 13758734477) (lf 13758734477)) (node (lf 11437512784544503578662) (lf 9298239963929923944478) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120967241) (lf 140748495478820) (lf 8120967241) (lf 8120967241)) (node (lf 139104664576181) (lf 882786895388786708) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532423) (lf 918829992434565166) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592311) (lf 9298276001523035996206) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 140754334285892) (lf 1892581) (lf 1892581)) (node (lf 1153058410315186360) (lf 1044925280483065892) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7046832137) (lf 117659287601196) (lf 7046832137) (lf 7046832137)) (node (lf 1026930679425286276) (lf 1008918473160163404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803273) (lf 74772159709192) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162371) (lf 107757508788262) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 9076861041537218084932) (lf 4630683653)) (node (lf 16174686383) (lf 139654083887216) (lf 16174686383) (lf 16174686383)) (node (lf 130856783495310) (lf 1044920335097200652) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129722695729) (lf 666610815545278478) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745353871) (lf 13690830915) (lf 11745353871) (lf 11745353871)) (node (lf 1107989974220161174) (lf 9371810775139363586092) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827019) (lf 138004682096678) (lf 1827019) (lf 1827019)) (node (lf 69826975260727) (lf 1153029266679037972) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1269899) (lf 918839888039215168) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 8265060179407863906358) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 17180524571) (lf 7852597349) (lf 7852597349)) (node (lf 141304224719069) (lf 882806693040783396) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 26941055082509) (lf 138550143057966) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 1144031961552699476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930667) (lf 1071957875511640072) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211535) (lf 140753863868454) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543626759) (lf 3244397) (lf 8781713156148537688168) (lf 1543626759)) (node (lf 8929043885775664726162) (lf 8855220868584682405918) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433477) (lf 140754333843470) (lf 7852433477) (lf 7852433477)) (node (lf 141303419314353) (lf 140747018125326) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1450125) (lf 17046986878) (lf 1450125) (lf 1450125)) (node (lf 94905178124558540946620442) (lf 9372026947921477763116) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305037) (lf 1130533260654116912) (lf 15101305037) (lf 15101305037)) (node (lf 140204310421687) (lf 8560027923010472411158) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 352291) (lf 112155823800355) (lf 352291) (lf 352291)) (node (lf 17248559295) (lf 918839882737614912) (lf 17248559295) (lf 17248559295)) (node (lf 15369543845) (lf 6493884492663606050824) (lf 15369543845) (lf 15369543845)) (node (lf 141304358756543) (lf 1153030367264423972) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 130304007577765) (lf 12214501430) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 9372063005305799114848) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 8707908112678497615880) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375405) (lf 891809488611885104) (lf 3375405) (lf 3375405)))) (node (node (node (lf 109960357789828) (lf 3309943) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973625493) (lf 9150485867354883948574) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 90170355662884) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727597867123) (lf 1153049057485979662) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12080816274) (lf 864785697394393132) (lf 12080816274) (lf 12080816274)) (node (lf 9224227824150015983770) (lf 900815588623450158) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826975) (lf 130854233006190) (lf 1826975) (lf 1826975)) (node (lf 8121131113) (lf 101165136740374) (lf 8121131113) (lf 8121131113))) (node (node (lf 1026919682161262724) (lf 109961766567966) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 9372062987713613070400) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 6493929528659879837704) (lf 16577847527) (lf 16577847527)) (node (lf 141304358772929) (lf 101166881308710) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 61026184060943) (lf 112163608428616) (lf 61026184060943) (lf 61026184060943)) (node (lf 12175328511995280900106) (lf 101165472743432) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9298240007368015970476) (lf 1153003977374351372) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3350935) (lf 1153055656837546032) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 140753327554668) (lf 1597575)) (node (lf 4362477615) (lf 17046683732) (lf 4362477615) (lf 4362477615)) (node (lf 1062970472097464460) (lf 698139315498287116) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773452463) (lf 1044936278015803404) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25840603750411) (lf 10603749406) (lf 25840603750411) (lf 25840603750411)) (node (lf 101717107957911) (lf 7527055302971760164908) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900407449786155080) (lf 12349300774) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 139104664461493) (lf 792714903646765076) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963857191810515078) (lf 864790095440904244) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309039) (lf 9298023803242437673012) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 1130533262130511942) (lf 1876131) (lf 1876131)) (node (lf 1007723) (lf 1107975676205776932) (lf 1007723) (lf 1007723))) (node (node (lf 3154485291) (lf 138550008840236) (lf 3154485291) (lf 3154485291)) (node (lf 12027664485213765386246) (lf 1144026463994544204) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1117020816129425608) (lf 140746615472136) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227907) (lf 108857020432422) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 1098987168514834502) (lf 11074084997)) (node (lf 16174817457) (lf 6420241643651337650206) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 1130537656284774412) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 6493992582353198022670) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11745222795) (lf 14362632278) (lf 11745222795) (lf 11745222795)) (node (lf 136902151184565) (lf 8265042159511796252716) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056403) (lf 17181925414) (lf 2056403) (lf 2056403)) (node (lf 113039213253971786519593014) (lf 1098959680724140052) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10551960982613777399830) (lf 963875879145463872) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9371810785588483047582) (lf 9150548930943806783542) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564549) (lf 1130534363923857512) (lf 7852564549) (lf 7852564549)) (node (lf 9445872513900345131196) (lf 1062950678135930916) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 90671650296583557193433100) (lf 109963242962996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259987013) (lf 1117024657037197396) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722662957) (lf 882780299124572168) (lf 62129722662957) (lf 62129722662957)) (node (lf 3408159) (lf 101166881570864) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3342703) (lf 9076897092324469669996) (lf 4765048839)) (node (lf 64324987297813) (lf 7084369466302363254814) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 1130500273425743892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153054011731837104) (lf 882806691564388366) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1543675923) (lf 783715955963707422) (lf 1543675923) (lf 1543675923)) (node (lf 1548443) (lf 7896026214343152943150) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 1130537658700693552) (lf 8523620447) (lf 8523620447)) (node (lf 140204310192311) (lf 101165136396310) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1466531) (lf 1080976073842098252) (lf 1466531) (lf 1466531)) (node (lf 17248559293) (lf 9371864829330008408128) (lf 17248559293) (lf 17248559293)) (node (lf 7986815079) (lf 639585916427550728) (lf 7986815079) (lf 7986815079)) (node (lf 9445881521099733975230) (lf 1098968476817162276) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6936768500368374268044) (lf 136351656640566) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047028745) (lf 698134917183275016) (lf 7047028745) (lf 7047028745)) (node (lf 132507057823949) (lf 1153051256106614792) (lf 132507057823949) (lf 132507057823949)) (node (lf 3408175) (lf 1062946276331094064) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 9298077834343338311710) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272597) (lf 101166076878884) (lf 6510272597) (lf 6510272597)) (node (lf 68727597867061) (lf 6493929535256949604372) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 963864889196724268) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 7896125293534955274286) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 17181925560) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775554745) (lf 882787995705966614) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691307015) (lf 123155906297886) (lf 3691307015) (lf 3691307015)) (node (lf 97926681115943860034904130) (lf 1080973869248577608) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1908841) (lf 1153003977105915912) (lf 1908841) (lf 1908841)) (node (lf 141304224686305) (lf 1062946276330831910) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 91277957943850287122169894) (lf 131954818023496) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663115) (lf 891797947497889800) (lf 1663115) (lf 1663115)) (node (lf 62129856929839) (lf 7231862344203410636812) (lf 62129856929839) (lf 62129856929839)) (node (lf 3473729) (lf 1044942878038360132) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 8560181070686570725444) (lf 7158066364012550996100)) (node (lf 7583703085) (lf 138552827412566) (lf 7583703085) (lf 7583703085)) (node (lf 13624729743) (lf 137998104838156) (lf 13624729743) (lf 13624729743)) (node (lf 1974385) (lf 1153029266142167052) (lf 1974385) (lf 1974385))) (node (node (lf 1215997189164187654) (lf 11678277678) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135802102669463) (lf 7084360466799689891884) (lf 135802102669463) (lf 135802102669463)) (node (lf 778267) (lf 138001997414438) (lf 778267) (lf 778267)) (node (lf 1117027414004498612) (lf 101165002522644) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 7896026205551422750854) (lf 1080962877555081268) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341871) (lf 8265105214304626065460) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 140754334302278) (lf 1892515) (lf 1892515)) (node (lf 2056427) (lf 7305703376888051138596) (lf 2056427) (lf 2056427))) (node (node (lf 7181033515) (lf 105564793733166) (lf 7181033515) (lf 7181033515)) (node (lf 14430052551) (lf 9298167931624653324364) (lf 14430052551) (lf 14430052551)) (node (lf 7449976939) (lf 8560081958509419560968) (lf 7449976939) (lf 7449976939)) (node (lf 3449251) (lf 134148203872294) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 1062977062656868432) (lf 13221601413)) (node (lf 3691405331) (lf 8855211861385427648542) (lf 3691405331) (lf 3691405331)) (node (lf 1513271053890756684) (lf 1130500273023090702) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 141303419363565) (lf 738668409583337486) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9597722761) (lf 15033172035) (lf 9597722761) (lf 9597722761)) (node (lf 136352328261814) (lf 9371864818334892130348) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956932425629850) (lf 1130511270421233712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775538359) (lf 1153051256911921172) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12819095695) (lf 1135012670153392192) (lf 12819095695) (lf 12819095695)) (node (lf 175926223028284) (lf 9371954895824997842998) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443580645) (lf 140754334580840) (lf 16443580645) (lf 16443580645)) (node (lf 2089087) (lf 7305793448880598712356) (lf 2089087) (lf 2089087))) (node (node (lf 90673421238059478307602444) (lf 123157382692916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453641) (lf 1144050653250650196) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792429613) (lf 1153029265873731592) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522847) (lf 1098979475960266800) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 11363716799950764670996) (lf 9150404802561591132190) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 7986667543) (lf 137998642053140) (lf 7986667543) (lf 7986667543)) (node (lf 7986913395) (lf 882783597659455502) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 900827138461597726) (lf 12013723795) (lf 12013723795)) (node (lf 1564827) (lf 7379562416274619760686) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 140754334122032) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957968232630) (lf 140747554996246) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 3557072901) (lf 1117010368419266646) (lf 3557072901) (lf 3557072901)) (node (lf 17248559281) (lf 8265105220901695832128) (lf 17248559281) (lf 17248559281)) (node (lf 7449927751) (lf 1152999579059339272) (lf 7449927751) (lf 7449927751)) (node (lf 141304359002353) (lf 8781695104366632828964) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8707709974640019669132) (lf 112163071557696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 698139315229851656) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057627309) (lf 639588118269378572) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424565) (lf 8707908134668730171440) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1206988890263601156) (lf 3416479) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9002839869819446395028) (lf 1144001175227105310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967255) (lf 137999715794980) (lf 8120967255) (lf 8120967255)) (node (lf 68727329169461) (lf 738671705299648532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838725143) (lf 1116987276527599660) (lf 5838725143) (lf 5838725143)) (node (lf 12953559221) (lf 9298077843139431333934) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 1044942876092203076) (lf 843877) (lf 843877)) (node (lf 141303956283625) (lf 140747555340310) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2617548809) (lf 139648580960286) (lf 2617548809) (lf 2617548809)) (node (lf 97926681115943859833552900) (lf 8855401035659521736776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584161865) (lf 738665111048454152) (lf 7584161865) (lf 7584161865)) (node (lf 141303956119745) (lf 107764488110118) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 131403519221903) (lf 13690896460) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 1044920334828765192) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143666995246) (lf 1153011673955860492) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3178821) (lf 140750777417798) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p30089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x60c7908f330a5613fc63f856b22fa164c2cb8f530c9e191429985351eae3d0433083d91e9245ec37b86dd09d2434415f516f8d7614a235bc6b71ea145ae1ec85948d6f45fc35b853d22de15b48b5516f8d6e45f47ac8f49009a158c8b785691e1a3d540c18f331e42456c408882b0f92453c0a68285230f05ec0f980c91c7d20ee43c883b0a19460e415886ea2fb14f42b585930c963c840c18f0c8d6f45fc35b4f5b804a113c8a386810f371e6c40346b7a2fa15b47a991851e8200948c38f591e1a012c0c18f331e421adc8c185930a7e3d5c375865f089e451c403882b10ca1a1c12882bc8d6f3d642b2814d06c60a147ad85930a2214fc7ab86eb0cbe451c403882b107e1f24437850d02f61adc2cf81e30e7e18747aa51879e1a060c7998f21024a3b3414f914ea30b15b41ec9168a307060c8c0cf5b1e4145f68be917fa2ca3cca8becf491e663c340c18f210ace453c8bdc04d050a04940938ecd1d0a0a7c1ac8f590582456c22d827310223d5c41586eb0cbe21bc35c517990161d328bbc5931eb7193c7ad51758a7a164a8b9cf55084a38fa8b8c143057d45be29e916ba2d6164a8b6c6610e5a1a628b5c6491eb545a62a08596a2cf15041c751658e0a3d6a8b1c025228d45863218f5aa2bf0494766515d8076438a8adc3650ac6116c1cd51598cbe1ae28abc1271d09455684b880aa2a71fbc4095151800e004c076514f86b20afa8a6c4af0821202640487fea297148430e51498a421a628a3c3630a6e113c1be50f58fde204c1cc439786ca0e5a239c36d07b643d2238c471095a11ca41cc36b1071451602d806e855b15cc02e83ae85570aac16d82aca28714fc3818596a283013c03880048be71a6412385f2a27f00dc89ec05d00dd44ee04d91398f8e44de43587b0a26b002c0038114a267001c08b46f78cc21bdc37042838d861b1408c427f85060b4c13f486989ce0e7c23546b58a1a1ad441d887910d1429627686090ea52c5e19990a495432a8458b82fd153d2a8617b82f305ea2a8208ec4a909460cbc3ab4119823a004c08c50c18d8a4302433c5570a5e197c2c0884310ee219c35b46a382a600f40b4469d87e210a22f9c6a30a261a722f7c5f30a2217ba898c8830fa7217c3e9512f8a9e05c2896c5a30c3944ae14e829905dd44a619582a4a24f036408b51258a1e448e288861ca23f447c8005005a00240143109002a243151c846480990ee20241cc511f8dde401a88ec5a30be1446e38d87190f0d1b8e84382ef0cce093a36fc6df0a361b8a88ccfd71fb218847ea50d3864a434a88bcfdb0dde3f5288ac36b099e0e423f6c893059e1ff43f65113852222343f2c8750fc944462b787490db9443e38d9086a21b0dac2a78390a2170a7c23651099016218643c8860a20f05540d1801ea20b1d2430e51038dd6302a880c0150a511d362b3839986ca0e620fec1fd0e9a187287fc36500ae0e6a431c85510c543f602180eca1f7138c214481f9056207a87cd0eb1031336e66b86e919b543de0d08202a1eb00e41c750f38a521c7433284bea1e315a42c950ef859e1fc444487e8a1db052c3e2816090e70c4419e479f8f3e21ca1bdc36306f50e561b28394a1d721dc40450e9895612f420947258e261c92391c7130e45439e38982fb0e49198e38e8662a1cb0d8c29883c706f5198e33184bea1c7036407650e189e20cd43ac50df8e3613a436b8756a1bb04a418c80fd026d436e2c7865aa1730c4485c50d985fa170439450d789ee0d0486ac833106a1fe2869c1a1044a082242dc4cd0b72216a868c3290eb11cee269873aa19f0fd438f84ed0c1e1d6416e85aa81eb1c6439c873b0cc2151429440ef81de002c07a50cd82a600dc2a6827102dd432e021838a8f2b00143ca8792a19313dc3a290651059431e199875aa18b15041c450c38a861652860c32f0ea942fe29f8592a17b092c17750bb84860a9a85cc2f706811d6e38d875a989b0dac0a98045003d1e6e3cd88649897313462584bea16f153c022838ca16b20ac40340db81b60bba03dc12f00f5208e42a8822a167133c853c3f108251ed685387b4a16317d410447a58f6a1e9441684f6a15f15242f650ad81be0452855c0d9022942a605e8208a14f22244165093a12613da852c71b09da186c3ac50a39006428643587a8909f21ac427509f89a2282284ec6610d31426e2678412a1331c6439d509790f2200284ac84f10d6200a3e8c87f0fa1424e43e882e8f8b201c41587c4a0bf143482f87fe8eab1c6c3aa5091900221e44224adf862a0c7c56f508f8cee0bec393508d8b4617aa845c8590c6d221e3ef8875110121760d082048b37143c36e45998b32143c2cd4859910e222442c47a18f422172844d06510f5421e0aa815705dd42160d081dca10741c419f5081a0e20cf283fc30503ad1f7643f87dca0fb0dbc1b884bea0f7098483a41bd8b7606f283cc24320e941de17b89faa0eb068418282eea0e71c4c33b833d0e4a41c643e87f2a0df08f414848398a960e3a3fdc34305851e8e3d187fa8f231e4441c850ca0db223c3ecc85f0fb11f5644487d490b718dc394885b10fb21fc43e506b8fe241a644487b4a0cf22443dec8350f7941964448886a0c70b4c1535061860a076282fc87710710d161a08343910e22243f842c3868a0b0c1a1505d861e0d0a82dc3f5084d) (ReplayFast.packedGroup 6 0x1e5a167c87f059d205e43f88168b4322242d047eb91121faa3f0c8890fc1209e42a886c903b21ac40e47a790f21e9a3c7c8770f1d168642585a08a1b21042864825907e143240ac83d0a19128641484a08fd720942504797904e12821f7c81507dd0b3e3f582ce800b1e5c002478f8f1e00123ccc79900091e763ce80048d6f014c35b42ad86da0ab2865c153225d429638d90a48e9b015c3a6473b8e321cea864c36b2195431638d90d0a13f0dac8624759899e427a071c12d01c519ae38e866a835305540d447538e361d4a3abc71b0ead1ce638d875882e3054c0b8416f82a605ba0b5c15302d505b60a9816c87170dac1c5439186d60e422d5c71f0b551cde38c87388e6b1c6439b444d8e321cd21d7c36d075d093e0ab824e86e30dc4226416982a605a20a0c12b02811cf638c873c871b0dac1c6438986d60e22025c4ed009511862b98460a16f0cbc86f50798e3643827acc36b216d3d5e02980571c693d5617182dd054d07863d687fe8147028c00f41db83b60b540f04f53894e10b27a8c60d0ca93d2631085809e4300e41ed806e9e1b168c2f44d7f80720f82024cd7f00923c340c28f20881f151c2074f41865641e23e5c7ef0f9535fe0688d7e9e670fc420b486f8ade21ba766c4e9218d35fe6bf8049030e3c32742c3f1084d0e3e1b2838e9c7f037425f437d86c60df2437c7490db5215e2a2916c90a715641cc46f7816e007a1c7c45d07350dfe39685e88097186c86340499ea23ccc8b28f5100960ec42cc918100960ec41c78d7f009201747a88dfb1d0a46147a083630ada0dfc437806e871f3d44024836d00960ec41e68f410a820e3c8ab4423884612fa230c36d00c611a41d7438f80860e3a1cec4d7219101267a88f4906ca45cc024839d0dce459c6bf805b1d9a3c342b38f330dfa1c0c7ac8f5708ba0a2c23045ff8c8a1652230c65f0d7245c4436439da2e601247a483651ea2459c6bf805b00b23b347868e3f029a159c1ce85690ad63d547ac81f308c20a2c8af439d80960ec47a88f330b320e7479086f7046e45ea1ced1671afe3d440258f490762165c29e8f530b3245cc02c8e3f1e1a016c766804922c207a42b3814d06ca17fc429885710d61fbc40687c70f660e740bd810501411bde7a4917322ce35fc7868567029a016471f804900960ec47a885990c3e19143258f551ea607cc2cf86f702f517fe2cf86250bfd459e8b98007002e3d2402583b11ea20ee48b38f40909b21e4426515fa2be05ea217c3f1097d10ae21584af085d45fe29b84550d0d45de0988116a2e73d2402583b107860ed46bf8f41007201ba8b8c855101e0e723d6c8770f59201e0d98535080645f21bfc04b07623d442cc861f0b2e14ac29e8f530366100c1bf8807105621442e2859f22c1457e3e587ef10260e726fdc03500dd1bde2ff87cb0fde215a1bfc5411e8214ac37b802f06fd21be0198dfa8fd322243f482ce90030ec4037404b8096200402e8d7f00c6457a400c04b00923d447a48f3310de016c7668f0d22e2034440051718ace1b9c37e87031eb23d5c22e915b0cbe0a2c8c148019e1a016471f8f2103d2012402d8ecd0ace05341b2845d0736202c4088879105620043e4817b050a0a2c15e8f590ad645a47a081231d0a09cc7ab91470056032c6fd486f9ea23ccc8b2886ea2a7033c0ef486f9ea2012c7a48f0d0ace35fc799804922a6060c7909171024e2044742882b06b221bc16082bf04d609cc1428f591eae116c32f86eb0d7145c67a4915b0d6e3d647aa856b0c8a45da8a9d15f1afd450627184fca273198436d46f78a8214fc37b8f408f5314f42d1863d0bd9035e27f83988097012c6bf8f5101ae45fc3d447b1a272027a3d4c56d07ba3ccc8a191850b32165c7ab8f410c3e14ac29e83631ea601bc010803500663a146fd845508060df44038803105621ac42887a9228206cc3d851418b8a020c2cf807122e5035e7a8917f01ad1ec60688f208f270c040eb45038d9611c206bcf49009635fc7a88f3301ae3b34786850307be3d040658dfb0056454a281c0d71d9a3c34037856700ae05348a080d1018a0a147908e3f03d2140a06bc36500aa035c1ef8f4108ba032c6fd802b01a203147908e3f00e23c342b3879303d20e6c07c87b11019035e0378021006a00cc7428dfb01ae03440628f211c7e1e4c78651538ace015c0a6836501a203147908e3f00e207a48b882bf0286045408c80d508b200141cd91530f3945c62b3814d050a0a7c0bd8f590f96454c8ad47b190d61ec404d5141a2e244d23c9c56700ae05341b2807103d245043ce87990f261fbc415887910261f243d7839b02f6041404d519586d60e3a8c9c3992323027c89b880ca31f15ac2c9518d896a12bc2355179900221e402b9178a31714fc2cb5161a2c23d528b4c3df22d1462614f811a881f0dac01f840ea30720448c186b884d70a7c15f426384d6098c177518787e210b28bec59f0b89417e2cf905ea2f70a1415f51778b2616642a083e2a29f15042c950f58a3a147c00f440f881e0e3237bc4551ead1ade2af839880973d4435b917f0a563c340c18f21009615b48c285931e82192c29a8f5280971bdc78681831e423ccc0258f488a0705ec87a87ca80973d64025852b0a0613fc8bb85691eaa456c408882b0f92461c142914e98ff09cc15e46f79e1a)) (q (ReplayFast.packedGroup 6 0xe42042c61f0a8e202c43087a7086e02140d585eb09121c843968bab1e521bec340865f1e5521d63a6880b029a014c1b2805b019643446f9813100e2449c08b8e8101aa21d242bc8570141215606882ad0762012442a8f051e160f741ed8f0f01963c24319910d1be23c7e21e90e50f6137f629a8071005606cc04190a306f5215602482ad01a237f484783df1e7e3c7c1d8885503d201448314dfd87620f741ed80cb1ec206140f480511e8637f4831c07100560ffc04f87af0f5a1e9c40c8083043e10f27b0cf1d1be60ffc038802b1e461ec4040c803214202027adc4f30291215e098885702f53d5e2b4853d0c7a164a7a6d0e508793cc63a690f908753b2e32290f09c6314fc2b586f50b2537e61f884109bef0cbc1774de989a211325a2c70105812ad64209140929314b43168580852f0a5c08d488986c601c41ff88890ffe0de2444c7ad0f1e027406a917690f310ac41cc6610de621ba3e3c4cf0821078604f81e106f11ec60158878855b22240688e37055a459c71e8e350f8e38c43d880490e9a203440e80cb1bba25247ab843d050a040c111883902862d124a4c3f907fe217c71d4889855a1ec43e3804901a222240298ab51d8a3c140658df100e2252404e9137101a11741cb494980e2014c1b280f901fe25241cb880b101a1e5489b881d0056027c784821921be217a55ac88900a601241b287c70f620ab40689167029a159c3a6880b101a204c40e87cb156a032c86880fd01f210ac0bd856903d2025c6f9879500563c742a0885f0b2a0fe45bfc61f08792bc629b837c956b1d34406913700a63b1c0f4809f00e229b60658de894b303e404d4889855a459c78580d11e3e07a43e38ecb009e01243d88f31019637e40388df7013e1eb440c843d0c3e3d3c382859890ab032c6fc4839907229b407e8b2a9073040c07f8a58855b0ab471a8e4101a2418a156c7b10f8e012415680d101963b3c027908f22e620e47878df11e0a156403886330732203489b881d013a027c21e80ff04220fe4886840116fe2ad401c8f110bb20e3241cc365009e053442a874d21a2202c407881301fa03e407f88270f9605ec0f480971e4637cc3ca917100423c7441c8f290dde2e0479686fb22b23caa156c7b10f8e017415690d900de00d40688ecf22e601247a68f5b11122dfc32c835d168a087410b8ab515e206841034f5b82463a027a6cf5b1ec206147a64f6188be3d827adc45f1e553d3622f8f169e9713bc1968140800b001404f4df787f20ffc79f885f807215041c648558ab6159c7a547b180921ec47ad9167077638f23d8c04910be1f1c8af918310aa37dc06880cb22f6459403883bb0a8246640278f0b03d2465c7a6828b0f6146662b586fd0b2d465e2a985650b2e1bf47a6515f8092457c8c1c85f007244f2767cec51d9e061476351818c8616428bdc3bb1e3d44e62b586f5227145ce79a8f07030a3c6a002d137000945c6015855910f245541cd50e5903a200a42fc85f00ba212c872516d8a8e3cca8b3c05d109545961dd8df8a2c313c40a0515f87763cc26fbc3bb1d951f1e024805b228a002c0108039006637dc08b811b02620a143e380d122be377471d8e3707fe3d5e7ab8e350e9a159c4068813103a1f2c21e821902f5457e8688876a2af0ffc1bd487780a637c4784910d00e202743d79137212e203406bc0d706f51f1e8a2800b00b6045c098811b10ee212c01980d10f8d44be31e85948f8f3c7c71e8df900e20a147858f3100a207a414f809b1e9a44dc2b287c69bef016c43b884b228a00e442f804890ef37dc0249145001600e40198877004244bc7208e3d1bba38ec43c87ff21d61d3471a512f80b645140058117026237dc0248039006621dc01080d1211e014c8688df11e123c3c038887903c20272868c0530e9a203489b809d014201c40f48df2a11f3d2c78581851e3d37de0249145001600e4019887700b6436408b811b065a13bc068842d04160fc46fb8e411c6a418e0c28e369bef37dc8868f131e0a07bc5764df7a0c606140f48f431bee37f2831cf271e3a37cc0f98df787fe2bb243bc05b21a237dc43b8071075e154c8478051022e046c098828501a20274831913703d21f1e3e3817aa21b37c41ff8f0890ef21dc7a583c71e7d37de6fe83c71bed43961e883c51e8543868348136a1bf0fe421e50d98ae20eba868ce41078e38ea847cf0f078e3c22831cf23078e3c727afc5590c660e6487c84409eb70f4472048898c6618ac7af487fa0c60d8243cc3ff21c921de1de83b31e8521d6013879490db12b425a842890d70cac15348678a82465242fc3c507763cfa420c4a310811ec63d8817a90b7138c34e4857850a046242ac3d107763d2a425c56d075d21062538428907f0f347ad483d8e26216a41ac045221920ce3748866837b0bf40de48078c4a201a0fec64703f920ae38990d8826704a40994139825204e2395c7130e5505860a5816086ef0d8c1bb437986c60de209dc129027504de0948136826b04a409a417b829a05ea1cdc36507351d0638a87408e8f1c543a347438e2a1d0a414c713211d1c9e38987268e531c4c39447458e2a1d123fec6f310ad1efe3fe87be8fdf20d4419479d8fde1e723d9c7ef0f651eae3f787aa87df20ac1f7479990561e62408c82b10211f3642f87cc8fbf21d43ef479790fe) (ReplayFast.packedGroup 6 0x48362ea85c90a51482e34786970a51482628d850f0d3d06fe25a84af08dd06ee0df82c70375481e83290690642478c09c85f5012a10c2902c327066a1e2a788c0ad075610aa6c1cd831eba061c78841718a9a05c2901c61b040d4806199820b8d8613a43ab420784160b7410351ff816618341178208a3fb1d9436190a4a3f7176c20851f98ed647de30591f0a3eb3d5410251f389ca1d9c8f8c3330e711f7e33b82fd0b761c9444088830fbe1f4c12d434386861d0a8f7c44901c547b61d5869ca3d70c0c84c51e9832e05cc0fb51e788c20a9a8f2c5fd23c70c8426f8744a3c313a486251df87ee01ea8eec54902d9452e28d914aa3b7133439447ed8e2a1aac11e87ed0e8506b60d68258a163025485851d989da43128ebc54902d547563628756a3a70b3c3f1828c83eb05cc0fa425b843e056c0dc82cd04b547462fe8740a39f08f412d51cd832e21ec44187d50fa61e840fb81b9030218d28e5c461085520ae266882aa3931834059842ca38f1dcc8e2c6930e6d470e2fa8744a3830fdc053807aa37f17642e68528a333136c8cc51bd8b4615142f451bb85f619fc393519b8612466a8d9c08b236546e60d082270166186c1998208a36f088c19e51b58bfa1d128d9c087003d46c62578416a35f151c8ca51ada1021c9a8d5c6a501ee0aaa872c4df21c946a619e91a7a0e21ca28d2c3090ee6134439b51a385f6221c39351a18fca1ee28cdc4d12335467e0bf8f74a33b02ac101519b8eee460a8ccc6a90e85465e1d48528851f05cc14750a38a26428a3f3c7d90fcd460e2ee9098a303177c04781dca2f7018c855508ba1161d128bbd1310371291618f8321148945c6190874322d7419c09c4887910e09728b3c28122cb0b8c0ec515f85ba07628acc4cb0cea1c9a8abc5c1145944363598742a1cb0c6c3558742a1bf15a42ca50d18a9a05aa856c1d7034a17a2851c5210bd1423e0208168a0c703dc35282a8a0af150c0b550558a86414601b816ca08f0f748b3503d8a8245aa410c53f2079115e3f5882108ad40f62b486430dfe164a817c4e50ead2bc622a8af0a02b150c8784f2780823c9a7f4c03d01a53ea601f838a9ecb152c1c84f6183520bba2d4c5a9035109de02082770d6d3cc62a7804523293cae06c826f01d50e362a0838c8847107c2114f278a863c76137816e9e2f14ec1bd4f138a76455a785c24321593c262b685949d7b090c1544dd58ada0f648a1441b9e12106c6ea8fa902fe3d940208ebc9e13106c6ea8f0920a23c2c7b2817f1f513c2e2a1816f202a106c6ea826f1d7b049c75e4f09883637540c38fa8871b0f641c64ec583820bba738c81d08791ade2a6816e88373ea435b841b20a13916251846e9c7b00dc0374e29860a421235bc6b700ba38f47b2803707ba01ba43bc08f0829200601b88008d6f034435b90511c8a3fa235bd03d0d6e0eec82346b79ce2411c71e8f65006e150c43b903d01a2032c0298fe91c5201c435b90550ad2165430f8809232a40ba73fc54302d921de81e8e7f1c7a3d9401b83e10a863ea40b790151cfe40bc1d88e3d1eca433413790571d7a14dc01788769ce303147384e7f81a23fa41ef90511c8b06147d44e3d81a238f47f44ab389122aca721c45106f938f60be8fa89c7715a48c04e378a9e05ba6f8c2dd03b937762a7816c978b07340b64a6d806e05a2444c4e7230d21e6273846a90ef11448bc837c883706140688fe8882b1054253841a90eb177c32a486181b2028c89348578896199c071438f80aa0e3a42ac68b0a51209e09881488d73197c8a386b9104e2012050c5a50141078603883ff03c1210e1918360901300ac1ff80d7887a206c40c909721d6035a35bc0530d6e07bc8c847cb848609e22bcc4ad096a10b2284c8450b010dfe25984bd08510d4e277814084db09b41a982c0855b16a4050c075035102160428e3500920ab4068837f1c7a38dc1d88509030a39041ef8e3b0e9a203440e843d07fe0282284c6330c6218ac7208e431c8e39147ab87051c710dfe71b83dd030a3902050c0cb1bb9021602480d1010a3c1442a8053055a0ec41bf8ec508ba0e5c405880d0f4e44dc40e80a107be032c7848df1221a01c4015843d0106085404f40a1855a0ec442a8049010a03441c98f0f1e32028437686ef1e2e21e478a40a19e0a3c3c0508071019637c21bfc3b100b6032c6f8807106fe0f7c78780a10dce3c1c3768f171e320d74135437f9be2014c784910d005621dc09891271cfe114444483790a122022050c0530ab218cc1cc880d21d644dc40e8843013e10f44a4858103de0fe4788852b0a5e3c4c78c85a31e2a18fc1bf408590aa014c15683b10e9a204c3e58567010a07a40bd880d226e028407e885500a60ab41d8874d10261f2c2b3808503d2203489b809f00e2215c536408590aa034415683b110ea3b1c04283df1e3a032c3a6880b029a014c1b290d11be601c401580f90f29021615683b110aa1d3440987cb101a44dc2b3805301a202140f480a102f6215c07e8ece810b034415683b110aa0124791839310ea3b3c1f080850dda1bbc7958f2910f23cb2042c03908ba0ec43a6805321d6210c2b389491e4a151c4308f1b1e5a0ec4875884312923c944069137019637cc038809f03e63c9c2d1863f010a2f142c087010a5e3ca2042cf2d0af20212430cf3107f2))) (q (q (ReplayFast.packedGroup 6 0x300a623c095085110666548c851806060c66684190192311a642c419188e01f467f4419897a01f46128c0309660254214805d01a21062612cca91a4a05fc6758c851e4e3092699c4df0271349665481871a6533fe02c80c7083133762c090910f61332666e818319693316835833e99830ef47af4ca19942324c0c78ca49943060c0c38cc8989b01742144c4b89be439483390dc9833005400b85691e252f6e08f8c19015a2f6a617c53d0ad244ba60ec12317bd306604a80d297af0db421348f58c92164a08fcbd705ae0ba460e81d711ea047c20c8c2f1832487c25e84b30a7a1ea48748473085130be16f82e90406227c47a8c2f025a04bc1b58039003d30be08f82e905ae30740eb8419097a12cc2558413243e1ea42164c218c1a081260ec8f5097a04b4259812f02a600dc00f836d08522f5e06288f591ea2fec08f8183194123d620c811f1842331461784bd05d204b416b84b3025e23d41fc8bd7084e1ea40eb8c4d183a0ffc6254bd791ea0fe408f8c21198a30bc20c84bd05d204b416b84b3025e2f5c1ff8bf3189a075c67f48f58832047c6108cc5185e14f425e812d095604bc6928bd717ee23d45f18c4d08262fcc01583b31982168c31e85e918221cb4605853706f61ffc875874d17cd464e05980d291eb0b5c174815903ae349408f841918423314617812d11ea2f7c66087a921fa43a247accc5097a12cc21382d705d205640eb8bd7023e06bc20c8c21198a30bc29e812d025e168c31e85690f5217ac874836b0b2a0e0c00f88f508a630443968c0a9a27341c6338cef15e248646a24cff8f52109a633cc8919de3c9c6334c2f985e2ffc6908d1319fe0efc25e812d095604bc0c48c81189a104c1f289ee99ff04b409783ff19fe31340c48c8098c3049c63051718d1619aa87ac12b029143b626f9170998b34945f38bfb17ae33142b6841906da047c25e82e9025a0b7c255812f24422fbc0a98c4d1e4e104c5f98bdf07fe11447898205180e07ac57a4f138a7a0b9425c85a31eae14a438186fd0cd53496662811f0306488464b8f2718a1336629e859498a3049c6284cc59842047c5ff81831949148629085f0998312f42598426997b014c8c94c6583162f8a62ac29f0229308608f818f030a2f9a08fccb9023e3324096812b1842045c08a829f1926319425c84b308d60db4096812f003e054c0c08c72984331ac61088f318a931960c0818718e600dc5f54c2198d6308401a8c5582463152610cc6b024a2faa60bc16303ad23ce09680ec91631ec4401881d07fe0f1c21e411f897a04b4255812f11e6047c00f836b198a104c610836b197a0ffc458411f91e6305c20c853d097a12cc6328beb023e33041ee85950c7a3356062842c823f047c1dd8cc4823f31945f58c2102a631cc01488f3083214f408f87ff19a232f47898cc499a30f7c8ca411f9926015c2b3812d025643ac1c7915b073631ac66c8459023e0a7c65c4c6582a631cc0bf8c92982f04b409790f491e7319465e8c1717d60f34010800d001e106429e8c21198a43a41ff8d2511e618f42d18f570a5217a4373865d0e421a2c66a883f8a6e20fa479ccbd06c614f417284b919a223cc2c98cdd0dfe1be466a866b19b214dc22791470cbe14a42ae894f0ffe16743c84d25897a12cc681c5690ada109a60bcc65182d326e28c85f0982f32f401a8c551842114466290e907fe0f140368b7091e7192466e441991e6305c20c8cbd18cb010c62a8039024e2faa20ccc17184233344798419036a31cc01b804117d6049c62a4419895612f41b98419182e3084666840305ae0ba40ee898a987743b41bd4c17982e0b5c17481dd11e631946818c9b180600dc61d84ab097a10646198d2507fe262a64dcc1711e6062464280411849319601c8c03008630960938c64982f23cc16b82e903ba326c612806d095600e425e8419182e00e40d98c2b1562122c55c4c2585ae0ba40ee88f31936309460b4cb180e2020a612c1b305ae0ba40ee84bd0956105c5fd84011315305e25e84ab17ae00e401b8035083230ec6158c17184a114455c4c9b983a12f42558417193606cc16b82e903ba262c200818f1a41326e0339221036623cc16b82e903ba12f409684ab025e313402085430832487490c818319363144658840308aa2ae290ec183192d37f62018dfca437214485a837a98f731ec022803917c531ee5f9803718f530760c18c1c9897060c64d4c3b9876486c6194c3b835e06cc6424c19983207bc0f48cac983312f425984ab097230ec0f58c4a91e70b5c17481dd097a12ac60c8ccd1842487420b8c73036a23cc2008cc4a43b0b5c17481dd2439488e1b68428a43b04b409792229833487416b82e903ba12f42558417244a30740be8185183239fc6175225825a04bc0d988f3185610046268ca102fa0122911c16d02a6145400f4cfb86260cfa479c12d025e23c4479801e985730ac20083fd184930ae615840319f54886910817d03122f9a910cc6f03062f8a90fd21f03160614637521f990205f4652521d825a04bc654921d003e054c0be8c84a43b0b5c17481dd186612f4255836b0832340c90f921d1909487e28a816ca43b06bc47983ff1a49486e0d88c18a43309c40b552178b96175c2945215898e420c39445a78e3e169c25f521382aa080a908c109021e007a907c1a70411) (ReplayFast.packedGroup 6 0x421c12385288dab1b548b0522b896a109a914c03f07d1489e189830f14b9432e8658528a44b00f473f522186220c3c56c521f848e0bba90ec36b06da0f8290cc5130a1e1b8290ad08b0501476e1779087034a14a25ebc36f17ad45fe182917ea39705940ed51bb998a4372762d06b0675098618282611d8946d600c811aa0f70684182802120f6075a8c7c2cd03ed46060b181daa2ff07648b7c26105dd45b627883350eb5459630b8528a2c709840ef51618d9e14a2897c6c5009544361879082a2071e8c19f5101865a0bba874c1a50b552f1601e8bc4a1cf041426e8136a1ab16e48ed50d39a4a05b401b83e8a1970e042a850938d7e0a9a845c2e303bd1b2613281de8d7f1afc3648528a103180c3038528a0e7139c216503d873e11c2404c3b310110e7638a839c98ff138c63f4f5f85ee48527a5c31f236932d61f88cb497c715545f14717846a4602136c70104d90a5e06f82968b431c5c2d043ef86ce0fba673c4df19cd333618d8ccc9e93138c8c34f1789c63202628c30718a130662768c189e27133c7994f0980623c5a729c54d2431392626591ba9c8715b481e4ddd879a458a578c02f15e1375602d91269ab3150c0b74d4785ee41ca6a2d08121cd32e62778cb897cf152c5f34d25808a377242fc3df10bd344e02290ca9a0f0c84834906509be339c09b86a501ee11ba681c4c5086e13da207cf59081e075a677c4df10f6221483490650f4604e48f181ef2171339e1908742999b136c886434389b60c54354834305853326272832f0ead32e619880bd028132d68b68412995b1db48624ca189da0cd4058875b2396102a649c78d162d323e3b29078991304447a54c81899e13f2143d0650e8a1d0424f82870fd131fe21684a709f931ee26e80ff026d31ce26c871509ee0e7441685f520d2434c04a813898cf0fc426985e7082d319618a85fd0436422a630c4f1066a1d5a62ad0d509ed31463498734989b182483c4c33860a459413d4c1d85ee456260cc6150d821d4a608c043235d303e307852898171e9409c4c078666182c3aa4bf78d8245ba5f5c33509e241e43ab860522dd102e19a9160880f00dc6194295880e102c25f4293852a0b241494be780860e425f1c52d1e912f862a0847297bf00c429d837c97b72f6c5ef818f030e39225efce53030639325edcd571ab206146ae4a5f81fe040c52f48f3825a04bc4794b3b811e17a259ac01722012b5e060842891eb030408f48f382a600f400f44b989660b7c17284b90cd61cb43ab459da1261ca2010c41900421674650859d189a2f6c5f58bff0d7231922cec4bd0966340c2ce86b9189a2f6c4798519199123ce2ce86b9189a2f6c64b818319711ae601e8f088b3b31340b545198a7a1c1447a416ba442324c639817f17d5008620c8c510d7212cc0b5856d004217d425e842682d716740b58c4d194a192c29e85930e0a323a0b5c64b0a7a0b5c2558c33039e010401e8bef02d6315428c85930e0a1cdc47945198c9614f428c416b8a7a073c6198bef007a192c0b585198a3243a42f6416b8a7a073c0b58c3317de00f432585930d2623ce87485ee8d73192c29e8c4d0ad633fc2c98ca50dea30cc0208c548043192c29e8c4d097a0b5c25982df095600842d185691eae336435c8ca50e061c143ab87370c3a17a42f581ff03a610a41ec90a68d7315a42d1864b0a7a0b5c17281531866073c020800f02d617ac789920b04f900862ce853d195a32246a3817f1866073c5f78cef18ce00840b58d07243209441e68d451a26197c37590908b3b31342ce8be1183a31342ce8be117ce192c29e82e909660b7c17284b9163a329467f846f055e303c2b2828b08be2cd435c8d251832301c3ad8b3b0bfa2b5c05d820c8d733134325853d19fe303c010804317e62fdc35c8b3718fe440a2cecc4d17ce16744798ca5163b010461948f3989a192c29e812d096612e40958cff1e4e303c5f18565163a0a147af8bf311e62fdc0188007022e1164235856d0b261ae637387030d72302a58ec4b3097204ac855811900c611aa2cecc4d0c9614f416b82e517be16745f78ca517c633fc6078c610502440c605845304ae2c743828c1098c312f425987031baa3d5c2134bef808a30ca2cecc4d0c962fcc2ce8bef189a14f438185930a361a643968c108b3b2fdc6268bdf08a200bc1b18be7029a192c29e8c0b0a6e451c3ff880510c6315467f8c0f0aca440c32f917f0d021e4412b87210b3a339c5f14c55989a0b5c1728ca504fa073c82b4bf7989a0ec41da8ccd17ed314620c8c4d025a04ac6408cb502b2152461981cf00824864003802102d609446288c7b17fe2f7c60585310796390c377880510c6048c8bf8be10cbe31546074c5198c2061c6284cb5989a31ba640cc4d196a32045f74cb5989a30cc0208bef024e316a652cca517dd3226656817f1911323e647817f19693d7e02188f298df31bc7af8bfea1cb1b5c15750918f3645fa673c1cf0bd5329664b817f18ed3206673818d18ed31be6378ca502fe3202637c187031a31ba7afcbe703022f8a784c54903aa05b2692c12d025e2494493801e99ff1bf48c74ceb8c9614f42f64ccd8c9614f47844ca981da0a02626c0d1189a3216065811e989b12f42598059189930ce0e791dc984b00d40764c038566045220ccc030832032c6194c03984a)) (q (ReplayFast.packedGroup 6 0x4de63ba9377856a0d829bac50f0c391ace08186b2a6a34d443f85373862a0cfa3f6c6ab0fd94dc61878315167d4db65fb936b89a64daa3f6c31b0252137c87687ed012a4db29b7c7e926db0654101536b8bc24a16348844c90ab0cbc942473b89a61cec39b85cf0bc2215233cc67904b94da62b68528a6cf134c2ed8f32a6cb1d7c62653638eba4a6a9b0d0651e954d7e2d685bd0e76280a9aec7690ead21fe19187690d8a21fa924c32f24914d6e18c9069026602541015239865e1b143b4923884031d9494d4077840201da889c769162d1ace18d86b3222633329acc31306754d5e0eb854902dd4d560d0908503b24d4e01e8d58a6a341a4699416f806e05ba9a7d06920ca418c17190b0859703a450741fb8cee15f480d9349201d07e60fd82cb03f14d362a181daa69719b438550b1864242c2873c31921cd38de0228e368523041426e8291234204da116c22d064a0d829a4c53f0d354d1e0ee81d9007a1ada344c03b05011a1601e803b04f1140634485010d0941f627791df20fa007a8b2c2f5037118463089164a68b438c98d534384fa010413d534189be0c8409b4d33864234ca99fd0630fe14cf629f86992677146c2c95339867e41ac9485337a2da0a7c20553358b822e6a999c4f1017a4cc61f8861b08594cbe2a1853f04fd4cb61cf928f89ce4a3a995c0bd264d2a0608180fd15014ca62fa8095040d4c9e3068206a64b15142f5525ba4b61d12991c1a723bd4c860aa8204a25344a402f8206a63f1e8431a531da3420a328b5d1e30642137c8b5531b84f24c2c0b653198d661d1a849c2430d2a424a98bc4db0e89186630986190a510a2683292d10e2a0c64094906920ca34cc14480950fd206541045315821a041c00f531384f6010487142898636137c6738289026d487e38e921e8b5300ec01e827e80ef01dc2d45311866a13c43ad8469881611a4215526b89a61cec2e7926aa61f2c242418b02a61b112425f529585ea0d028cbc42d08560fd48cb4b5f865a4a525adcb5b08f62d7a934c66d24d1418e26f832120c5456643d9158a0c741a48329062a3ab0cbc8ea530b84f2153413e53098d4a11d2983c32d054d4c161fa842ca607018c08d52e787e210b430192e6a26344c4395510184864402980c27b05de05640ca81b8a5ff09ec2a488faa5fb0bf48ac52fb81ba03b297cc4d30bb61cf297bc01901d94bd68cc88910f7a31ea925c31f0faa492a979d159141d4bc62758140a5df163c38852ed87fa3c222bdc57b0c754bae2779186a5d31d8c8cf91d8a5b30ca43b683609ec30ca496c4079897601e41fa8f60a5cf10b43038529242e152c20852e58c0a1d5296cc76d24c54aee2b492baa33f183c96c4f238cbe42426bccd791e46467c6cf4d799af2061c0c68f04a5c7213c42352e185c6099c0ec526b8e32318483c84f10ade49aa8afd15f06c14b7e38c830522fe076425582710e79474618b91d0a5bb032c6c4cda31efa05fc7964d799af206046c44033860a058c01952db8afa3ee296cc61524154b5e18286970bc61cd296aca230bfa26a2969c18f03063e0a968c5f523c54b3e1d0842aa59b111c35e868d24694b2e8df92c9a45e14a2963c61b0419495e19084df24ae478a833c32120cd4b1612182a4a587368c74d81211dd14b060918d6aa57f190c21552bd80b6045295dc56b0eb54ae61cf92b789ce109a95ac2e303ad4a369468d96a457139c91552b381da09e2958c1731f154abe2c990f10ad61d52956c56b0db949ce2fa9272981f13b460c8c0f0e714aae26e8321199a041492b52a984ca0bba953c1731b154a9612186c5054d4a8e2b7914b0db900ce01981d6a5433d5c1f0529f8bea478c44887bd2521419e0d0820310ba02542fa90671a654a760b28c32a0cf419c8f151618666458294dc6c518c14a662278ffaa52f136c7a54229845242a60d0833121514a56365811105514a4e07e8290a523137c86e528f90da11b2946cd870302374a945c3350eca498a93fc243249a49fa944c30f067d4a1e12280d904f1497e92f8b3c8e4f0bdc39352858dae1d6a854c60d21514a0e17a8990a50317743b88c50a4bb17d492e51d18d56474293fc2431e820cac38f9092a4fb12f42d5527b860a422c13c52798b1e0f9a8b0c6170c22458293bc5df03b52fae83c860117d549d61d083e2a45748ac23652738d4a1d6a938c3f50c1e16aa937c39f07c549b6397907d241549ae83e80f4a4d3056413d526785ba077a932d1850829498e30480b8a4c3176c39d525f82e62c2a92ec095230d496e8818892a4b30e7c2155257a0ce04da831cce720c604da92ac1572459494e11481a10666182c10250b1a3c642c4699525188063fd28d8c4a32361493e38f81a505dd493618281650d2a09ea925c28703ed49263629238a48f16ec0cb81b8817313b439c40a38172028a897d06b026d324e8978c928def21f439440bb81761bda83ac12d048a41d2874c4af21d149160b989a8a4871a6413e5095a12a1712762c3131d8a31ea920c313198a31ea91fc3110626293291ec30505c609940eb523b82e63dba91cc4ed0ead2cce17182d504f5297659980ff14b948de2658728a46b091c3355091a1222bc247dc27b04fa01040b648f991f223ec29452338b762aea918c4cd14053b363618ecca45f0fd42d5522d848a007a8b0c30520ea) (ReplayFast.packedGroup 6 0x716304842b0eca1db43af84ed17ae10b425e83f507ee4b3c1d1839f038a0f7432a806d0e361d2c3fe922d0292102c13590e304fd07160698149066a45b4205826b22ba1b3c3708661038a09fa367c2430d9e2b4c98783050b1648a404953c381620522615cc2b08314eee5f3827aa45b054c2a4922d0be14ebe10b8d78a2cf0c148b341c58a4e00f4049801f060a07149c0468985a20b6c2ec85450d12024a916c305038e058c91653a98a8e0e2251cc035050128de51b8a38a73b02c49ccc4f30eda05229b7c33f22df0bd417b89968f6b1ed409b426984d245ba6fbc71b048637da79acf3526de06040c68d8aa6df35ec0c38f069e6b3cd47c1817f1b554856182803f008648529b6c2e305aa0a029b0cf6f1b32061c7dc5265a4ca19529afc3af0a360dc2987c5290d32054c13f4b79892612242488b78a617017c96252f387c2151c2f84b55898e13145aa52d5a0d24372921d087245b48b417751b58d0a16a42f985450a7e19528d6c51b0a1e1a62858c1731f01420e25384269d0f0bdc8d64ae98926122453e4a4384222ba44158ae09473290c1088a38983b307417b908298d721f44154bc3892612245ae4bab89222a5256cc4c7098a130c5ca4a37842e087451b4ad384fa198439d48718902124c2448baa8fc736640938e948e774c2c92146e3802246d2333d06520d20684113832b216115ee18e812915b10d6621a857a868b0c541a2919885070cd43334169983213b40b485cf219d093e1a28f4a83f70c541898a8c82d31cec9b682d10ead00264df86e3162e0ca44388a2309da050c3ab86a500120c041188361057a0a0c1058a5d15a60864774400980121b8c58b84ed218a183c0a193b910e2288c19487570d4a0af40b486cd049e0c0c4bb8359144a07ec585424f86521d5c35282bd277225dc127835925e5093e868824f01de0b2c9dd43598fc6289a0b4c2bd06521c6c08c8a5d25aa0c0c1ac836080131b8c58b84ed218a183c0a1832910e2288c3ab871b04161a9408c8a5d15a60864004835506a23b82004c6a515a6046452e821906b20d846358ed50dfa0024772816903023b1a1acc35901a231b476b8d71001205fc0b48ec890e31b8c27691d5216e288c58b814306521d5c3528e87060208c41b0829f12ee21c412780ef05962f0c2be8e9904324c3a5e1cb091786086407f8e7690e328942be8a270cee1bc44389069135228649a4c31d18f53a1e51186e309da4754743830325a93a1e37184ed1446475485b92d521a2093c07782cb144a15f4743815b158a11e456052f395322c2c3ef8b08a5ab289451387df13213d5e1088f56a3d34c7c44746e38dc626fa8c7c21f0bfa47a27abc19703ed1b8e51486e31eae288c8c792d5064a4bca96ac9a92762086407782cb1d151b8e7ab87151446463c4c882f902b6274c11e814312ee4e649dc86e3064a02cc9b787db059609628c7cf57028608c41158a230dc728a437189769eaf26fc9af83231446463c181937925aa28a4512857d25e63d5c4d452f3816643da96ad35f231e0c0c51190d11322056c10f8f2c9eaf17f410c8fed1eae3f928c7ca2325aa0c048c752d594464d7c191814326ee4d845148977144e289417d867725aa06849bf887b25e54b56512857d145226a496a82191fda3f947f7914b26914d86511918fa31e289a9afca29045608c41078143144625dc4d4899109be065c0ad82f9231e289c181935f03724d843e7518f9322056c3ef918f056a2892891d0f10ad2448a8c7c5bb275d1f8e389831d13a62644949823d272e1f8a844cf4b21124352581c31b273a2892371c9d313221b8c4d44ad9a0d21f843f4813303e20a32371c5fd09be04a411e831b0e2a08549cb819711161edc37147d7a1121ca23a3c21513511b8e3eb8747275207da004c009001606a43714ad395a6293456c918f160529765408a5ca7370c649cd508d8a7a42329e0c54d0d354efe2a686a0a53718b47ee42a1866a4a6c105811a81bf0a8406f53bd9b9a18b46eb53bb9d1a3a840c08e82a55f10941f0526b8bc61a4439a466782561c6c843926a849f0ca418192af0a7e14f439a40df81be199c127413b81ee04ea8c7c23d05230c64148428f82e6463c14753b9825225da9dbc34519994ed617b8e4920e341c4439535b81fa4d6a7abcf5721e214fc39a53b38302372298cc31b26314ec64d4817313a54d3e195934e958f056c56353afa02e475c79e50d1a1a2475c39a53ad8d96045a9bbc32326ed4de6181832326f14e562dd9394a75707cc7be425d85e609726a3c5bb1a8d4ea61458136a74f0bcc1a0488785ee1ca2395c8870e554e9622384bea7471af4223846aa7431af436391bea73f079414650f38ae643ca9ced2910d564e6e3dc87e525254e6618c8321167d4e5e0cb82f9059d4e5633b8724a52708f4949472b85f61caa97ac32125e94e4e43e90d4a6eb19fc80d42538fa20b3c12981b8a66b42342d19374973f48cc5cf8acb0b7a2f32919d3350b7248ca99ad335158d4e46184868b0e6d4e3e18482eea71b15242f4538b8ba2178c36a538989da14a436a86150eb54e1e9a38734a6730c8499c4f5389463d4a9c2c31524b54e0e225866aa4270cc405e9212a7031c7412682eea6ff41a483290b0a34719fc26580e923454dce1799372a633136c98c537d873e0f9a9bdc2fb21a9)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc2f98bdb1af22abc1238a95098e07b4044808d0d3a4c3c908849112592abe10b821d17552a56557821115d529ee692826907d212a46fc8bdb27ae4b84521c6e103db290c56f81ed0636121456a4a4389ae1d141ce888b152a21f4521898680eb1cec05884ef09e61c342f981c50f0e446c1838a7b220201d499581a9055a4c1253dc70d057e004239dc4f302921c361ae80108a37062c0be8f9a80f304b49c04011802208d403c8011046a146c27981c50ef22a5c06085f28a37004427982350a3617cc0e28b29018243a22f9d3c301a5146e53d80c11652004411a86490be61df428d856d0e19146e3be8011046a2ca43249265060a0774171834f03b629ec05681430a362ca40088163046a19242f9839107c5146e18285f30b2e146c2b582a7170211c4855873a9653004411a8daa94f710ac008823527ce034c1a7808b010e172c32a856d0be61df4386c597073e21c22f9c53f2539172e18285ad0b9a17640e48021166916a68409383003d16161888cee8023004432380798c8636aa008c011045e193c3268237041e071406480cf00f21dc47a98f33085613cc18393e10d2e2f9c34793e70af20524277842d07ea0fdc0d4910117020ea493686dd027a11ba03ccf531e6601e41f48d251e6911fe18a8311061e2b7203cc4f302921e1c21580790e1a1a942308353061a0cb423f916f06821fc483293e325c111fe56c8247169a135c27a8b2921622baa123c491169501e627981490f0e19b434a868d00f205b479a407989de2b64215836d001600348cb91e726060d4c18693cd1295004603c801109e6091c1b6814909de02c4069842d17060fd400685a924161cb42b68654848f00442798247029209ae27780b1230d091e2798011038a1e1c123814909de02c421680d307ea2e0c9fb85f0848f052427780b1230e4f1203cc42b01623d6c008c0110c9236aa008c07900221df4060926480f3195403c856d06da050c3be82ff038a09ac2c5839f048e23ec89c834f054e11fc2498a7b09022f22135c65500f21df42b685970a8609ac99740798022420c03c80a181823cca03cc65505fe01e42c2858b07c60dac6928247277501e600880c1002202b4059814305fe047c1a780a109ce48ac2138f0b00f102863be8b8080230bfc21593e701a60d3c2f985ad00420044044808d0b96175c59a8207014100462f9864901a61df43bc82ff002245241f440118022326c21583af20e646d45bd45f38856034c7a9877d0ef20bfc32a91851bf246d404992f70be52e0e0a484ef230e10b45bdc3f701252d5e1b79222969b2dec445882f0e8613dc5ab843316992dee43e89df1056261a4a5c94b170611dc5bd494b88fa12145d64947929611dc4a346f785ee1bda59ac36d2486487c1d68b34802300440038092a7ef1a542d453c58caa1bfc37c85890b0610ac2bc80d306da4f1491a85a905aa024c917801b0a5149b6273830708563d4c83983a9097a0fd4843926c97cf0db41d090d307d2091c5f38278952f43a42ee8654952b085c10e8a9708662a529facd9d02fe3dca9f9cf7f030636929f6c4b108514eee9dd8278a4fb0c4c63d50e9860a192495f8f530af24f9c9e4836d0ada4fb43c390e924520ba493e53ed8b121be437f93eca7cf12c425d842ca1d3190c7a9856d0c920db49f390e924514fc6273846ca61f018c1d747b58f6a13da8a4c547106a0e448a4930e848f055c12353c58df21bfc91a93c4a59341cc1d7424785c6091c96453ef831a05fc7cd53e98d2a4fa29f6d23525954fae53e838aa7d305942a852cb8a52069496551e784860cb48f392c4a7cf1774182864f0ada10b49e484a707ea49b29f2d31506a54f8e26b8742a7c30c1c39e53df87ee10a29eec2db05a209ea936c30724da1cf286bc4d7062a435a9edcd6f0246358a9ecc17d0312363a9e4c15327914f5e6bc826919962fb49eac18719294f4e18a839ca6c34d8465d53d1896212ec21353cf8a8e011a880c12b22014f367438b58a7973cc40e684148123024453e8414a6c32fc40c78ce89b5736ac9b053c982aa0762261c4c509862d3a9e3c5490be14f162c185890dfe192447d815705c64b229cec5ad004149961f8841724ca420a997d39d0091388e0d881af1c4517ce99785f2a73b3edc0c48da8a7334ea432a51498a8a45242f8531b8a7e150c13d4c5589ae3152987c04304fd4b862448a1696b312242408b58a5a70c547435251891212045d64bc189122f0290ac4c5098627fa53ec045242929ee4eb92ab143911fe53e847f090e29ea53eca7d08ee2a0a916c30525c1254626284c312a148a6183920b0e79420e25190828be705b42f94daba5a636ac0c28d8a9b574b4c6d547a581da4c6a290c5130a4117ce98d85f304fd123e16d828084d709ac24787fc826b13643d28134a3b7023400f515d84860cbc152507d8a2e14942f84c9b8a1e326a5c0c493090212445c04bd7860a476a3fec49313f1071630484ed038a4e748c346e1898e130c50a46cfa4a2400a0e2c1c50c1232849cc426b93f210cc50341c58c124e74279875f09aa1db43b281c50c9e08bc11a826b09da10b41fa83f7035210ac1d1839f097a2f5c06883e90292102c06786cf2432046c00583908d9f102c38d81070d9e0e4428b907c8d9f00341c286d4838b13cc304939d0eda0714135d16d0291) (ReplayFast.packedGroup 6 0x1bf437c80231ffe0f6423040238df21bf47c5879b0dfa1be401188130e99008e3d58b1d1cb6060c7e190090046386c0bf8ab31e79020e0e68d248047008c038817f1e7a34945f781ab202e10040414b1d830603247e14ac3824e3aa23cdc6f90dfa1e6c7e18ac31b66060c7c5479b8df21bf45618db30f362c6e0928ef495670734912479b8df21bf47fd86f520362b0c6d98ddd0ffe43ac3cd814b0ad61b9c55983e30b1e0db40318f8b16364064212817f024e3cf47548153008203640b6801f039a07048ef4b1b9ff6406c6ee880510c614dc5bd8cf50bea05fc79e815316360944343865d0a52049c7548b1d008209d4132922f02da0b749274b1ba0122dec7fd905726a6073c70d8415202e0ffc3118b90956711845594ac38f361bf437a86f920363fec29b8b7b029615ac80480cb1c360ffc1bb87ff100643ac40e8ac316363ffc1ee8b7f0b292c6e7c58ac78ace43fa561c459208e2ace7ff874d1f15201e201802b2436201a3cdc6fd0df22b1c7fd45c7878a0eec812450ba0560ed481d414b9712052a0bcc03102c1057e7df844f1f65052e37c86f50dfa15045bd86f90dfa150c79e86f90dea1bf42a18541029605e40af815b0296150429e852b0dfa1bd437c86e720363fec80b837d1006201442788630d02142c2e383fd201116be79c844f1e5d05e629586e720363fec79e8b7b006214043cd837c82972b0c2a0853d0a8614ac37e86f916561be437a86fd0b1a150c29e854115662b0c59682f70a561a940bc8ffb2036405c79e831506c619cc2dc85af029646dc78487f10ffe41943c885f90e8105e656186f90dea1bf42c685430a7a15042958ffb2036405c79e83630ce616e42d7814b1e121ffc3c88f8b02f22d0c22c8b1a968705fc2b38db3208e3ffa596cb7b16852cae7fd90171e7a16e42dd803118752c6e58d86cb0d8a2e1258dcb2b0d862cb2561cac30df21bd437e85410b1a16245bd8b7695872b0c37a86fd0a8609fc37c858d0a823fec5a58035076a0f347ff913d1b652b0e2c48ac30df21bf42a08b1b25322eaa561c6f90dea1bf42c685430b1214f42a08ac317022e249ba8b7697571be437a86fd20352e2637c86fd0a823fec37e86f9158f0f148044ac398a2135422684d113ee2e245618ac7090a2c6a5c4cf391e5e113c5084ac7958e2c82561c15b158e12145614b818b1216345c04b839b4a113c6d84b8197062e22559c53d0b1a1bd437c8ab317012e0e2458bb897032abc4fd8aaf028e12442458bb295671be437a86fd0a822acc5bdcffb089e406a559cab30b122dec0a38bb096f72acc2c4858d09222dda5abcac30b822e4259ac4ad09f92b7e56f905895ab0bfc9ee8360958336b479b817f1f092ade6d68fbb03123cda559c6f90dfa14f480b86f916ae16342a1853d0a8216ec59a8ad515822acc55b4ac18922122c5604b578a7a16242a1858d0dfa1be45ab81470b7616e45c08b7b09222ac25c0d23316f708c45a64b578a7a1bf437c9016969b0c048af4b4b9b660f347fd4b35811e08c40ed4b29819e105256fc44f20612b56267914d09f92abe1818734952f0bcc11085bb1a892a5618282e322c51ace11e86b294874d44161494b84424a52430d103106d1cee17b82210b76469c94a470d8d264f820b4c75d02d11a2619987548c070bcc19f45f38ec642da2e5d2c9085516a615992a48b3b014c66044d5861249aa174c4c7246102de05b9322849b09349c142d785d200842d682d703b911f61908c7288ef08648e6428786360a1a14ec4df240d096e17c825a81af0ecc06b429780be218203ac4c70b39004600881c509e61c3403a8305046a17cc0458087052e0acc3c385dd279203040a484ef065a2d5c9f2429780ea13cc38682350be6030403a84f30e1a08d42f980870116023c1828011029204ac2778b57052e18fc32193c9057e1dc438086fb053a0f9c1d1841d24aa46cc2d4816503b2459c26a82eb1c7d0a760e280110e1a01d411a84f30be6052485484ef052e17d4321863f057e1dc418293c916ae021c045829d02ca420453d92cd08fe252c97082f709ae496a14ed3c903b20b741a9921114f635e410b89a708fa268214bc4f3038a00443868075046a052427785f3010e022c54b90e9085615e49f387870caa172c37d85ad061a04f42378b591ebe494203ac70d0022071403a86470c9a0a5c06484f305661e1c88d887124da41cc14e829b037d0a5e03a80c900ea191c11780110e1a0afc3b8864f0c9a07140678f531e660a5a156c48112690a5e123937d16b2494423f8f5f052e1704500847713fd0a5e240898e848f12440f6c48913e101d63868011038a13cc2f9873b09de02c45ab80750ee21c0415986fb0e0a091c31f86b904d610b42bc8b83040e326c83e83f507ee48d401f852907d21a241a981ed17b635e40f78aaf09122b8a123c01100ea1c1437d82b30e021dc439d84ef01622d5c279870d0be607147a886550bea181c30182ad052e0b6c168830d027a290c140803b152a03b400c8246952b35e45578a7b89222772521c26f1a4a0fa45ed92e109ae1d1444987a3148637e4252846f26de2d62521c6e109ae290c3a2839d27b6224c1e987a30586277214bc4f30be613bc0588b5702560d4c53d81ed07ce4df41f480630dc6046c14b803f048f024c00e9383219507b627780b116ae)) (q (ReplayFast.packedGroup 6 0x1f667e85311702425c4228be31a52100c698807d0df634b42ab844f0b0216ec55c407d957a06cc2dd8cc70c8e2e8a01ec0011a222f846918cfd1002016435c803d0d46349c0b682510a9a34ac3778ce504de317c22a8af1212201f4402865f10c634b469885010df616e42dd8abc80fb14c45789091212e141c284400180020334691807d185a0ee41c984bb09622b1a03ec801080e00040668d2301ae1d3403e8d270ab20d9402c8809211e09bc67248098a622e0484b8845216a100c695871918be115455c894f172a16d441285bb0cde16023a6c5f107710f1e84a8b8080fb00040668d2300fa30b40e683b9998e0614651407d8002349c0d58407019a348c298805905d60b6403e802b08062e040ee88032142328c0c38bfd018e32c462140d79946061c06b43b79ca6339206bcbfd219a3392066c39327a200041c980cd0c8634c2066c71f0ad212ec258871b076d000620388010726016438f84bb0e3a12c438d815318e603342a185690a52003c73f80d700020ede30e80b30851000617582d90c3e191432181dd076e0ff466f8001189e0ee405f8c12876f19146678ce11956060c05f8c0481af1c7c38c863d0bd1033620380cd07fa0ffc06b8d350d7230c206bc0d7080e03341ff8c3c81af31cc20380cd07fa0ffc06b880100b217c43238d35186a07345e280c30d4615346248ced04de0edc42940d790020e4c25d84b119a234d461a8ac718790336639840710020e4c02c80cd19a2035c69a83c71882332c3188b7307ca02fc69f8c3118c62ac21e3ccd11a6a14d402c8ca719c2030c4048c3081af0334400839300b2035c1e38b7307ca031c67043c7819a035c4008cd1072612ec258862d1956061c60280c70851035e40080cd19a2101c1c9805918822f743d887ff100643ac40e874d087a18b465540cd90020f1c06686b90be230c45d68bdd182903361e3861f18e6101c02c80cd0c8e311c69a8ccb186200046228ca7030602fc60040018a6a014c21e80d710362064001884d212e43ac3d68001013e141410885c4988f31cc0668647078e30f61c984bb096210a45eecb7b17ba32540c780bf17d12f760c38185017e2fb25bdcc23030a307a066c3c70cb62dec5d680cd0186307c0c380c717b1033661e8c15030e03345ee4bad872612ec2588c4696f70e4c25d84b118622b1e0618428878f187c639840700b22dec66e8ac70cb60f1c69a8ca70a6a20268bc8b80878f101c4048c4f018e0f1a563c61f00b21c743238ccf199614d45c08bad0ffe1b9c64a90eb030e2b1c5f68cbb08b243344378cda99bb2dec203861f18e6200402c820f0cb62ac478f8c638dce01f417582d9041e077438e871b1a6a14d45c081b30ffe2afc65390eb158e1164354886f1a752ac603e82eb05b2083c0ee8393175a34d40d983e115612dee639863f16f52eb62ac853119b92dee40085f10a9232dc5bd818717592dee65b8cdf030a300402c818519d243340208d3916f6318a404c053101130fe6228c3f030a30f2668c71f0e324e32203c80107261c7c38c84071a02150c6868cd11a0934362038d0119fa0e4c38f84bb09621c6c686861f0c4618c46848cbf03ff15a430e81ff085134366398ce10b5a101c680854319fa200438f82eb0e3a0b640a985690a52003c0b68d0d184e0774200864512ad34362038d010a8632745e28cbf030602fc5fa4ce18726310625d93ec880f33f402c85591a1e310442988111092351465f8ce1080e34325e4c401087917c638f87190a92073c2f8440780b2101c8668d0517922522687cd0f1a9732fc6a2c1851939343e0638d0d97ea342e0c38c9c90a7014c4294cef8ad24f425c0c02b170133462f4863d27a133060658c3498e70e4c9e84c698b1e48721dfc54d077d2dee5bd8d00876f202c84b83b696f72bc43ff90eb0e9a329a1e3cc13030e32da1dbcd4b1a1e0edc634404180823c721dfc71d0e321a621dcccb70306337a02cc3b100b22dec7ac83c718e60efc1dc8cfc98e72ff41d98bf4878f01641d88b7b1eb20f1c5fc8cf9079234425bdc3b11e62200625d84a908261ae420840599002016425883c7097610a21e7c3cf078a0ed468843cf99f20eec67e43c787620f1c89f83ce878f0f1c5f083b116f63cc46804c3b97c22f9e6538bad8306332a041c4bb09522fbc041841696f70f1c1d883d516f51ba637386e919c22eb46854bab8b3e18842e24b7b9e6233f21e7c3c707622dea1e3cbab078e0f3c1d8913f17f92eae5f08bab18020ec489f4be182a6150c5c44bdb80823caa423ce71108d0ede1db8af0975b1c7438c8bac97931bbc6854bb38e3a1c6413893be976309c43504bad84e24f025d5c3c91a452e2638f871d06da4da25c2c71f09760bb425884a91a1a33e41b690f29703100c1bd4b7f8c8e32da5bdcf3117e914ce38f871d02a60dac2a7852886ef14cc22783fd06ed2d2e3be82b7045901d621b85b900e92d0e22785370d0d00061d983fd0a6a0e64000837a965b15a432185948af70c4c179823d067615ec3f84b2b85c6080a58ec5fd07392c6e2ef865695670bf42dd80748f571c6c8b0479b860e13448e3414b86524d72011c0230f361bf437c83b1029636cc1e18fff08c22c6a0a5cbe11ffe0eec80440238f361bf437c814b004636cc01c8cd087b33f0c0f48e5a80471be437e8b1b0f36) (ReplayFast.packedGroup 6 0xf141da8dc081af0f3406b4407829e054416743c7843642e21dfc0c507c50ee62c983e086cb0db41b784ef06c90ece240848912b50e4e249848112bd0dde304842686cb02c421441ffa7e63eca06bc36d06d60f4c1e1901c819b0bf42dd84c70e51030e7ac808f1a4901f61d9917925d9016684c84d1029100c6018837c807b1b1c235402580ae197c8ad91090d0d00060128001018a3102000c00107b644fa012c025000201f4061803d00b22f8461d8bef1a6901660008d1717de330c0c18c9e807b000402c803c8187000403e8025180a2fe45f78be117da0ddc60040838306326203ec00100b20004299803d00fa020c6658cbb1e4e049c62b4083800214cc01e807d0306329c64c8f27024e314a03ec39319de300201ec577000238dc01e83b880b3020c41a403d80ce0bac17682e126c2063c9eb40258002349441a84bb095216b40478416800301f40008be1004a2f9c0c3818f19290096061800117c201f401e8059019a3404012853507fa0dec401881d19d21c6438d843b087a13cc30f8d3f06b61e22066c07d1a1600f4061862d00fa200402c83fd030e32645d98cb3078e155406b8cae818700045f0807d1002030c2f88d35030e32aa061c0c300022f8403e93d51995030e0008be100fa063c0c18ca6800300040618d1500fa061c64f40c380fa000467c802500ce00f440080590e3e1c740a98543019a345c29a83fd06f6200c42780c3035607fc68c85690a520f8c4a241ff8c4645f2061c00119f200f40668d1707fa01f401280590a6a0dec3ff854306c61c7c38e815320ae39fc007852906ca346c1388ce280fb00f4400800102a601f42a18be119f2030c0668d1707fa4f4438f871d0ad214a44ab86431a3d03360008be1100233443248d1e8187000403e8be10186330c01e88010c3e18c46688d16818701f40008be117f241540d58cf90a8600f440080590e3e12ec258871b02a617c45e28d17185214d41fe8b811006213c061861f0c4607fc68c40c38e3e1c748be8d190ad219144ab852880fb000403e8bf901a2000468a8cc3030a327a03ec80100fa030c0668c050be20ee65f68377830a2fa2066c377077233041bb83bf0772054c38e871f06da35042b885290a9a350c22780cd0a6200f402c871b00561ec484b8845080e187c30e842503c63124655805103c1101e02c85810ab632aa1dcc36d10021c7c38e81530a9217c4294857107710efe1b6871f0e3a054c6828d090a9215c4294437790020ddc68285f11a950dde02c8555007a189c29880cd0b02211484b87b11002330435c85f116f503361b688010e3a054c37383bf0dde1bb46a18d4919a203342b991be818701f41b6803d1002016438f82eb0e3a0b840a98d351a021ae42a485f1186214a466583ff194e15c469b820503d62bb41d28af708f62bd203ec05900fa030c1bb8d01018a311406880cb199637f4618437786ee32740c280d1197d0dde01e83fd0c5a14b42d6836d1002016438f871d02a603441dc85710a5215342038c9519660ddc22786ef078e200c5c88b930a0a213c32d877d0b8a08745a744078ab6061466b83c786ee1bbc84b884512910ee6657818519a5035e659844f16fe2e42061c07d06da00f402c871f0e3a054c6008c0917ea18b42b883fd0a52153460686ef0186211c4a440c39802156c5f4407d807a016406b8c0117ea01f45f680c317b21ec4401881d0c462f22061c5f501864f9a03ec03d01ae2fd41fe86230bea16b440082eb05c2083c03e8655040a2bea06bc03d0c4617d42d6880100b20ee42968407041e19546a283fd100e142405f83c70a9a035c61b4509841e17d417582e104122bec0f78c3e880f00f440085090a9a034420340d781ae0dda203c6230bea16b465f865519ae0ff42034509877200dc01e86230bea16b41b6880100b21c7c38e81530a5205b41e381cd197e19541fe83a116e50f1e01b816d035614b401e800100b2054c1e38b85184e1ba42008be325c62eaa1e3c03702da06ac258836d02a612a438f84bb05da43cc2aa852d007a01641fe8bab10a2213485a88450f6225243768c38877300dc01e86230b3e16b402c8d010a6a0ff41dc8ccb0a1205b45e281ab078e30c2284c54d1a7200f468083fd0a6a0d8c311859f0bea16b44008059089e0ddc4a78b910ffe194428487910ac2329a284c44f0e322e5432f866f1a762e4c37d8ce8877334042fa8801041e19541dc854d1a72101e2278b90877301644008b73041e17d417090d3194e21740f58afa876f1c142c943658aa615a42b58d191a3a327c2cf865f029a1e4206bd0970dde21145f1407d83d62fa201ec001100234445f08d23007a1d34693403d99ca328c0008d1117c2348c03e8d2b0dde16b401e81ab19fa14c41b18059029a156c06b850f06ca34a42cf862117c6211442690971076170c5c0865f0ce230b46968d31039a1bec32a8bb686cb2f84691853100b20d944229097170230b40e68185198d0d962ad871f0e36160430f862f0c3a089c66340d797c2348c2ad814d0a620d8c1b680590e3e12ec38e82ed096212a40a990f3008214a46968c5f0ae2197c578905f1a5101f638e87190a9a2ec4672403d800234445f08d231002016401e8c2d019a349c03e83b71a5501f603e8ce4819b1c7c38c93c680fb1bbc67e840300fa33f438c844f1729))) (q (q (ReplayFast.packedGroup 6 0x49525d8c00f248505a60078168975b003c9c54bab801e4c525d1c00f27112e5600793a09723003c8494619801e1862308c00f0c212e26007919e970b003c9734b81801e465a5bfc00f21012dee0078c0e96e7003c97440bb801e02ea051c00f01451eae00787aa96b3003c5f54b1d801e49fa36ac00f0da92bee0078bf691e7003c4794af7801e46fa35fc00f0d7d2bd6007921095db003c9064ab9801e485a4a8c00f23650a5e0078296929f003c88340f5801e03d2294c00f0a51007e007801e929b13a43618752882300e41c543cf85ee4434393408388220f3c04144b7898e3a1a1e7c00118f2060464c4083810603442088bf108220f3c0bf8c98879f000463c4083879e10440008cbb15e2020c5f241af800206bc63a8c23036a333a1e7cab9129a104457682e10e360b9c25b82a70d4a1be423089510222253c71d8c410a8202541e7896f21da27f24a7c94d15da104425b82e705c20a9c23093d080fb01f466144b7897612c438c871b096e253c3c1864319a9253e4a79144896f016c25b806f129f051489a44b7929e016c25887190e3612dc8a2800b001a44d408d846b171216240a1878895db10444a682e105ce2bb4152894e95db03145764af182fa3262576c4b1096e11bc8238c40957b19242f5494f8df2253a55cc41119d1243630385748823243455c8410956343bc19e490d921a10440008abc921b104448680d115d91046486841119962ac42088001190605fc6534aed80022b1e63a818119292af65f2818117d12ae60c68001030e31c2558c0d11801257e63587f28953235c10888d4835f00040d784a9190d06be0d881af1869255e31f9334921b10442958001100f320c0be8ca68a5700040c5818518e114760c58048895306cc60d4411929a1c144ab84110c861662208c56d0e0a12ec25491850b3214648a184110c9e14746638ccf197e335c1fe83c5089e2dc228ec2eb05c208142b685970a56000425484bb230a1044486805d0b9602fc28e804902fa328a28ec0010a3a322c0be8cae8a3b000440381eb02fa14746438c7d07fa2bd2403ccab193a307c1e28806921b0bac1708205156224344af83cd078a2ff24afc95f000231c428e81eb15dd2436000890d19152ac664e818317e901f664a8cc7199e01f465f495f82fa06245f4495b8002325463a817f17d9255e4a687050e321c6c9e8864306ba1e124a8c71d0e3615ac36d494f8e3a1c6c956494d800232444a68cdf01a2304c0bf8cb6929b0004648817d196d1a16007832b0342090c7a09075025e0b5c342801f2616080a4a4c2e305aa09e20ddc15b0375251e007808923b525165ac8b5a924f002c89942098342089c104491b89ca1d4a486ccd303123022455c3231155242615890ba91eb0c7c58e43b986520ee2472ce5527563fb246fc325044a2172282c0fd0a09234e3b190c491831dd462848ab85623af2429c32118f51d56946817f031a3e9a1b2d17306ca062c0be8f828ac31df42c7870e8ab70ca43aa45538166081a1dfc58f0cb1003e007855286db06d40d78fd686d737340bf8fa2801f003c1b6842b06d60efa28ec00118fa113c64643b385d614721c9c04927b24fd21bbc18902fa062c6c8400f801e156c460436f9e0e3c6c0c18d7a86cb3dbc0c08fb8801f0d941d9856112a2003c1bb85f5073a0c8418f814311550d962b08951001e0ddc26b885309ed003e1b2856106de0e4c007894487270ecc1b7860d06ee135c2fa836d0866237c52291e311221ef409c8137012a03dc947894686df0ecc1b78c69092623921b7c37709ae0ecc2fa836d06de478c19088910f7a04e404a842909ce31a41c9437787660ddc4694853876617d4416906510a51bb617f86ec91b306c46ff48cd9e5a3d8c0c28f1891330c6c1ce456186de0dac2b0841107660ddc46985f506da0d944208899113b02548b5456186ca0ecc2ef85ad0ac20ddc2fa889c9157183446c489d91a6233444e8899098e0bf43ebc7d723c5214e3a28315063e18344864851819223d240dc3131295148e04790b28a3b00040ec4515860e47121dcc3030ec60d821d9c3b30a3a14541b6836b07720ecc007894d0ab6124c46043b38ab62304291851d103618742ad88c106da0dbc059842909ce0eca40dc3651035213e17b90d4909b0bcc944481b90363d6a404c2ff1011206e44c8769162e48e442683191035213626c84ed02961a943b4832904160db41b7884d0f721f94214884f0902249c949891a909f0bfc15b80c906c1213686e8c7b124d211e9c987f2908b1d7492448438672052241dc3350415206e18e890890333dac7f7817d1f5d202615b836086ef0db41b784ed06ed0aae08b82aa90030c242ee87348f6b0c248c1456189a615823c8c76300111d363bc85dd23d51bb615888428dd30bdc92046ad87fe3bba351c693060e09f2337c6751d0d0a4611e86ad052118867948f15030636122f8c2f72511171612182b10b870c8c15245a98ed20d822cfc32f0b5115861b7836b23f5156e271800f06da0dbc1b58429018a0f8c455455789a213943b084fc8aa7003c455446d89c211b229ac32521ed14ce7e883cb1f89035e268801789c213f2007c0d70762005c007806e8a630f0c1eb83cd203d14b627484be8a130ed41e08db88a0b136418c87b481af035c1b6836b087a36d41dd8db6887b) (ReplayFast.packedGroup 6 0xc9e26c82a785fa01d2028c05106460a9c19382d1056e04fc29543278a560144192832306520c9c00a801d0952240c47389130422045435444a98a4e014419483230a3e1b742958325064e005400e81150d3612a40a987390d5603f4768817d1db91ce647f821112211a6e34d86ab11c62444354c17301fa3b5234dcf7b1dce05cc07e88d68c43054c48886ab1f1205f479d452b854e014419188ed06460c9448382d102ae054c108852b056e09ec1b286ff1f8514ae1918325120e0844168815702a61884295834704f518860a98f2d06923c6a295c3231252149c194851f0dba0c94483821112560c9c00a801d02a614ac0c0834f1b123f0c7f88fe50d52450c08a892507ba11c2295cf7d06923dba258c5f511ca07bc0f58e4e854f0144192832306520c9c186889b119e228444a88a3113e08f40948715272e1edc948405180a20a9c0a98cb7192205f466f42a786ba01440a98cbb15e231e203ec51f0a2e165c38c852502a631d44ad8cdf22d20f7455e807c8367054c0d98ac7199506ce0a9852b100d05ae153890111fa16e4478405182aa055c028830305de06cc0b5435182a62062028c051113506c63a2862309ed01460d8805103650a9e15389630b7a2562153c5c10b7625520d9c155002a055c64282ee80a30d5c0d880510196054c0d988d91c2206ce0a981b503663cb20d8c051123e247417f8351054e12c40aa8c3b036203044908203120a08447e144b18a2e149c34d815309621882153c35105fe0a9c49088ea854f0bfc0aa8015003a30ec0d880c10286248410182a7122a236c48281150e7130ee0a981b506dd06c60a98c3b03620dba61dc1531c02353c0bf8df2986b361c0c18f18923b05540ab891c923f05540ab8357123b0bbc0b5c15302d501460108051210d18863108c351ef205fc6d048cd82a623320f0c1531eba3e940be8fde80a30bfc006801502a60d441ab8365123a30ec06280cb00de0ec41ef801d001a03ac48f8153009238e478d8e831e0e37d479781e900a2009c22881e098770bfc1a88357123a24861a8892098730dbc560cd9902fe3dba490c15306de247e0ad889a923b054c4758143028e247448f8d8902a60d94006801500de2b0424989209583236c2928517002a0074153858f122a04542f580fd1de1247e0a9836502aa084410f8905123e080c10280c50c7a2b0261bc15502ae0c049e4939d05dd179e2f38309279130d60c4817d1b2930c600a801d02ae045c983811a985b055c43548df919216ec44d4375886a0dd481345c389c6237a153c015003a055c19182a70b852d2e8fe88b695af182463f45c382ae170a558c767107523ce189831511cd237e3bd84fc8d4308f48d1469982ae0cb408886cb055d199e18a843d8a6239221a5c34b04ab0954459434b828e051445981e506961d9c3bd88a1114a225446488cf118639241798313099619fc96993390e76086c43d88a31136199c44f434b8a2e149c0f286a1003a003407588a1119219fc761425581d222820f2c77317ed04fe28488a1003a003428480eb087a1a6409f88a503ca33dc84341e5847a005400e8153061a0c9c1928329022a225444f88cf025203f494887151cf23b5c76487b704aa0d2c16781e51dc104fe34c801d001a1424075843d02aa00540ab8cf705de04fc46783350666045444a889f0e7303f40b98ed6827f0bcc99c8895061e0bcc11e8331066a04fc44f88cf0e2a22cc0748c591d1a38b40f881e915611a6611e88b3234623243b98489117916ae0a98f348a6322143d18602887b003400e850901d614c4450801d002a04ac21e811502a6325c63b8c6d18b60a2c12b8cf319e21bcc67a4531914610f616f812b002a00740ab843c8a13003400e815702a64aca25ec7f109324382259c78b213112c647f88eb0cee240221ec2a5054f4eb415342d58b9210f439c84a3095e426416a85aa887b0b4416e9099094e16aa175c6d30ea50b96305875a84f31bac80941af80be018c420403b864a0bfc0d0803b035e0b9425984bd05ae09e447982eb15ad06be19281af034230b20d7c2ff0342075c19281af1c52152490f90870c32237a01dc1a1035e0bfc192803b247a0b5c17742eb80c2080a173c531087a14246da403b864a06bc01d907501d906be19282ff06c2051c25882e7000209ec38f82eb0e3a1c6434c8b4b035e0ecc59d81d6835f0b9c000827b0e3e0bac38c9325185206bc616c0c1040530a64c68489132112c6173800104f612ec25887190e361a548e48782984f139c1cf869c9847331409b4c1f8e26132c3cb4c1b8bea0e7260ac5c11801304e947842b01ee17d492b4c0f842621ca606c53f213903d607a875698131124084846e88d31b4c36685288097186c234804a980b138c23784a509f9300617b91a897fb0e7c9f84bf98d861a2c5f88752880b0dd4202475389d21d4a5fbc4d122812fd627284d10eae03d439c4bf18c2a183c294491991ee056c48c4bef8e6e128c2558757210e2bea5f6c86d10d12fae184939109aa42642e8852881eb15bc84c85a301e92fa63628cc897cf068442e82d103b100c629d845100612f962d185710a512f8e689804897c3163c3834bdd85ee088c9ac4bd989be0c8483490651a661d1404a85f51e912f5e27683f50c1e10b2007c00f17ad2f2600792ca978b003c9144bb3801e)) (q (ReplayFast.packedGroup 6 0x6d46eb4c3d809237fc2008f668c97054c326864b0eab1d549468f19030e3d8a61dc4e1123d30de0aa8333258d0a86150840a9843054c9468d971abe19140f98dd89263122449844bd81fa12f2604c3051bed2fd607b93089583131c600492da0d241949a091ab19cd0dbe0a9836f125a2b025f6c6590b46196a5f4c77b002d2f863b98de89793058c5d94005809e01c40024ba3849247ba5c8c16f20aa150c0a990470ada0f742ca8597259a23825c0c53f0e063b2a5acc3fd25da188c7a640418a9e01025a5c32d210d2cee13886b6963b002c003811a8bff15a42a185fe897b0c4c4a584bd0e752c6e096895105ad2bc626b938495af38dc20a4ac7975632e255ec32b21ed140e1cf850286db0db4705490185662402496c20f12591d3e257874e92c71dec1df49598ef62f824aac2f32481245616d8b2a922708d458d48a1842a22821a7c235069d0b563af82d4922318f4846490989d63022172c33305c9241e191890882f314ec0bc43b38ece2fa20b7c54302dd0b6616c83b284a70be412949058656080a147c317051d240e38a924a92030cac5c848fd89ce2e02143c715050d23ae9d493ea91c32dfc5e448d3839e4f2a464c317231d231617c9394915b08846a348a3865e2e8a130c00104c1228617e9246913f0acc58e4269800209a243fc2b510fd22563b28b588d3713a423487568c4313a4181832901e916ae125866a81eb1d8c07a88d28a6b0ca43b4820a8a131d845fa44b1861223821a7c08f24ed04fe47585250a3e05540ab8153041e14d444f83012792075c2d68021112a14242ee88f70c3a0d1c191834f027e030410784b11ce607a47d6413f8602083c9e485ad0042225428f85271226241c09f86dd0c41142634d8301041e4f242d68021112a05540a981d712b6142445086ed0562192406585aa914323140a18900912b05540ab871b06520bba284c301056e142234dc8c9041e05540a9830103ae4f242d688a105f6256c04788ad099a1ca443d9069112a23140a3869a912b0c043be834b26ee050c45e88a3122a225244fc8eb041e227c9e4830911db0b24452489f8a6a23ac45288ed12aa227a47bc719271d23b62ee82c88a6b23dc475815502a6083c452830111da14d247bc8eb03c605540ab820f24260b2438c8309279216b401082ef06662562479c33305dd23b606081d691d7083c02888ef0446085c47e88e924260b8246ac91119f522760aa889c85c3014447784a911e6240c46a815505c223fc482832b113b081410185f511390b864b188f709be055c4759339184623b407b86cb05c1258e475924092bb34cc0f791e292b7149428b815502a6075c59d93c892b3227c44a88cf065602cc451929f040d255610d88c2919b23344aa8f7d03023f924aac17d03163e9a1dbc51f0a2e0eda496c15312570dbc0be81891b1523c661b805091c717d42bc47fb84361fea12ec23d04b923862ee93c88e9f12d420e846a88df054c96e434d873e2fb219bc2c1057e0c1c88042e186560aba16fc79b06950aae168815502a6454c292851f03fa03242bc842b11c616b4113834d061a0b8416f82d1041e145c0aa815301a20cdc197874f0556164c3c58f3509c60a6c895846f05861fc4834906511c2225446791e5113d1fee26f87fb1e950aae1a6822711c6149428f81fd019210ac06883370a2e005400e88f10a32165437c839f055524a62fe925691e30d340a98f3505660d2c0a448e191c231ec4ae474f921624ec46e894109be17f47a5888f11221e843de86350afe24b41cf88f0866f149428b83370e9e10b41f885e90eba249628f85170b26054c48bc2bf1e69238e2d680c9044e149428f81fd069a0cb419a84ef028a10b41f8889f11c624ec4918941127224bc21b81730bfa3e72471c8c3119e22b445e843718ca135c45e48dba3d2478a33ec2c9122d19ce33e86730a1922de3b3820a91371d9c56b4585828a045a164c585119e0c541644585913622dc49288e30b0a228a164c2c911b6231221ec4e50879249616488c5112a0c4c46d489b91920bdc44d9241112924863b58c4c9137051444d491d89ca47e244dc2c9118a1a6e24988bc8b0b0b24462830f11b50b2646482c91186161449088bc8b870ce441345858b0a133c2e1458586960bdc0aa8153115a13340a288950d36233c48e889f0b0a20ac443889b0b5a08d4830491d845e22cc488c7f111bf41a4832891091670bdc67d469ba4822d2a164c8c905920d2c11182c30fe621f434d88df110e132c459469b85ee088c16187f310fa435445687f120ca41a40aa8153060a023c28481d703be0acc11385ad1146227c44384991e964374467869b11290b2646482f702a622f4164820f0436247444f9213112a0c4c26c8075115a023c40381da8593232449288a1059222ca492c8c9117a131c17b815502a60b0c3f9887d21aa221c45685ad11be023c18281de92431224459491f8ef6320248ec21d113510f63b58c80859310f416491a2922b136486e469b82561a6a488cd332652478a482c8ed11aa312c4814901912a228c62588ce91e331ec49a48eb85ea226a473c0b11911238e19681570222439246dc8b3183a232246cc1f303de3dca46bc4d70e89206638a81970bfa492a403c5ad1ebd1ce626886a98eee450234dc71b066a421a295c48d126112a619981551841) (q (ReplayFast.packedGroup 6 0x14401682ad855a05221a3c015001a01bc0128051005a0afc37d85250a3e007430e876702920314205811b869a046a170c051005a229216fc051005a248c01282bf0e0a004400a801d02a6045446e80fd1d8e3b540c08ee482bf014401682de80a30094008815306ca0b84321805102be04fc16fc38f043e24ea028c0250022054c1b282e10c860b7c02887750602256a170c2e1068e057e008815306ca009416f86ff06d6003400a836f1e363dbc7e0806f07be0f740af83b11f660d445ef805722aa456a170c011040e03141b742df86d600440a98365004a147c28b8015003a164c2cb83490c92190c616932117ce0c94198811505c20dbc16f821d07ba11c4325436b8022054c1b280250a3e145c29386f90b26190c1a484a926420cac36e434985be0d1e008813f01e206ac02842df80220dbc0a983650a3e145c2cb83df076200942c986430c923c6c7dd8fb71f7a2d647d942a18b1e4652078c38f01e100b601280110a3e0144180802d279214640d940f38022054c7948f7903023f8a016c02500220d2447840258962004428f851706d603cc008800d003a0e3c7e18025005903ce1cd851f0962145c00888cd0b260b7c1a380f3018a24ec29282a10292484c485861d04322392079c0f3002212c428f851706d7164c46640f389620d1c49d839b0022054c16f80f311de087c6c4434787361c64008836b11e20d1c065836e81e70e6c258801102a6179c079839289632194008839b09620144343852b12792196006801d071e03b4016468780221a1c006801500de163c466483f8022054c7ea804903023dca343c01102a63624343817d0312365a343c153186911be00881531d023a2c0c08e9887370044476805103560dac09f846e871f087409f40f19216084409f4025804a03c21a8c0111f69009613982510dce004400a81531e5a3df44668d8900460d4429c8dfb07be0f747f883b11f9a3f4c22780248063048c0938d6e805b0044006801502a63a6c79688cd1f86362401680310dce1c0c37e83511fe2095c22985390cbe1a1c43290b500de0ec41ef91471f9900c600881531b123f0c4668f7d1e5a147c28b8015003a165c8b483b107ba3f347e9803100ae159c3ff90eb071e0e6c8ad8ee908b246247f847938d8645b2325c93d090624d22f4c2f3267107160e28c4c86d700440aa81530f2601421aacd8306aa3e940bf8dce86ab06340c08d9285e34374835905c855b0b7c16442a1802a0074150814885570c1c160416b9c36402420090168023034400840f3927624e421b892e8023032400880f306be05ac11c82ab06620cac0a489250ee623b2155c01101e60d7c0b58239186e17a40aa820d0bea0aac65c81450f121e2c38c8355210e0bc418382b919120ab445e8af1119d0aae28f851702a6052445282c90e320b7c8438593060e0b0479a416b86d6054c0798f3500220aac0aa81570bd223dc1af816b0a3e145c29387890e36003c0a482b919120b244a2416b844e004407982ab019e0d7c2f485250a3e138c0b591871e2618740e8910e86d7089c00880f30556033c1af85250a3e145c2c9870506aa0d4c0a484e302d61d9c1b545e982a632941db8c6e855b0ab449c43558a3e145c0a98f350b2a1be41a68c3082d705540ab815302d6329447b88ec82d7149428b815502ae054c1db8c6f11ee17a40ef830506960b02079c0cf019203cc06880111e2e0d540b5822704620524292851f09de31841b5c61d230d03ce00885250a2e03cc2f4816b044e08c4008851f0a2e192c2c980d106aa03241b547379f163cf40bf8db286d70b7c292851f001a00740a480ed18c20dac30e82551ea61452325c15301a21d52079c16b02a605540ef830501a2003400e80f286ab147c28b81530eaa008c2c9416b81a20044292851f0a2e054c3aa85930b2a1b9c1d8816b0e42192c67584d3121e246478c8f3d00461c0c7b68f6b0e6e197c2b28355107e033c06482391e8e37fc72381e31c8601c465e8f4e9233243c0b5851f0022145c0a987550b2614943258ceb09a6145439086e70b2a05fc7c580230e063ec47d7865f107e03247ca8c271c86246422d8f98921f05ac28f80110a2e054c3aa85930a4a192c67584d30a2a16546c380231bb6033c06490a7184e390c48c845b1b8d192e0b585170022147c0a987550b26003400e8c5101e703cc12a836b82a635ac749817f1d1105ae28b801102a61d5429285eb06d605ac06480cf16523ccc721884086d7054c00dcfab1ece05fc6eb4011819e006c00880c902a6034432587551e6619147a9401b803608d4006809300220324117800d02a6034432587550c8a0dac2154011846e00443bb88ec871b0c2c843401180220cde11b81488023032411b823502a604ac19b80d1028a0e34323864f27ce3cd4008830b16960ae2008c011117923a63c39337057d0e36068864b019e13bc064822f001a054c3aa86450856461c1b5cc43071a0dac0a98e471e3230f40f9890e86d703440a987550c8a310c32580cf046a08bc1b58c49184230fc4744c4982fe0f4c7d58b591f290cde0648517001a0074293815301a2192c19b87550c8a3d4c2269099060e03ac34f8255188f1c0c754433781a21c6411b815502a6193c3b883371e6931162668c009887054c7d68f6902fe3762620c2fd105617048bb4c3f9aa6) (ReplayFast.packedGroup 6 0x13b40a948b5a7364372457c75d09aa054e3ab86bb02a5093e18a821b049d06c610d81b1078d22a615b803a914f30641a848a5a14a182435d8c19010a0b7c2c4865091471a4c3ba8ad4913f0ebc44ec01306e1225e3db888b19ce4d0435280f71155225611988658efa4dda41ec2f7043620f242ec0f71d7921662a0836e8c0b183c1cd458b8b16196a256c5d5155d092e36291d5095a092c08e90c10c0a180401692850029092e1259170907f1b1c35e80149067111c91a47f98c020b523f7c5e30e790b9636b82e48f7f16e410d8c008ea30e7c1f892b68e8713b43a8436386c61d0c45f47978892028a3a2c4eb00a20502298c531110d1d0e24488b4837f06fc839452b873e1d143a185f50d4a14aa3bfd3a307c20e040aa476f884611d220ec6d710aa107423a47518eae1d6c304878c8e0320ac10990708dbb18144a646d589da03d2149c17305251afe0918d6686c722d41b1848b11510d8e1b18145112d1a6e1218b5e89430e7c9f8922b251e111c2248643255e05541c280a286cf0fdc1f083e7007201421b1c3630aae0d9c4684369844e2af21b3c36309a245041b187730d3222e424188c686c70d8c45c847b11690d8e1b188cb0e26138427e84a509820e7c9f880f706d20c8426f836686d30d8c46884e109fa0e7c42084a510d2129c95c860f0ea203141cd926f0a820f9a1b3c12906d20d9c25087bf026d1a6626f86878642192e3258685812a04e487687bd0d4a2244968839f0a57463495c436391961a641b184df11a10d8e34c86850efe14ac09488c706c622d2342c6990d0a1a1c26588b48d0f1c4c094836906ce1fac3f888b28d0b250c094836906ce1a1c190888b0f6e339c09b8c7b0d4a03dc81e89368a5704a41b48367024614ac34d87b7183e24cc17b867d8626308a295c12306721dfc33e88c70e2604a49a0925725ea1edc2fa852b0d0a133425888ae8d374d0409b831312851a663b3873f0cfa0c4c4638c1d11691a1e60f893288af1b0c43443638e260d8c1b48367099619d422b4685873e22e233ec8a70ede2342325c39f18251886272876709f918662b6842a8c23088c16145eb8e5213342658b968bcf41a4832895c8a570d9c1b487968a5318e442c91e28a4f0184425452589a21cf21b6ce2306d9121e02e83dd1bf5117e27b84d709b22a4c2438a7e81eb0ca418184d301e9116e22f845b1dd906c63fc87ef0fe2419418a84d7098e06c4560451f8666089c42e4519815e081a28bc767123514262dc8c448963138c74244a9936e03a44f8425784ae3c8a237c66b094a12d420b883488d315ac37c8590801b003458d40f5801a03d21dbc00d0c410e6e006869a871f0034563438d801a2f921b7c00d17e10dae006846886a300345f5434b801a2fe21a4c00d0a110d1e006868485c300344a342df801a2382164c00d178905a60068168855b00345d642ab801a2eaa14bc00d11450a160068b9484db00344804255801a18620f0c00d0c2106ce0068b8882bf00345c24157801a23f20aac00d16fd054e0068b7a827f00345b940bb801a02ea051c00d0145046e006889481e7003444f40f1801a1b52075c00d15f502160068af680fb003435f4051801a2bd2016c00d15d900960068ab8803f00344a8401d801a0a5a00ac00d0a51004600f800d81e2046c028802d004a004428f815502a600341db85190e0a190c160906100fa00540a49101060e02c44744015801a014401283b70eee0052006c085004a00343bb8051002b00b4476400d80220144016808501d60b0408d815501e603c400a81531af220fc292851f018a032c08f8df7120a187400681e1027e230a006c051005a009407582c102aa046c0088015023e37dc3c2800d003a055c0a9872d195104fe07880110c4618b47f040f380a200b407582c101e2149428b8305060e0b242f588ef127624fc2dd81e081d7046c02882b30695021600a800d02a603c40088d790366046c028802d003a0214065811f02920cb484380f3056603ac12a846e81e70144016802505561e32042c051005a009409f815f01e21c04079877102360acc0a980111af2003400e80c50cfa03ac0a4846f0d32095c042415f80a200b4160815301e200446bc80cb02be149428b85270a3e23e424988fe82bf00440aa815320fd04fe0a980f1002235e4028802d027e03140a4815301e200446bc801500a206cc01682c10196187c006806f0762046c142802502aa4404644826d060e0214079878711d21cfc3a4863f03c206d470688331c1d04fe01287710236014415981ab02a603c40088d79036600b400a80cb023e04fc196838c827f0144016814881e3046c028802d00220e3c078813f065612a49098941113a237208dc051005a0afc012815f0ef6046c1c789311271046e028802d057e00940af877b0df61c14008800d002a00740a98d7900de031415682d10292046c1a942ad82a60094028802d057e003438082b9003a055c654415f801a054c0128051005a0afc38082b9003a055c0af82d119510786008815303c23c940c08f7682bf04fc028802d057e057c15682de82bf0094028802d057e1c1400882e103661bec15c812b22da421c18381450f1104fe0af813e85c30094028802d057e1c140088153068e04fc1704347804a014401682bf0e0a00440a9815f05c335e417083472426)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d42ba80b108fe2b648b78c57146907be61b89fa816b15d4058847f15b21e4c0f782f709260e1462b8a33046a24dc05a8b7c870b2b640588c89070a135c27b88370f46313a1c2c38509122eea1c2c31104362b042dc8ad083df1e4c23f8ad90aea02c41c5823503de2b6405883851782315c17989c483df13cc3c38e6d1fba07bc9e98a3487171e4c23f8ad9145a23d45e0438581624b341c2842b24b20ea44304385a59a08d4303838502aa248c0428589071602d432d479388fe15d40588c3f09262e4c41d87930bea47f45db883d0922122461b8b70976f47f45ca4b9389e6130c3c690790bea12245db883d172530fe2448a14977b0a042d6908a96ab12242498bbc8aeb267c2ba80b108fe2d544f6831f073a17d492c8a7a90c3152c4914575978602c441d91fd186e29ea261cc4d0c1202d4650447f98b630fc2618c430162322423f89b109ae268c2628575130213dc17a88608aeb02c4644899d0aea26ac68188370f46088c82e4c439886316e2618c3f25c2485426b84f7106e1e8c6224c57a7a6435c0f581ef1c95314e2498994987f2abc61ac4890926284a5efc06d17bd130e4cf84c318a602c46448c3513be27244f68987136a131418b871509ae065c17c823d187e2f0c27b8771105a34bc3f44c358162314c4ef84c5187e2f0c3b88c348987314c5e184c30aeb1dc42ba44c3898630fa629caaf1785246618b8918989f313c51685f113a9313e10d83c720ba2762624c9af0be22672622c2170585310e24989ac987f279c47a89ec987b0c1c34b8734981f0bd4607470185ee1c0261bc39f175930d662892cd0a2a17545cbc1551ea502d61cf80b1016a4afc57b4ad189122e5a567cacf0b722b42618d2cd0d2a00525a5d12507192a868b78b4b15412b562c78ad524f130b60f58fa2806700dc01a8949006504d604a80f70269146e28d8048984700e41c84bc58d962f125b9c39f06fe2dca52dc01511f2296a207cf59081e07625b9c39f09ce4964420886d16e50e6e300839a8c5f18bc8244c218cb2195c215853d073e0ea42cb42998da21b6414c4bf98b4615a431e861c8a37146c5fc4c138a8a0a0216cc2d9060245fc1b0439b86520e6a605c49309122e4a5fccf7303023f52302c3290c092b6e86e8ada97e301ec5e481de96b3482439a429985322d62296c71b0a5924ee1a981090e8a0fdc49d4beb8a7a4d325f3c2e301c6253a42ac4e910a92f961f383e30a8243c25efc39f09ce0f9c93792bb229d166e289859a978b1b5c3c14bbf935a26bc414899a9747139c42a86d7125e0dba1d3c447177d01961d38064883b139c420842b085221b423a841d0db22dca420c39f1081042e0858ba2975b139c2158429231a0fd45d64bbf8da216aa5d6c56f22092eae238844722212e562448a1097133df47f281811e5900f625284a300792e0e1f08b8907cd16be2d78b9502fe2e0a5cacf87089e3dfa5c4c0391ec92e168078db3030e3e2a561cac31b652dde2448b768c534464312903f0c524112312c6250c5e410206dc12d01b52dfe85681da96fb139c2c7839f0cb2196c9d1860701092dee6ce8d8f030a37225b9c5a70c392506252894122f611aa5afc1dd0a92075a25dc4bb2572020a57fc4c7098a2bfa5acd24f00292d2e17d89ea966f0f5c1e58db6870b181c0aa8923070a152a175c61505d52c6e21b88f495f71a4c98986a295ef0f8401c83e68f5713a42e885e30f560dac8634af58d2a16243884af1a26a438a576c8f918a12b566bf80b491d715cc2b583e68a970e242a588ea958f0e7c9154abd8c2a0dbc2f291ca85cb13a41724ab98eca20ea557c75d107515d626a88010d160b7c0aa86c70b060ea42ba477f85ee28d2250c4e7073e163c3bf8750816b0e7c27384a100a202d49ef4a97a0d24194699925d23c529ae2448a6a952704b498647ef86121a443f74a8787ce0f8c2a0839094b706940ee48f38e3606844794859873e4ae4937885907cd25766d48f8103063eda4add16d0c8e31824a8c6092105251e26c8c0a883b13a420e49438f560812089c1130216004234dc2b30d3525062528e448d930b8c36442af84860aba2f2c5e50ba6005249fc2430db2003a133c26711ed1bce37986fb04f924f600092a89277043c028894f00f524e62c3858d002924de248848916f924d677a81251b6524ce0d281de9263111c335492f888e21a2492c49309122efa491c08505be16249f4428f8d560a3a48cc23d121f05cc14642c7858e07da485c60b1d991a2635288b482bf0fc4331815e85ab182c16a91f70946301c36086bb0d1200b4942490189aa03aa344c0eb0d11229e3ae88a691ff1aec0f048fd81c24c0a1b8c66501c20dc247cc5e30ba20052452c76b114923c63b691f687df0fbc41248ef8f322092476c1c103960bba474c3a300212396265888691c31c7485e48c7862a0c4c543489d8626231a1b1c89d21b100161b180048ce70d8c339479d86c61e723c7c3630f1d20961b188248a1b0d8c286481586c620523ccc3630f311e561b187948d6b0d8c35a48dd9e2646bc859489586022252468c4cf0c41233e197876b24c5126e17b831106761fcc389873b0b76065c54b849b04a522a611288a8919b0bec03a48cb89122832463c30f14b5230e07e8b36917f15f431d48bd8f6e1ee416787e5273d22e6184834882a7) (ReplayFast.packedGroup 6 0xadc9668693060608c457688090d8e0b6c3848afb0ada11d21b3c68f026f055432b413582b63a0201ec03d016b12244ff403d88e202d409b8575026e02d411b839d035604d4219803d02860d9c3be868715e629143024367835623640df887d09260d9a09bc0b5046e0e740d58135086600f41df8f61026e1df434389fc826f3d8422f8143105621ec834869112fe136418e813702711a462498b8c877f02d411b839d035604d4219803d063e050c1df877d0c0a27ec343c39f0b1e436c5f692f28c0b135c415887b10fa41940df852b14d50efe0a1831f077e09a626b882b10f621f483281bf0a5609a22bacf6113610e761ce847189ea04d21cec0b5026a0e7405a8237026a07b621981ed091226320f6c77d16fa07b222fcf6114690efe1dc849317150ee626b845e873b0e747b08924873b050c24984d70e7e10cc30289f886cf2c3c4158a9a826b0d9c09a88d901690d9e05a839d0a6a04d41b38143098a0ee427b84d712fd0ee6416906512fe135c18f852a873b04d41df80b4826b04d405a85350772131426c84f7105a41a41ce803d0d0e0ad419184c509b213dc41689370486418c4d841358772131426c84f7105a41a41ce83670d2213142ba86d7216e0e7c61b813508e115d626284d909ee20b483489471a6615d49a0429d873e0a72343c4d921ba26721dcc68706cd0e761b3803d016a0ee41ce88d8877302d401e8367073a08dc26289690a6a1df41dc8143124525a605a803d06ce0e741dfc14315d10e7611b84c509b213dc41690650d0e0e7429a877d077e17d48f189b0873b1a1c1ce8f61128f124c588439d8d0e131426c84f7105a41a41ce869189b2124c56d439d905a419467386a520d24d0407b88ab07391a1e26284d909ee20b4834831d128e04de09b809501ee4cb21b3c687016a0d9c46c4687816a2de41b3853513620d9c34884c509b213dc343882c8d23131426c84f7105a419467386a520d24d0407b80b5007a2de41b38691115624de26c89ab135e23344cd46918d2223660a189668d2314d426284d909ee20b4417906910fa1a44589882b21ba2a7444a8adc8d2313143be823709b213dc416841d0d0f41a4948899c883b0c8c15a937705a6418a1b3c0b516f214d4262841d098a24dc47a8366883b14d43be8237083a1a1c0a1849114e11a1e3be82370771107649b84d9083a13da254c5d923950af611b8301057a4b6220ec82d0bce3f721cec82f10fa2efa134c493092229ba0f5c26911b239440f58e4a87170bec4b440778b7216f4520403d816a00f434387790d2201dc219823707161de4181869318a24a0440482b705b64bfa1c5c4a901de3a4c74d817d030a060c7448ebb02de35aa03bc4c500ee00f405a8937083a0c7c1ce86870ef208dc1c5483b8d160052348c03d16f11a1e01e8077098a0d9c49b8b1b083b1244348436789222dda063c433086e124c5c3403d86ce031c05a83670eea0e7c03b803d0ffa03bc20e84f5886e2e5220eceb9018a049c6e6436780ee10741b384f50c0b249422fc68715d110761cf8077098a0d9c22f892515d20a7441643b9863e306c1dc429da0ca41a4273829d2682339c25a8bf487730e2c82542699fb23e740f48e6880ef02d429a8b79016a1d8c1db88410c0a029c05680c909d21d8c86285350be60ca420e8077076e12ac18183b9018a030415e8719187a09a45d88263279d10763b1823125ae0af41dc4367828602d62798149016a294c1b3841d092227ba05acf5b083a02d452480b5083a02c43fe8a49073e21b422b883a883b0fe420e493da2962d2a1cdc76d0735189631886248c0b18148ec427584ea24f2480c75d12011b2618286c891470adc45148af89da22ba37ac77b25dd0b563ae82d48dbb1d9436e424b8ebe092a256c7790959089637a8c0c8077089401d45c78eba2fba1a3c305068d142e2e3850a86971d741a54579812a15e46834a7f8612177439e4a53883a302a524c9ef08722812430c3110626291a348c48915dd107620e80b5086607b220ec691083a218422487931492136432592e094931e4c49184d70a56224c3d18489188a2922491c48914fd031e1cf858f07c22bdc1c88547170649e43b8844d0cb6031c420486186ce20f436180b1069920f605887fda4b22dcc2b7834c8f270c4418a831314a51a467ad80b508661ff434880b5086e10cc4fb80b1191249643c9883b866a0e7c27380b10852102c1fb8bdf00a11e4e951834c8e9f0c3c4ea4691873e139c058925908524a3c1fb805100da0f8c1f3803f0c8a034a23fc2f7141106fe44587b719ce478c9a08d330d4a17d407b8095037d10764ef80b5083a10cc4ee441d89e610740a4444989ce0e7c9d186c308ae40f48c6834d08924ae402f860f12722bdc0538010883b2f0c05a836708fe107441d4367873e163c93c836715aa0f840638c230a8e196a303c43713cd0d9e275839f0b1e10a41b3932c807b314428a803d225a420a2bac0f7012a0dfa23fc47f09122d3a23fc4eb086610dc5a380b1073e2dcc92c84290ade1d3a20ec0b1186d0d2e348834a86ff0e7c1bf841c871730b47ee40b5816a3d6a1c2c74925ae0daa05ac5750162322405a847f15fe0e146248c5513610e1605889af098632244d182f71892211c4d540b58aea02d43c9838501620bdc2638c5713321c0450543858f26)) (q (ReplayFast.packedGroup 6 0x12761cf806d069a008c1f34471a0de122c352834d13e9101617a8a2912ee4ce44e94359886a1012106c7f1093a4b52002c005065a0b2402583f90e320d640578c89041a0c1c12186930566146439e8afb09460502106c2210b7a0bd451489bf14320c549d384db270a1fcc2fa87d102b645940ca820c86b30bd40ddc9a91452093c26d899a800b0b2402581fb000a090c1598a2912ee1ccc4a5832b267d00160fd82210b7a0bd44bb894b117628a44df87f309be17dc3e887dd0cfa290c07c82cd0376039c00242c98096210c5578a1908f6283a025ca231322252417a85bd0442012c9b8833d0fee1e84512835926e20cf43f8906513a628a44fa86ab23a220ec3a089a910662862025ca250b8625244bb82210b7a0bd402587f30fee1f743d0835913ea274c23889bf120202c45eb833506a613c41cf9311108210a430a81b305920fdc29e854700a201b41f2447188e2283a4cdc8e7143125262e18949144925a64738900929324044738976928f09ec41a82171f663eec1fe8fb6928720043458136926f137c9c24923944a24065078479143122be0568010914f13342dc8223180120ee18a93b6906717d40f647339352288c2fbd283049e137c4bb45a18eba168228fc1a524e10cbe19790ba86d3089c0d0833306120da406080ab10a22d7c47081e10a3d06ce30781b306de0dac41945b1834647022d0c4d50612306445788a705b61684867883b0e69168625285d111f21ccc480866a87db09fc396927a833f0fb42fb85b1033e16820a8d2bb11b2164a0a7c14f02a21fa2147c5fd051d243e2fe87d686930c1c1a4488d8eca4752147c88f0fb222343f2828e8863137c09487150862341a3d5c7ab21cd17662c485d90cb523c618882170679031e3bc80c691bf48b49a348d98612178c29f873c919b409c1e68dc8917f3ecc7db83ff1c1122ae2a1828091332dfc1718c1290cb1d9c3618c04906f22143d188b290631d9c900482f8d86145a416c58900291f9e14987e708bd1fae4dc80e913fd1d3e159824302561d3c60481a5249a1a3414b4385845e4caa08ec10301fe295a078c2370ff21d342ee8801023a0e1407847ab8f7a224498c476f8436264a3a7c12b18120acc3038b328e130ac43e546d385fe0464493824305624d12348cb5717711a1e4de80e9141919e618b890e8c2f07044a4440b8192102a303c71b060a44040d1832f048604ac927816502c603c4302c2ab055d1696060840a8aa70c04118876926ed1416121832d025623dc0d18305249e1412166c2f3043a056c8b282cd04b1146688082b30b4a42bc599451591821a4c97f41bb843e06ea282c2b30d2649349a1807d05563af227bc47b142d13d601e84d78902232a262c23706062192176c4811439096e2408a2081e703cc176825a88fb131c39d4443862a0c4c53c42e5a16e0b943c6441d862646ea05ac2f51315012e19f804b058500f601e80b480eb16f45b6404b84421d3a01ec41d00ea00f4057804a8863110c3f540bd89d602f41d4843088e30be411e80e90cf1107620e84f5007a01d420e8471086e4b840578c89098a135c18a93d309ee17d441b87a308fa27544a5898488fb4174107851888e3107403a81430c0e01d40a189ed007a01d40a180af191213144e488990bea07b453d4437866202bc0d0822704051076153803c871728fc2e08a8e868f0c544a542a78c1a08bc2a94269845e145203ac0751eb5096e159834684a70bdc4be4205866613a48f887570d9a185c0d082270612081447c9386845b186c0f6420586120ccc11381a1045a12ac01085ad20c21cf410281650d1e0782116c333044e06843d5906102ca250a0f6c0b324b101d603a803d03da08ac193853525c2136420e88df105907b601e822b01664c9a063c303045a08ac19281a1100217740f6934680eb2ba41538075018e096c12984d916aa17cc4cc8a2f146616f421b8d0310621e8410f88be84b700f41c582538926131451589d7086e1412063c4d9054e00f4115832508e2031c416882f20d24374134906519ce1a94834934101ee06840ca83210e2a04a445584930fba1f445158995138616f410f825304b50ee683a92df0b5a41ec8ce801e871702cc1b440c789b2131427b83b9018d0a9e01e8575124a124424983b913f109a624989d683db177496f407583da09a401e853504560a9c4bf897909ae10dc03a8ab3071622a44b242a78a6a136423e860520d2437434382b5269e28bc15389988d0f275415389848c0b20b443d8d031056264a23ec4d90a6a0c940d088a908e228bc46689c688e313649bf882d083b340c5ca41ed84d200f4115847103da0c9e244897283db1df429a84c509b20c9c27b849125c20c8430281ec864f20b4417906910fa43744158985083a2662134c03d04d211f424991b9145625ec193899488fb09a401e849308fa28cc26b8a2b054e265223ec4c5146628ac4bd843708f909a601e82690aeb13a44784515816618346104269892609a2256c2b1007509a601e8471146625ec4ca832104d111c619281a123fd117e18b81731ead04ee273839f2572496484184b5012a04ec3b744338b7a455a1dfc5c117a50ede27483290eae1b4c36690c5046e0e6c01684ad070b14fc32d42d989d20ca43ab86d30d9a0edc25590c504620e1447c81a505b10e7628a84a3094a) (ReplayFast.packedGroup 6 0x28a20ddc56f002904060a4800504624de428a40f19736086457c40c784962b9c10c8b66813b001404e80f1018e050c20b809d000a03c40dd8101162a2c8c52a8c4b164a1d8c1028b1f08f22c62080c1bb03e2040407841bb800a02740788369064a08c4514906712ed03c6002809d046203c43ba84d5082e17744a140f1813a03c40dd89bf000a0af40a181f183e228a20ddc0f1013a06ec0fc8b1516422c940a185c314a907e6078809d03f2050c0f841f9837628a20f8c3b713a506ee3c8809c81e302740788779000a20042ee823106122d6419183610cb614fc34f86612286248c002874d094a21a2078c09d028603c45128a23135225dc51492f509be17f450c8f4b24ae224407b87bd1a6602541bf825e81e3001404e876301e2002204ec005013a089c0d08149015e0cc4101419d816609541034101a372001204ec9e5137e00140f8809d0bba08d43b890db04bd02760f881bb104e00142d08a290e2a1b9c1799221144626a44bb8603049e17f410d80b10fe21fcc24f84db20ca1f543f087dd080e1d044e98a031432240c35786b1033e0674165823d05e61c8412e82590a72143440a87b310c61a042388101051602740fc428f846a02c416f81550c3219520f8c1f103760aec0a492210c061fc400282cb046a03bc74a8c5d18b226a417980b11c5a079c14741f18376288c4d482f3043621cc3f882bb01de0b2c74680ef04360b2c74a8c5918ba0bcc91080c91c5a07c4147c7e9047a274a12fca0f091627d20ddc1bb104e00142ee830912ee0cb411a80b106a60434083801f03b607740698037129d06ee4f2882704be288c4d4873f04360b0c3f89065252e06ec52a88e7163d06ee17981bb12ed097e28a88451451092e1118a22826b474410c828e805b023c6334005800a14543b88135141e31442ea85c90d2611ec50c92cd107e00b42c18706811b176c3b884d3089a1a2c9b593671bf2055404682a10ca106de26987710bb61134345926105a24dac3fc80eb25ca005204cc0a5241d025e04c809711dd06b654982e0826b26444df8005036e097c11b8143059a092c16a80ef0ef228a418d8715059608f49dc830312ee03f49a087b721a206b409a42d581de0b5429a8a81023226fc16592451ce9092e166800504be050c1a1824b137e0ede581897686871de41db8922859b06dc4e9425f932226fc4f28005036e274c11e82b901de0b2c12f89a9045e087474a425f85f2303c3f987dd02b609620d6c2f90fba06b4167424b976a12345e741b7800a06dc2628514826b0b2c09a41b7800a06dc1c28148836f27944c88343137e0874002824b036e4e9c607848e836f4a0c00287710fe61f740db84d30bb61134165866d02b6097a0dbc21d02b61fcc3ee87d1250603bc16589a914060b340cb81b70802100c5f18eaa86870d0c0a4800526ca28a21a9c0b106a50d0e51283152506052419f87f120ca46641a188e715890d0e0a489a90e7e084c4738342800b001451144b9919241b48f2449d8166139c29644058562090c98d85930ad6241a05bc4d30971001605b81430009087e7dc90571e3502de4c889770292146405b822b064a10143ba8808816f02dc10f8a2913a64a443dd87d9119226a2202c21f093a10122e1d2910f7a224462591e516111466202821f029200243ba849d944a312c4e9435f86be002210fc149043e090c158849d0a2b28942468a0e893b0c0c28a4405816e28a210fc149080a26fc004822b01de0b2c1ae821f1d29105e3ba8008880b0524004835f06ba26fc07782cb0e8e3a5209fc0ff24ad02de4c88977000a101405b83290ec613a43ab86a523c217d458b89d3135203f43f340b7800a1b540028405016e0ca43b183070e32476409f84170c1e1cd415b85c710121ea406885491e69105e1948763060e13b48ec813f0eae183c39a92190bd9101605b8005056217cc369915c871f004c00387a4800b00144f240b7800a1e444f240059446264400283390e32210c09580b7080a02bc1c78a0309a6146424e85e1082e13ac296c3f1111212fc22382548a334dc419880af1452274c4df86b3129628643f892f10fc203dc2388a0e880b02dc941838f080912e624e84b3816213bc25c4405880a12cc3f844b9a30e24f434e44b3844228a44d4881913a50e3e1c784d3016e210c38c84b301620faa259c33507ed0e3e0028a02816f210c0028a0309a612cc0578c8909de32e41f8842d021a041c34e82e121b202dc8538383071d0d0e5148a1906862892259c843000a280c26984b3065a02c4277835307e210b408681070d3a0b8449e8f328967210c9b1896914491276183870d0965123e18a8b0c86d70fc41b544178662134c38c83f789de0fda202d37112950fde09583f101620d4c25f88fd10d90dae54984e711121a7449e83ab009506ce18384e909a61c641f883eb1526029c05682e100223ccc2098cb50086173c02281b306d61d4c3ad872d091d0fae27484d30e320fc48c3869d15262f5c1d582e1082e32d41b7836b088e12e4296435989da0b260599330817b3a540688d6480970b8479940059446264402582f50b7a0884164800526e2101451489d3016213bc19e883b0fe21fcc3fb8a19102e1e8440c89a90662283c05e839f093a10a41fb8744817b132465c810f016227d421a83590c6e0fac2fa80bd0b95))) (q (q (ReplayFast.packedGroup 6 0x276c7af83cf0b5a19b402880b1230e1ff420a8091224a4652028d2cd011e0c1411a871709520b8c0d281a3107e00540f3857109d60c140ee81c705ba1d14028879708e906c60ea84f5187e06c404780b109de1a745ca85df046a1054254847301a5079e04785df082a0d3c11a891310ea1e1c2c186f90dfe11bc00a41d589ea02c4277918703aa17d40f38997133206c44c941e78622303c3f8906511ae28d423e8a2e83ab02c497581d5132a124424089890942263a0eac5f50622303c3f890650faa235c519848114421a6c22f89da83a7085c41d41cd825203f445e813303d2079c8e941b9811e177c56b834e8353475c82b865282eb087c78d857702c329b46d540f1a26206e2063c0c701e105060c38e3481e303c44f24135847a05cc87381052639040644287a30c2103c64df8005144e083c16187f310fa392450740ed82ea07dc2aa819081b706a418582ee81b3402c79b81811f09031e11b835e815302a459b88cc81530f141e883d31b71028e6e483c11b8100ee0648bd6800b0014016803a813b3a940938dae80cb036487e403b800a00ec21b803b0286001404e803b00ca1414051928113a6314496b80c70d2609444d481731efa073c0e986e703561c847d78e071e3214e401481610f821f0c87588630d061404283865d0cbe23e47d880230ae61d547cc8c230a1611ec1ca4031806239dc0928d6281470194002809d0076141494080c70d260c244d489d302e6028c05480db106a0e443f785e30946076416e813481b7001404e8065007614143499281018e1d744d489d302e6028c12880db01da1b9c7b78f791ee23a2c38286fb08aa3dd47bd8bb507961abc84840ed84de3dba06dc00506120274032803b0a0a1a4c94080c71352274c0b980a301521b9c06d827f0e0a1bec7828f791ee23a2c7ba8f7b0796095a06dd0e301da091413d8f791ee23b5437d81031212113c5d440a98116058c0eb8f6f05c61c1414080351af1028e0028309013a00ec032869301461c3425180a901e2073428289a913a607040808141025609840b9813d01a2036c73a81251ac1050604e870d094e128c01d800506121a8c16d8245040a0542080c8351352274c0b9826f1f0a3dfc7018403140503c607890e3050209fc0678a9481e3054416e91528153019404e80a30e1a128c252800500761414349812b06121c64045816314fa077c17182dd1666054438286fb163a154491a846b001e0e9412f40a3800a00ec04e80650a0a26a434981cf0612028c140823b13a64a0406382db06a603dc33c87e50fea02a408782c3128902a600281d3039e0274051803b00ca14143ae869306120a0494082db015216c45d940db8246049c6b640a986a62c7441e854b01a2011a051c005039e070c2f185d10076027403285051352274c349812b06121c6405193dd01b60e4406887050151036e032809d0d2600140e78719061200ec09585051352274c2e881c301464f743828035008602a61f4825e8147487c06d826301da43f401a8f35127216bc953806916e90196002803b013a0c2405492d701e2177411a88010f6a48b425284a3038e0404491814105ba0774043805101c6007c05180cb0cae196c03285690b2d050609588f70282068c028414181c6028c0a0410184ee438c0ec81db05ba04020e3c08b230103c605480f1057e4ec47c540f1818e0274054800525ae00ec095871904860cb4078868f124624fc644811101920314154827325850546064814081e300ec0548005013a4b5c12183090e3244040d180c70e6a070c0e38fc305020cb45c48d8919fe00d430240a9800a00ec04e80f10bba02a43478697051d02a6002803b013a03c44d480a913a60afc11a85dd061230cc0b1815104fa0b6c171824503ba028c0438745248a2d6c10b8f6e82a3027400280f1135202a415f85dd046a30cc132809d000a177411a830913ca251c50140a98076027400283090e32090c1969101034602a40a8816316760aac1524151813a00ec1968005061202a438c9101034608d42ee81db01160aac0a887cb013a1a5c347803b065a00143af82350bba04ac18482af053221bc89c865482a3090c13982a481531c64184910103460cb412182350bba29fc25284a3026a058c155814101522f9c13782a4826b076c8b3808b026903c6063815101e20afc9d88f6e81e300ec3c592050256027400283090486181c92780f103aa0a02078c005013a1e2c01d860702a207c40ed808b01e107c6002878b0b5a0ab401d916d0bea031c4f28a23144a0b0c2be931f0fed054601d878b019e07c415f840b09e24814002812b013a07e4397815104960704133424b87da438c01a8f3483f31e2c01d840b240a04ac04e8005061207e40b181cf038207349f088f7094e0914102c0a3035e2fc20fcc03b0f1613c49028005013a0c24943827b04fe03b401a808b0d921cc40a88f3483e31e2c01d840b0222248a0eac68f0d2e0a5a09ad0e3020303040a040f1a1c6169201dc09d000a1c640a4823101e2068401d8325077103c600281490462040404e81f1026a4a0446088a3073a0adc41a81d5023229747758ded1dc21ab40784135813a04040a481f103f2001496b8231026a17741b3880083f3001416c892283e3052408087750ef21d8c09ac9d303e229345468a8b026a2a220f8ca251896) (ReplayFast.packedGroup 6 0xa5c4c2855713b20a2c38089d711a2273214bc1310672052414b855713b10a5e14589d70ece0bdc67d87f310fa229478b89d5109e2732145c313183a273a0f3d1b902620ce40a4891d13aa0ccc2728313130a252c3f887f320d221f493e89d11062079c1a489d910560b244e641e793ae24744ea898504420ce44d982bb115a27643b08fc301a2079a13cc4df062603f499c90dd058a4c72132c97f24fa2882122d0c9008623720dfc53d1e1906ce268877309f9054e38e871f002900ee2c7858d0ece0ecc8a08153094a0cd41948457048a06cc01d8119139205cc76b80fd0206298a01dc1b30b1a163c3b39141094a09142ab83b3042e129422b858d02a60cd418682db0982046401d89d905ee0cec3f9887d04c900ee10b8457247600ec0df4265804608069a58726836716342c78767228212941228153066a0b6c0d983b308ae0464100899c848b1d9c0a982db19fe1c0c28b866b06dd080622b81bf17ae032406281f101fa040c52541f19dae3b840c18d70837f16342c3801501d619ac34680ef037e3a9c746828b1cf106fe09181270d0e3bcc6b883dd08b506ce3b381b3036d033626880cc836f0ccc81741b391fe47ca0b4c2d11be1057e01e89f48297470c8c3412ba4e618d2087c08f1e25042660e89f081bf09e420d40db89c612fa066c77306a102de2dd85b9154d00f6248848909ea00f426b829713e1023604689d10bd2278a046c6b312aa2722028c6a707dd00f6084803d028613d405b831f007a014413585f511ae224c3d1848901bd00f61938109007a13d424084930912284c50684a106bd00f604680b7007a057c2448493098e12043908a13142228342fe88f5037e495c21c887d01ee03f44f8850304c902360668c3f09ea023461a40cd8902232c61f84e709ea087c1f8871909a6091454980a705c20044853848909220e0c4f840b7a5c20cc401e815f016e043c27a81f1016e13d408781b70eca09440a5871b068604ac19a8c8f1572080463080cd0c0206e406d410f8686043c99984f4821f0d0c0d984f5016e02c40b486e1021e12244d28a1106220b34298898d0b5a023c2408f33141a21041afc49113e1043e05884f50902285450f8485021d02de1a180b70912120427a80b107d628320d9c14b03650aa618982a8816f13d40a584f310e20d0c19a80b686873d6c0a5c14b06630d6427a414b807a052c24089bd0a6a30d20a5c481186a050c29a876912ea1364276924902961a244e8431b804a0c6a09ac31d02690c6e32b865b0c0220b218bc0e913c1033608d840b01990c2e36092e481bf4dcc4f040db8dc6037c06d4307949e29444278a468607021c45742f9865647d2176c2ff08090b8e17188de83eb0c5c0fa42d990e2248a000c00111d90a8618982a083f3022c0fc421f815a087a01ec2510079021e04385b085ab0b8c5f842cd8436126a165c4a312810af6265866e855f0db402440758b8201d2156c2f902b6473a154c31114a10a962dd8ba685430c8418e8aea851f40fc81384031c4109964ec8e49139d07c63b2822f0c16301c35d82648347068c0f840ab851e4c02052cacf157d01ee38d833320ea0c14113808f00f60b5c479407b844e023c03d81f901560042044c3150e7501ee0d380a507e6022403d40ab81562caa14cc2e1023d0a5e0598c26851f000413d428389de1a72139c0371471099e01b8fe8848f44ec0bd41f9844e06841828c16807b120401e41398e3613b421740f58fe2184201ec03d119503362c485d70cb500f6133803d03f2033411b8109063a04e407a82b7259a1df457a815504c904e601e85350eda13a4656839b0bae162c5bc40cd8212091c18e803d019a1364613809502721ef4448852b25c103d601e84d9124a2de43428c26819b00f418e84d90a6a03d45bc8c270ea2025409c87b710fa03346298231011e2af4366892e819b03345ca40f5807a139c07a853516a9099e028832684cb195c32c85830049098e304865883eb065c10881f484bf4b343b286c30dba25343008c31002a1624383425d8bfa236a12dc5bb05fa243a12bc08f03b5092e0538428848b139c38c84d307d60daa10fc4e723d90816274888c83f301447ad41f1930208844d5416182c20d920f3c73720ae2e120eac69506dd02de05b8742838b487c2f2405180a2050c0d9c48913c106c62fa826a82bf12244dd405189ea01440af84811379057e0588c27092226da028c051021312244d240518926014205bc4f1066a02c434e8353184e1182028c05109ea02dc08482ed036602da084c3070eba0a0c27a40b789ea04240e2833909e6057c3c68871067202dc15f92b113ad057e61f815f098e1d3c18881d50902286a0afc4c70e9e0cd418881b1098e27547af815f079d075610d84b7180219b42d6808f09e20cd438d80b107e20d4c2d883f70a3e1a742168877012212940d790d907022ecc1b780eb0cd506c610d84b71802057e33685ad011e02c4048893a8213071427a810906224944263815e82130c440848c3e8347084c3b7415f972a122439d898c821f309c4fd4109866a02c41a98c270212043c17083390472034c0378039100e105205bc3350dae0444157405180a2057c19c84f3016e13d20afc30709ea134c97c812b016213bc0af405183aa0c440d884f51466096c51a84c7011e0ce427984eb0d36)) (q (ReplayFast.packedGroup 6 0x58c0b280eb002a246c966853f143e06042a590771d89064e30887f310fa213c4d7419188fe21840ac833b0fe21fdc83287cd0326070c0c889a302e627341d98a0b23ca25c20e1c1871f5618b47d14193a77a064a0c6c0690afe064a0c0c57f051d05ae048823113be034404888350002032463f816b028a072c11881cf00b20484113820f13ba27ac2dc83e924de15dc01d851704ba2b920b5c3b10bfe02a2090c16b0afa02441188227046a03240688001028a072c0e78059030220d463f9123015204848074181800208c40e080c909ca13f425384ab0a7a403c2a18ecb085904861f4812082d700040a281cb0462073c02c81c10122033c113883513d2281c0b586110fe21fcc832887d140e30ac427853d161e2a448f28bd482430b0413782bf030215f40908d3d053609820c0ca0716922e2c2868a6e82433c046e981211d7505068028141202218b4806417f8ece14f20a0d0050282189c80541418c46401209ec13d1aba39340bf8e40827b04f46ab81811aa904f60c6814081c701249f793b31b1d028e05183d307a20eec6e140918002133c06880c9019e08d4113885b1e9242cc0878cb50386073c0e885d3127a0dbc72184e318de15c40a984cf052a19a417781fd09f90006118814901220d0c11890f5018e0c1406482830742038c19a800103860712000c23121ea02441a180c905060e8c04380c701c60cd4000840b04d60fc418280cf16520b540ef83830702019430b82ab06de0a0434682be81c702441a180c905060e8c1d0822704d60fc4043823121ea031c182800501a2033c11a8789096618747998b2905aa069492784a50706390c0ef813d0022038c1378b8481230d0c06383050192033c11a82270462234c0a484ef04d61a742b88091096624cc30e4091868608c4063814904d60324277869d0ae2021c0028bd7066a102c230930f0e861d149668c310bca02421a1c235044e08c4002820f072a0b0c3f9887d096e0c4423782e90686221a2a5c39101d600541f2868d049a23a2286c2f70a19028e05183d7078640ca29fcecb0076437a29ec2bf18120b0229cc2d124cd14c649391448a5b137c844452b81fe278a28ccff920060ffc70c451788f62782000cbc9000109765b2825d14c5145651689ab276a2842286c84717b90a3e21a828e8a171214199831d07dd141e5158a1b0dce120c51540e9938203a45084505803e2faa281c503073a086c2394503842a088419945019fd64a6c7f2441d828a057a163c7d9058d0ee600283b8839b06dc4b28145185106de61481b7028e261a0dbc501185207344cc8767036e26320e6c1cd130630a44c681b70cce265c3b9848d132906de614848d132a06dc4cc81cd1306199c4aa899701ae263a0e6c1cd1326137c614879b22de093c20e8981130a0cac159824320c603d20dbc48d132a07344c98313185213948ea81b7130a263c4188981034608344c1879b132e132c60085b91e2e136a106c0fd058608342bd4501932a12344c641cd931a14044c383131852140c27081cd132a30744cb82058eee134427e41cd8a0614044c3831318521dec5f484a5098213444cb916f0e2614144cc890b040a097c4c08985130603f411e81cd0af5141661484e109be199c683841d130621ec4c282b30e4e1b2c9a5450388f6263a0dbcc2909ca1d9c8ea89850632137493e90690fe222cc4cb879b130622d49d386a5036e068a280c147185113d6265836689e70d8419887df06d113ae1158348877f133c6fc42a59ae2049c73c40a5814a0efc2de82a4877f0efc5d244db931616ec504407780ee28ec2dd8a7687170e2c53a4433932610cc50244d9847a19fc39544d7877219d41cd44d58c864ae2269c2711689131e22d8c2906921c041ca44c587720e742f883ce896f116c1b5834906620ba43df44a98c4a18a43158633209d0d0e1a185b906a1128678781831b01127e2c990f1259d126e16992b484af023c12b8414892f00f460042579e62095a249c08f0bbe105201ec03d247d031e01e80c6800b00f40024009807a00220fdc03d03f5124601e93b8891f00f45cf4489807a4dc2242c03d244d120601e925e88fb00f49104475807a1672239c03d153111c601e8a4c88df00f4585443b807a10ea234c03d12c1117e01e8bcc88b700f45134457807a2e7222ac03d12a5110601e8440889b00f424b443f807a274a21cc03d165d10be01e8b3c885300f459f441b807a2e3a20bc03d1589101e01e8a18880b00f45cc43f7807a25da1f9c03d14e50fbe01e8a6487db00f45a843eb807a2da21e7c03d15490ee601e8aca876f00f451e43a5807a2aea1cec03d15550e6e01e8ac8872b00f44f2437f807a28a21b6c03d11750dae01e8a0286d300f44df4367807a283a1b0c03d14490d7e01e843e86a300f457c4349807a26a21a1c03d160d0cce01e8ae6866300f45114327807a2daa166c03d17410aee01e8bd0851700f456641e78b3611a2046c03d13a6051c0a2808d139225ac0f3828b13390a5e26f864a811b00f44ed89d3028e05144b58297011a27444d992f50f36275a14bc03d13a613844ed81b3007a274c0a389c913ae05144b58297133a02cc97a89d109c2134427e877705761fc483282c99a0e238c8f142bb807a27544e981470c22272214bc03d13a613443fd86a913a90a2e09883390292) (q (ReplayFast.packedGroup 6 0xd5c0b040db899e0fc406d41a7865646720b0c147000a08ac04c81d90016079c0b081a703de07dc306848e83ef3eec805818b031e3cdc01b8dac83df069c1b4864320ae123c79b815b039905860ec800b05c2079c0a38005045602640f7841507060e1c596816083df24440b041e7865608ac0d0800d003e23845af819c83b308ac4358249017624520d3c63f0bdd026648381d9028e00140a1822b0dda0ac412182ff095a0cac96281e701321d240d388391baa249c13d81ef0f061be46d541ef8e921df436d851302d9069e3a4832b258a001436587830c8636ac06280350406069c08940998456090c158814303b2051c00286ed225202645e2912683cf15bc36c9129224d076617f822b0dda090c48386f30562051c00281d88133051c00282b105fe1df404c81d9120d02660a38005048608ac158912902860bfc1958099224e044c9a18035120e08946d541df86c212341b341d984862b4a0e8c0010471073e22f81cb812205220e2d09f2731070e2cd81e7071202a20d8c3171369064e4fd89dd13e2199c4fe4181828a0216002845b016232240428369087e1a841b34085810a05960488330810b130c04883310162064c1148c890286060496680850b060ea4363890c810b021c000830501620b7c042816503b2071c16e87448303000400287870692060415f83d8832702441988193054e0d220c9c143072a02c4644837f038a070c0f1800522de050c0c987f1087e131c14381b106d507160cb81cc8387050c1ca80b11912078c00284890386131c1b541c3800a050c1ca80b11912064c3f887d504d617d410b81f68327303c262418d8e2a1c4c15d414b800a052c22d41818f0e0afc7c5414b842e00148b7837f039a065c60787010fe20dac0d8890282830bd44af833e815f02bc7fa83d11fed02be1e583c5200102460a18395015e0d2406f8141062216ec0a180af0122140c27a8c00828302440e64121860a076c44c81d681230244002861f028202bc1a48311096d02460a1839501be0bdc0578349043642e43f9887d016213bc04883670b5a48da057c437039a050409080af01be0dfc18a83470e761fc424c82e920ca13bc0a5414182860e52090c0df0286001430f8c9306b246e41ca861f091e0ba444388850f4617c421f40df800a116a048c001011e1a74069887707b6095a02ccb53092a2d02000c18101be01640488001028a034406480cf046a089c118820f031a04844cf89df13d625b418e812902820ecc0e289c90232278c4f0817301fa37ac63d84dd088a3b6c3db83fb183d05060a089ec8243064c0e181210a1a26bc3fd8a35038b1d9c105894d0d860bac29c8f0d069a33642a28706838725c44d187fb14161d9c10586c305d614e41a68cd90ea9064e0c98971140211fc762419383260486090896683270c4c28689af143e1fec63d80ff1d8a28d43dc82c507661f9433c89d8831b060406f80910002051406880c9046a089c107818d05861fc43f9906910fa064c0e0884f12fa49f450f41c192e249f4500419385861fcc43e8193109e218450382bd13fd064e518849513f606461cf8be524b1063611889e9091a27820c0c0df012200040a280c9046a089c118820f030213e43b98761031a267c4ef896d13d227b42be85fd25ea14a44f187fd086a27720c6c6110fe21fdc83287a1031a25c44b3897b12fe15f42fe92970c7225d421a87fd12dd063630887f120ca41a493e818d134e0b244d8418d8c221fc483487fb146609943fe849513f906065fb800082ff277c4f489e113ba15f41ba416b88f625ca075c51713c5037e0008145019208d41138231041e037c268897913ce03ac00b850714361e6c76282f3138103ae3b987611456141c3fe849513ed037e11a8001028a25e41078231044e08d400080c9145a279c17b8ec51436037c2708a1109fa210424589f6811b0c147438c010cda2ef202cc235044e02344d580010462089c11a80c901a2051404881cf039602344f38059041e25e416187f120d24d2450d80df975a0e7c04ec9f70916284202cc059145a0bdc10789791d8a20d45088a1b091649bc4fb408d812200040a280c9046a089c118820f01d602344d189df02b225c430887f10fee41a43e69349031a280461b89ee811b000407581cb039e02440a28235044e08c4107809d01be02343b0816b062614244d7416b82020c1a046c7930a1226bc3b9852509a626b44d889670c22312c3f8892d0119037e04e82270462267a04ec00101d6072c0e081cf028a034406480cf046a089c118820f030202744f585b9083205ac3b3817f1b5a14640938e371d4627a413b82750e96037a0b5c9ed12da05062fe831f0b72495c46d80ff0afe277414b89e2813b1dcc292855709a6153413b809d063a05ac2bb857f0afa05045a48b6f0bea0a5c92b80ff16c505ae0b5900b2002100470b409d94ce29a424185fd14c60274410937d092a29820c0c15903021dcc2ab819105861fdc3e6818d12f625bc24187fd12e906462ab815905861fec3f887f720d21f340c682650ffa27f20c0c12102b20c4416187f120d231ec3fb87cd0a1206340f78a1e82d7127c2cc4121862214244be40eb8396073c0488001028a03440678235044e08c41078059024205ac0c88193062214244be87fb106a28d41d989d9010e147c60c820d138a) (ReplayFast.packedGroup 6 0x21a4127c3c500f502a60fc834b03aa47f441881c9015214544e041f983aa0ecc3b381c90a6a1b0c15c870a8153075445b86c3105e21943b38f17061a2ac41d984e90cda44d427e815f1eca13044348e8700f61d6421a8fdd201203445c080a8839707dc1988485039622143d191b683ab075429a814883af031442c41d581222ae419841c9a3fa07220e5c331109e123c472841a839314d40e481cb06610726361876703922ac41d984e9059613f20e4c6c30ece097c45b82db05a220bc96681c9007615a42ca8695115507260ea870683871dcc00241a780ee0e2a0bfc349042e0e520b2c14502c9058e2258254815f12a431480af034d03ce2318467052902be31486270c5a3f9a009c00b002601ba023c2a5024604946b2402d805a048c0938d74805b39ec0928d68801f0004002800f0116466c01686e702c6076c2f18047006a010c0794047800a0004007919b028e00b43738163008e00e405782c10fc6059c74181891ac9059e0748223036102be000800f011600148cd802d0dce058c0ed830903ae138c0b0816726d9011e00283090002003c045919b028e00b4373816303b6126c2718161008e01b405782c104e6059e39684fc82c700dc0b3804501e7058c03d8599015100b6184800f01e600b20b1c3e924ea164a057c07b0b3202ba079c08b000207e484281a126ae464a016c00509c606cc007817f005a20d40b18001000a022c0a38a07058222fc0798217135905fe0008005001e022c0a2919b0612075c16e88b901e6042c4d68a2b12f61fec519410b83ca0012079c00509c6051c0d989e880f310d403d400f800a138c8cd816100020c241278079039203cc27e81b30216003c39e817f038600148cd800100f2072427181b302c213f412780f30612042c007873d02fe12342418a0c82ff49641cf92a08217143c1d0849f07c1003e16b83090e321cb40ed816905c6153435b868f001d03ce0e4800509c60584079810b09f903ce00284e3036601ec016807900020724069824f028e466c037914500ba21b407993f10a0e088c0bf41c9800a138c0d980c5049e072412ec3e9015201ea0e4c005039215b4062824f23360f8c2cc41c980f200045f58005018a0c0c16b824f23360584184871914b61644225842307c5070e509847b1439055e20086ce80f3030403c410b800a1dcc8cd816111b2042a03cc00502c20c2403c90990ee61494127919b0196055c13490bf07d1055e00287732336058403d81c311b202a203cc0cb04da00143b980790b5a00842f1824f010e466c0b087190392055c1d1801101ba108c13041c98182070e03d810b015101e613680052336093c2f1877300f20c0c00f81c30746055a0e1c07b0216032c054410b9c7618642c84079800a00b42f187610ee61cb40e4919b0612004c085807911f2070c03d80cb018209720e1c3a102af032c1f1410b8216032c9374079849a01e442b82a30dbd042e085807b0196030405481c31c7609340ab426d97ee0012134c3a1259e15a40db4261800a178c8cd8773093e0fa212ec0a9109638ec2154257891601ea127c02d049e178c1c8424f861200140168f650a490926003800b0b0908e62fa9316846b175c0128153274908a6159826d04fd01a6034807a81470f9c051807a843b05140488385066108068b7845b06d60dfc0e682e9062a170410e91a8838f146470983fd1c2906de1f282e700f5064e00081c682bf129459a41098e42037c2688771228103ce1148532811b2f84002407b80f627ec0af808d03ca27e2046c48d13e101ee0af807b028e277203dc07b13e61c8483b815f248206da03dc08d13fa01ec4e5815f028a1c8483b896f09be08044fb824f134204244fc8315067227c40c984cb136e1cec4c4800101e508060af810913f201ec4e586cb028a25bc270808d13fa0ce4390877b17d2064c25284c1136e341c159887b0401042604689fd062a0422046c15f00f6272c1d989f9028a25bc189810880f7023403d89f7061e1c8483b841d046a04244fc423592de057c48e89a1046a47f44f94235842e3b12046c15f13fa02340dbc14512dd02363909077267101ee3909077083a25bc03d933913f901ee11a87f310fa01ec4db8e4913e101ee20e896f047227bc187807b097a06da03dc15f099e01ec04789a10436429c08789f118223cc4265808c846b08e44f7841d12de21341e38235136e01ec4d04239861e1334284873b043626248dc89a0846b206c4c442318c66414a0a0c315028108a61da83c11f91089e1ae923a844b0da421f83f705220d82106cf6106fd057617f870880131da400440f182ba19ec2df80f081af1ddc06b420b89be0bc20fec43f02e60d220fbc2f705fa0e720f0c4cd091246a441d85c10515065618c81290fd206549ad4099828e02620ecc57d0de102660ec814307ee07841bf80df01321a9467381ef911621f40f741e181321b5c36282d88133051c002809908b5069e7ef86231fc1058626880048133051c0b081f70132301c1bf82b506c2050c1fb92f504d2101a04cc161056a07dc04c822b065613cc0a181cd07ee069c833837e834f0684180832b0456069c00688e10ab624140f080c116bd07de1ae81618456058417c41ef9c920d9a0ecc09906d105860b080990c1a07620f3c931049a045a0ecc147001105861158f55034e))))) (q (q (q (ReplayFast.packedGroup 6 0xb42078cc1d13fd03660a38028818f37242008d508187461c3208f12816b34943e386b9213501be05a827c80671df41198809056e0b6c92680c30b9a00cc2c780ec80670adc119877d10120c0416e80c30b9a0b6c92680c7018a00cc037805d01b203b6388870f0376196206cc63d0855031e38b840f018d030e3be8233169a05a486d80c30196031e4ae824f03fd02d697d923481571df44b186f521b6168c0dd8560812f1fc49ac403da06a09a4814402981be00a419880911086025a014c0ed06ce132c0558097041e08bc01480b5007a125c33785c108ad02d611780ab012e03b405a8701069100a607680970052031c00280010b3e0802055c0010399025e0638029048603b41b380050002025c198848f0bde0244055839d07720edc11582ff09d60ac426580d90b3e0e6c19786d708f2105a06cc331051617f48f2888b10fa1c8c33688fb224a4042055c00508b60bcc00080ed000a025c247836709960bf439488830fa60cc404880c70052090c4508159072a0bfc15883f702ba0e3c18e84770b8a0c0c2fa8855224d025e11b8394805300a41ca80010052025c06f81f706ce132c0768005041e02ac198822f08fa3a1c60080d901e217041e784d725160784042841681e30004076809701be083c1b384cb01560cc411780d9005207dc23e866f06a210e422b928b059a074c17840d987e60edc38084708157037c002809100ee12146004097812e02ac01480ed06ce083c1ca80df05fa132c18e81e302621c0443984971d0e19bc22a84390fe216fc2da867102e641a43ea87e11eae03f413c927d0526157435a40ab812e04c401480ed06ce083c055822f01be0ccc01e83510996305205cc079022102ae002836700520004076848f0bde02ac4f580b90996025c17e872911061e8443d906507da0744198820f01b20a444a28019064e20cc8f140d98c7618d403c85f503da251205cc33107d61e3433a857d20b24cf482940ab805200040768005039e04c400281ca812f04c401480ed000a00041ce83b9012e11cc11781ca812f0004014839d06260ee41e78367041e078c15e839b012e0064105828a812f0ee41ce82f702620412014c0ed06ce0014000820f09d608dc198848f01220fdc18e80ab00520ee41d283cf051605cc2fe91e50a5a0b1c447402981b200a4265825b059900a606c82fd032e063418e8129099202e412d882b188206f4234842901e221ec23b80290faa067c3f485fb012d036621784b9057502e63e787d320ca220c8f2882b057502ae000800501da08dc24785ef09d602ac1e78173029502ae1b38001000a03b41158237091e17bc0a880c7041e13ac0cb833109960bf439488830fa622840ac81290e260c7443d87e904760ca420c82ff08ee17d427680b90eb60d6c06c8e310155025e0fa823f0482025a0a8c48102973eac1ad8f8481db001422d81fb066208dc1ca820f06ce07ec198822f06920c4426583f9180216b417c80cf082a46c419880011a4a0d9c265820f06220af4600823703ee0d0406787f70f9a1fc43ea8e870ce219ec336822f039a0db41b081970b6a03440a581b5009203b4412881f06bd052e0008d25018e052c032827f056607f46a681271bc5052e000840b02a20cb40a5843e85f307ec19b833083f700040fd85bb039907ee00081cd03f6024417c831d07ed0be60fd836709960004177872908ee07ec2fa800105de0be41b384cb0e520e5418191d9091a1da41b0430388ee17f41bf42f983f60d9c265800106220be20fdc09106ce132c000820f09d60c0c2388091076e00142dd83ef0c3e30042428c9303f50c0e000836709960bcc18982f98e760732179c4eb07290446148863a816b08bc11b8001041e115c1f680b506a221cc3f887e102220b341a282f1810a1012088c22f06a2102c4ad80f70d4a0a4c21c811109061012177c2fd03990416285839d08e60f3c20b83b709ba0412175c58f26f90416082912f11e10b9e320912085cb150471d41bb8cc206ea171c28704ae2d72125c4e30495077618281dc85b3146c10a824f1f223f240be8f4285ab0ec42c042d1876210ea165c3b108810b261d8837c858b0ec41bc42a587620dea151c3b108990a6e1d88398852b0ec41cb407b879a01ea148c57f00f50a3e1e5807a850f125403d4283879201ea140c3d300f509ee1e1807a84eb0f0403d4273877a01ea136c3bb00f509a61da807a84c30f5c03d425f87aa01ea10ac3d100f507e63b2831a83ab006417241c9800214120dfc63d037d06c63b2830a835f11941b8400d800200320b8c79b000902a6203814512e9024e50d801983aa2ac445b882f07661d9c0e484e90d8602a410780ef04d213f460284cf226a11248fe81f91eca01ec8de801901d2024c065816902e2073424582af0d220f14756409384be098200cc1d5105e09a4274876709fa133c8fe81f9237a1b0c60283b3156206bc08a8019089201ec89a8f650982072407780a9041e22dc16e82d1106214d404981dd0362032c3f5825d086a1c0c80441b1841e07740658c4704b9024e2f78093154205c4136821b042a27ac0d88aa9153e2a8c05b84d884db083c0e68221055e10d457042698aae0752130ceab079a35a212fc3d3078a359a054c1d515620ecc3b381c90a6a1b0c4328f1703f202a489a8af11eca06c40af8eb91d5e) (ReplayFast.packedGroup 6 0x50a039c029019243ec1cf8051071201660148001099e0fc406480cf021a104a028c02900a2033c06880c900361dcc268871902ae03640e88c2700d20a442cc8bff02690146014801b0ee6014402c84c9142604cc143405980a21264014801b0ec20364000820f13be02c41618a0b0fe24e142fa80e5005206344b840518172056c02c80b902b6000407281570052006c3b0877309c2083c0588443039a281c50585b30b6e25c416187f120ca1c540948a430862478c673814f00e617e4028415b8002055c2de81cc80b300a400d877300b2055a05cc0b90052006c3b980d902660b8a05cc02900361dcc0ab820f05861fdc3d08133050e02e450340c78fe241a40929341142d006e01484e11902005c26880d1000217bc0638dd7024a049c80b8f031d7e2f6c00d4017802e00a20abc0d913ce000405880e502ae00a410781cd12f24d643f887f310fa056c502882b03ca28b20adc01917b228ba0abc133050e28aa0a4d031080240aa0a1c0690522372202cc0590c3e04ee06c81d080b3187c06c8133010600a406780d10b3201a41488bff00b2133c09accb5093904ce06880c9032104ae26689de812f025c06c85168237249c54341138002031a086cf1305ce3d2204bc10d0002083c93e80b1012d0436072816a812f41a404b40c3818600a2083c1cd0b82277a073d0031b5a0a0c7fc40e5828a00a206fc51902ae071a063c433039a16f426d40b781b2000403ac9eb016e2ab42dd8075140902c617a81cc8133031c6e74091812240ac1408dbe8123093c03d8dcc811f021400284fb028e05140b0825700fa25cc365870b0cda2784043ca15098220dc3934085856601f61438257142500ce12e8e3d05b1003625184a50019007e434829f17f90036885846a800b00241ca800508b60bdc006843f251201f43f88091010a41941988407199a0dfc945848306c100360048149001a0734043800508b600a40048395043a0cb4058816506920d4c188810d020e0aac00f8267069e076c17485ad02fe3002006c009072a00341bf8315000a06ac03e821d0692131c607836b0fe24194042826b0472101a006c00508b6003421f8009072a00cc1a481d5043a101c37483f6806700240a4800508b6003421f8009072a02442788331111a0d840198c0e801b037c006807d80120522006c009072a08741a48213061e0bd40068361067a00ce3f9887d011d00360048395043a0d2410982f50e020dac08d837f107601f2004c00d087e0014014845b001207340198349043a0fdc072836101fa312c1bf8099063241a40998095240503960198349043a0fdc006843f01ca0da407e8325000a116c00482ef039a00a4404876906fe0a24955925710f6101c2fa882b016622241b540e580660d2410e83f701ce444c1bf84df01c9039e006843f047a09440198349043a0fdc192800508b6002417781cd0e2600a41b08225080e1fb41bf85750662065443d88c481cb003421f823d00660d2410e83f706321244192800508b6002417781cd0e2600a41b680fd116a43740ca87b70f721f6c16787e5033606641468565047a056c156817704b219cc07380e50f39026643d808fa5fa0d9a019c1e300120734014800d087e07f410880328013050c006843f00120d841fb8c4b06fe023c8dc8348811f002400683f703760cc40f1800d087e00a40fe82190067089c7be4009860200a4006814307ee06d4004803311520adc198834912520dfc19485a8801300340a1836900120d24047837f087e0fdc0da929123422462047c00906920da4006843f0032050c203813507ed0026047837f24a60022047c21d07ee0c94014906680fb0214203400d800a003404c8348801b050c22d800d06620fdc1918029043201f40e682ef02760da417f86ed04860ac40ba81130ed2418c1bf407d8286116c0068331043200a41fb8323011e0dac2dc802100fa0da417d937b0a5a2204441837f0f3e1e8443f84ed06c219dc2be812b03b101f6180814308b60034198821900520fdc191807c811f0c040a1845b001a0cc410c802907ee0c8c04782d702760da403ec2430562493c0ba8553249a0dfc03e85fd10ba495a0bac2b10286116c006833106c20bb496d413b805204ec43f81de8277050c22d800d06620fdc1bf81ef23c9044e2dd87cf10f622849348724801b05d41b0800d032e0732006cf6107ee0dfc0ba836101320d24191800d04860ac497a9063080e21ec09d84f5022504ee0ba83610cea0d9a089c0870e4616b40c981130b89003626f831d06d206e417484831052101c43d906920ca339c8f186a50bea3c4425d800d02760a1a0bac323046e1df44048369112a073415a80990692056c108817483770d8421f8c4b0419065e0cb836b000a116c17e814307ee0834002845b25ea101c2738367152e45620cbc0990692065c002845b02860fdc7b0837f105621ec43e88970bce0da40ad8c40836b10fc07e83f6836318c4118411b866a02440148331023606c428981f88187138c06780c90185067e2af862b0221063627090690af234ca0b1c6bd073e4df449c861320b502ee05d80db02c612c20b9c58f12c61dec37a870f0bb22fb40dd4169a57e2ad20aece67051e397a0a8c1510502093c6cd41519b3a01ec7e3411182220a6a0a5c81d05a104c60af846c822343e41654105a1f2)) (q (ReplayFast.packedGroup 6 0x25400080850ada15a40f98207204607a431581fa810b00b4861826d049e01ec000808503e605f479f4085805a430c12b807b012a000401e8f2f02fa3eca01ec02d0b32411c00c810b0012017486186fd0e0a165466c8013031a05940c081d10a22072489281150bea00f44b9822900ea0294550893680f700b4000807b010e093c10a826d1ee23e447c6805d0b3200242438e8f02463dfc0428ed8810f00b403d8f8f051e09a47cd8f9700ba16640048087090e3a42043c0011ee6048c7c08edb010b04140098c0302cd01ee0428f8f00f6363a042c24f0502363203ec07d01f203ec123407d829a1e643ca87c90f5e05ec07e809a80f31eb452c878e805b01e4043808f00f2021c065807d005901e604280790035016e0a7801b0026057c098846b00b6045414f811280fb0a0412780cb17e6006c03e806322a21afc6b9407d810a15b41d7807d0252031c0f2408f8926065c060814b02ca07940bb82a7000a255a016c085003615b403e884b261e45440164087800202140b4808701a601f48234087810a031400d807d0a4d02160fc814b000a0414000813b00b2196c32c85ad0bea095c4b98085142a095c26082f70fae285a042c00913c101f60fc8087029e15b4000813b020a01f42c480b90dfa074403180cf01ae0b7c0aa8137010a06a48ee808f2269035e12683a70229033e08280c500263d4c06792bc817316240a7813b0e1600a435e80c5172d021e0f6814f02760024336807d0e06024406b810504ae25cc0a784a7239200045c880c501963d4c31e81db010e00045718aa9042202e20f6c0d70dfe07b20fdc257160107e60a1807c82d304a420a84130c9212bc09d4079818a05a200dc079003507de5d593f083eb07dc10a81f483ef07dc136824f203d07de8138269206507d613a828f203902160a88085072501ce2a28072805300a412782811b49044e0fa826d022507d67fa82691ff907ce0f9826d049e3f120f9cfcf04d23f1a0f7c403140907b68d6918a800b081400241e5877e00120b9c173000904c60988004816b02d400240ab8156001205dc0bb0009078e125800482d305a400241e18e7200120efcc3b0009076655a800483ab0924002415f82be001206bc0d70009074e87d800483a3301400240db81b600120e7c5230009043e0878004807700ec00241b3836600120e5c8cf000903360668004838f091400241bd8dea00120ddc921000906e646e8004836b188400241b1896200120d6c85b0009066e48f80048333258c0024197887a00120cac9590009064e1d9800483234504002418d98fe00120bfc557000905de7a4800482eb320400241659e2e00120b1cf130009056e8d2800482af4454002414f89c200120a5c4e30009051e3b58004828b139400241438ef600120a0c781000904f63b38004827713f4002413589f60012099c4f9000904a626780048227093c7f9410d8a0206c43179042820f37643158dcc820b051400240df9d46037c3f540f1873e0f82076c0ed258235da076c127024a39f2073c7c5059103968598004808f1c1402340d98296200a068c92b1871033e1d3815481930bdc18a833f270a1fcc24c86f6818f0fc4273823481730d9442f8fb3049e3eda05bc1050535026641a81db0a8e3c3204bc261042a3672049cd9f05023f52042c281049e35f40be8d8c80f30a04136824f1b6901de03b8d2104c22fea03bc281042a2ffa039cbed01d901a61bb8ece80b30004131403d807a2e44065800100b2093c7e58f4502fa3e4a02cc00103b60abc0e6403d807a093c136902080a310340d640299fea01ec6d4401b803636dc13d901c803701ec1348dc08013051c004401794c603f45934001812e000400b801a8003014401480590212032444d8017012e00040e680c3144228040a08a1e80b3039404b801700a200a4107805909ca1d9c1d98c81113a024c50085090aae287a02cc097002e283400b80e5012e231c00080510052083c0f281cd1436287c26585bb1801014600b8097141a123450e401b81b2278a00bc0290036035c02c80d100d2006c17580d100d20144014801b01ae08bc07280d90002083c03980b100ee01e4154833b0fe225f49be829d073e193c51a8951002d01e602880010b82073203bc01b0052035c00080d900a201cc5048a0701ca006c117886101e101ce08389ea80d30344014801b00d20324039864518fd01ce034825d000234943aa4069819e032400d822f0052193c000825d1a4a191c3bd80510b5a01a409e80e3050e08546c880991ba207cc57e40518052138400d800100a213f4326864f01a20974692835480a300a400d80c909f601443208c7e80a3032406c805113c2210412b4051803608bc072805100321e4c00080b101a20324107833b1082095c4b980c71b96093c10a8dbb213e373a028c0d1019201448018dad10820a02028c0d9057e0b04006839f0109006e068807324de09742cc807301a2097400d870524de014402c80010bde044c0734073805203442708073096a04ec03b813302c621a203bc001005201cc25a813b1a4a0344028805902ae138407280d9041e01e403b80b705861fc468380a50032186c42a8599122d01e6068800100a201642f78157052201a46e58dcf04da390c6e240738052032487d839f01a2014402c815704ae01cc2a089ff00f2) (ReplayFast.packedGroup 6 0x5dc02e814b00ea001c1d1802d00620eb402383ab0a9e31bc00940318a8e0e32016c513232900960008025006e0594010814b00ea018c1d0804707020e7c02e83f100a236ac06d835d0096038406e844b020a06740188077016a28dc034802d01fe00ea03bc5e5021d012e170814b006e008403a80630706004402e80a700b5009601b81650042052c03a80630742011c1c1838107e204a4061805101b600943318665049a0044025863f014e05da025c14b004200dc03a806301860fc4094805107420e040128663008e036c332824d0095009601281550ca901d68c2819b1c85018e0008021006e0174031837700ea01dc1408f311b0101de7cd818316f501d60318215031e2dea031c0970125017602e8f20806f04a485380cb04ba07940108165029615b43249175036600da010c129035a06c401081e5214e018c61780bf07c501a60718d7906ee18cc2504021835a03140948021036206b40b280a30c8615042b490f10b2a054c0da838301762fe40504021825a04bc01085ad03ca04a4799803f00220fc40484063835a04a485380bf036d01460968298808f054c1c0808280370f8c00d403b841e01a2011c5132675005600a800b0012163c00081c302e201dc07787031d52059c7e14015808e00ec005858f002a04140d34015808e1ea420c803b0046002c2c6856900a21bfc38281350266018c1ef83dd20a2032c062807510da169c00a824d184901ee97d887880eb09fc06f40638e0a002c000806307c62adc73f842504cd018e0008d25156d0146082800b00023fac80b870300a20f7c6928dd703123d9a028cadf12e500ee023800b0012163c01d85f500c6008c028406380ea018c4f5405180a2057c023800b0b1e00ec2fa83130162490419f87f10fe6419443e91e3014a21a42f58bca80a3002c01d858f008e1ea437c870500a1018e17789ed02561f5a028c00900a200042fa80b3069a018c0588937014a49047dd8223178d01462fa82a100a202c449b81a3145e282c2848a3480a327ac17789df13ce27b4296899e808f002c004858f007615a42fa80cd00f602340238105073e01444b6806393c604fc4f640518f260144031896712f225c410b850880c70bdc49b8a2f114e282a028ca1f12fa04fc51a4047801600242c680470e0a1c0c37e815f00a20ae42d5825480a3011c382815f0dfa1c0c005858d000248d40ce40478ad2033403d81bf008e01440458ac321c624d2028c1a1011e002a023c1a10ad20334005858f00f602340df808f0dfe1be410e800b0b1a000402880ef26aa011c169806303ce0952028c0c10dfe1be40d0800b0b1a0004182820305b601440ce407b8ad203340df800b0b1e00ec000806d019615a40ed808502de01ec30e4091815a074a047c00100b6076c0ee84251c6e0f8a046c00107c62a1c045809880e702f474e8e9f1d4211d471640599ec2051c0a2801f02fe04ec25381bb0c12498c0e592b91ea60c340008119018a0afc0f8805900e6120c5938b31183a2ce2039c10301fa005c4b98c1d1509016652f88c31505007e0a1801f0b1e016200fc01f0002050c86d858f00e606f200fc143011a057c00f80010286436c04681990bea16b4047810901d602540648a1508f6287a047c143046e0ad486d81bd0a8a02aa046c143011a163c00090db011e151c078408f800206640a190db03be0424048911c811b052c082819b011a042400081990bea023c048809b146a287c3d5897c8137050c048808f000206642fa90db0b5a002404d80c9013a05ac531409d8f56278a04dc091012b13dc5104091800205cc0a1858f17da066486d800902be0a140ca88790ae230c415c408f8002050c0cc85f521b616b4004810913b2276c06489c8811b04240a1800121b6066464d8521223a1b942a28194810f14ec0738178810b076c7148d5880f706940ee403783ca03940e780c1006d01de0ad87a9011901be1fa801480b700040694051a68601ba01ec14f027500e60a58426806b18cc45840338ace015c088401382c6036c01f91950a26143c44f400b8016004c01c8411019606e2016cb61275e2c12005c0130002002c0698083007e3ea48ca8867035a05dc289807701b60d8c204814b07560142005c0c1000200b4030811f084a0024009814b0166107c0e380330252058c0dc800b010612fc9af83a9046a03cc22380310bca095c0d189e08067004c000909f038a4ea4057809c805b030400980a30a820e2400980a30a8206c40b1816505ca18f42b485a3005200540a2813d02fe05d485140298002464c5fc40138052016c01a856d04ae00b401980c5002600f472c4035805a00cc00d80c51cca09a472f402d806600b4000824f050200d400d81511ab610946de862b013900d6136824f00b600cc12b80c51cba15b401a803d1cad016e019825d00b6093c10a80c51cc1016e12e8033018a057201bc91102ed00ce0198029805a09742cc80290e0a0242019c095010a004c0198087011e016c134807b006e012202dc02d1d56048c7fa8ef7020a016c2cc408f812a02140098033010e2e4403d8048810f095c00081f30ada00f47db4037806e2e448a28eb102463bea03dc17d00f5016e382805b0a6100ce0fa805d000200ca042c0850027004c6124035806a44f2042c001010a07d402e8032810b09b4127802d00f6))) (q (q (ReplayFast.packedGroup 6 0x4142468972803704140124015820a00540128978802b0414007897d001225b4129800712e2040486a40138586086c8dc89ae8023002c14b8a2e801b1dfc00780b08007000c006805f0359003600181ad001a041408b80e10002000c02880a30252030409c81b100523cca006c01b0016000c1c1800d10f24634070821f03c60042001c01b00160074082800b0236003408280a3001621e48c6815f00061c1426a80228007003400d8835002a00043f180030312049c741400d801a04d4019400d801a00840098465029e017c051801b0a82002c4758153020a214425f8a87226a1b4403740138026002a010c00d0016006c00ec05b007e2a1a006c1ad0146006c2a0800b11d6054c0d7800100be00ea001c1050146000c006829f0dfa011a006c0030146002c00e80210c860032010c02100150076001801d0047002c5f28021836200e48c6811a803b028c0058705001b00344938165150d0056021807b0039004e0ea8a868007369c0518003001600046c5856700ae067c08880b71b5e187c1fc80150041000e00180450025000e06580c50016004c1ef802f0002008c7058e1d1bbe3814029856703d20a6c405880d212e44dc04f800302fa009c01b8e1480470314005801307be001401780231cbe392c015856700ae0a6c4059097004e39ac410842a8047002c029803d05360a542af8567006a11647ce86f90c86008c437403d80e2002c000880b101a425c89b809f03d6208402081e91f8e00f47ed404180163e3c7cf803d8056009e227803c8027002c05180cb018a2bdc1f08105005e012c0099001005e041400583e101462bdc06280cb0096004c0008fb7005e041400583e101462bdc06280cb0096004c0c28f80802700040098e0b1c4206147024013801600040138fd51cce014c0388f9b0ace004a013c00b000215640248e511dc6014c038829b101e204c411851b00023dcc0a6800b00d643340208fdb222e3a5c22982a3004e11643ce80d5022d01260c5804f00920104026404f804e1564005818b030a01242a7816d0356392c02980710536202c3d3807e809b0614748404b8146032c062800b07c200bc000805508ba048c14a880d102244dc424804f0092012c86680411d6e3a5c75a8e2f1bca1bbc297855900e20b5410c809e809700bc05180c50196013c024800b00aa117414a88111092203489b81230096013403990011cb2385413b855900e2447c803809f0a5e086416a404f82b2000428d404d80023eda022c0450035012e03380a30036019c022c54100020e4c02280070721011e00482be805f00bc6e0801b024a049c023402f805e40cc0008fcf030a3e5a023cefb00ca3ac2017c00b000a0f7c80e8ffd0e0a012c7588f97008e00bc02488050a8605bc138886304a240dc0918efb009a40e467f829f02820afa026c65f0dd62d0a025cffd1e4e0124023c0011f9e05f47cb402f80023f3c005817d00923ff40b78f2704e23ac481b802f08a200f629b82c88077014406d40378092433471240358ace158c7d0400d82be002401e800d10f21bf415f40058016011c002904300023f740c28fa2800b031400281d880270a6c0f49190800b002c03680c5006e438c0028ebb0196389c013803b00e20f6c81683ff08a202041624005801601b408280c5006e438c07b803b01960024000803503b20f6c0258059003e196401285f50842495c00289ed0efe49040788013175d012e026863301d20634000842102ca04ec02581610bde3c342a48120809b002c0008e1100ba3f3201ace9b006a11d41ed8eb280770314026803b1cdd0136005804787ba011a01dc001018a39b4065800b0aee00ec1ed81d88097000432d810d140a012c1ff80612059012e70f83fd1c5500d67578ebb006a379a01dce6f1caa378401a8e62806700cc000803b00963f7201dc1250062049c051801b0a82002c000804f1d363acc749804d033e159c01d86310221013e032801a80773b0401d8ebe8097060c7d140338016028c00d85410002368c0258d971b8e00cc6e6403b8c7a00ea025cdcd0c3e041c3188dd7007706440b081291e1900de0ec800b07ba000406580371c4e38440c28e06806f002c1ee83db000200c40628037208640b47f28e6f00560ffc0388fa7009e05340f4807d09fe0a9403c87fe806f002c1ee83db01960004018803702460314004803b00960632030c415140a052445884032091012e1ee8165009600ac02e8eb900c2412408681ee80c306440b080ef237a17bc128826f209a06ac024844f010d01761ff80d90f61012e1ed804a8077000430f801f058200ec458804b9f9a06147ca403b80023f7475c826f0a3900de8078e1b20123fec00080351f8500c677f803b1df2059401b803101463bf47808001018a3ba423a8e3280633c04025803b1df20f6c018404b8096059401d80371df1012e01d8ef91e02097c1398d7700ba3bf201dc03b00023ba400580cb1bde012c1ee80351e01012e01d8047818a076201dc0011dd235dc1b9825d01da24d479381891da500de0a5813b10be15040ab804301d900c66bb81871dbd00b6295896c804b0784004896d12fa00b44b98025062a3072016c00b00b225fa012c97b003e002a010cdab202a034200bc11d002d004e50e88c7183a287a003c021006e009400383a3232a008401b802500c2) (ReplayFast.packedGroup 4 0x4001810b0032007451a400380220054001927d20d203d2001c0210002042c50f40018006008400040038012004c00087210f0a0012000c011002600540048001103607340078785146228d497a8005143d000600987f10fee1e840008023000600745194023829e00540048785146a057c68340038026008c00780028047001c00e8a0a800700440e682210b7a008c005839f24b22b1c0628002804700442fa857d0c69000600a87f120d249f48328011002604140008a1f04ca003c8f280b111aa269a009c011002a006c0bf8023143e490493e80b120d21fc40094023803600860088007020a00843f887f320d221f442781c0804322cc00a401b801608b400d4011802a00244f38313004228ac008817f145a307450840118012008428389e7002a0c4c00840218012279c01089c1004628bc0858a2d0cce2842011c019143611ec5084021804200244f380150626006400840218012279c0b88a2d05ee00549208a1a800b0014005839f000604c200bc009020a00640c9813d002e0464018401b80160e7c00d8021175a031400181f7158d00860028032803b005434c800a8037002c116839f216e1b5c5d18bad231a144c0eb4015820a25cc003800912da25c42648015039a006c4bc847b015200744bd8019021625fc044897c803b)) (q (ReplayFast.packedGroup 2 0x27a497a801d13c5000600380090002277c0088015020a002c00189ed06420a5c4f1802d10a64bd4955925712521edc4f489c90bea267c43e810b065602cc4f5820910560732001c0010012005c4f480030906278a001c001002e006a000c011002a001c000800300320014007850d1415003e00e8002800b) (q (ReplayFast.packedGroup 1 0x14003924125ea0032003c0050016000402c848d141a007450b40058016000400f80591466284c23d801d1439000e0058001003e016400a800913da) (ReplayFast.packedGroup 0 0x6002c0008059002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30089 : (runProg 6 (evenMask 217) (s30089,get4 s30089 0) p30089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h20 h28 h44 h64 h72 h76 h78 h80 h83 h84 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R (R Z7706 u28 28) u104 104),(R u1 Z3 1)⟩,⟨Z1190,(R (R Z5159 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1940,Z6008,Z1940,Z1940⟩,⟨Z2815,(R Z6959 u83 83),Z2815,Z2815⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3876,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1358,Z5298,Z1358,Z1358⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6378,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2967,Z7203,Z2967,Z2967⟩⟩,⟨⟨(R u12 Z520 12),Z4362,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1528 93),(R Z5568 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2492 49),Z6548,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3091,(R Z7387 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z5088 u14 14) u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1750,Z5776,Z1750,Z1750⟩,⟨Z2649,Z6800,Z2649,Z2649⟩,⟨Z3310,(R (R (R Z7580 u28 28) u83 83) u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z7736,Z35⟩,⟨Z1216,(R (R Z5182 u14 14) u78 78),Z1216,Z1216⟩,⟨(R u103 Z2020 103),Z6054,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2841,(R Z7010 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4138 u14 14) u78 78),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1402,Z5441,Z1402,Z1402⟩,⟨(R u45 Z2312 45),(R (R Z6418 u83 83) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2997 u106 106),(R Z7242 u28 28),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u12 Z567 12),Z4458,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1569 29),Z5643,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),(R Z6606 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3158,(R Z7504 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5105 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1797 103),Z5810,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2705,Z6826,Z2705,Z2705⟩,⟨Z3335,(R (R Z7610 u83 83) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R Z7804 u104 104),(R u65 Z69 65)⟩,⟨(R u29 Z1267 29),Z5220,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6132,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2870,Z7089,Z2870,Z2870⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4172 u14 14) u78 78),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5489 u106 106),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2329,Z6458,Z2329,Z2329⟩,⟨Z3030,(R Z7289 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z776,Z4550,Z776,Z776⟩,⟨(R (R Z1630 u16 16) u64 64),Z5708,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6676,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3233 u64 64),(R Z7523 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1122,(R (R Z5123 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u44 Z1826 44),(R Z5852 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2754,(R Z6848 u104 104),Z2754,Z2754⟩,⟨Z3488,(R Z7641 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1335,Z5258,Z1335,Z1335⟩,⟨Z2209,Z6210,Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z7131,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4238,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1492 93),Z5533,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),(R Z6496 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3049,(R Z7332 u28 28),Z3049,Z3049⟩⟩,⟨⟨Z908,Z4705,Z908,Z908⟩,⟨Z1654,Z5739,Z1654,Z1654⟩,⟨(R u49 Z2588 49),(R Z6751 u83 83),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3293,Z7555,Z3293,Z3293⟩⟩,⟨⟨Z1147,(R (R (R Z5141 u14 14) u78 78) u106 106),Z1147,Z1147⟩,⟨(R (R Z1865 u104 104) u108 108),Z5966,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2777,(R Z6900 u64 64),Z2777,Z2777⟩,⟨Z3572,Z7674,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u65 Z20 65)⟩,⟨Z1198,(R (R Z5163 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1957,Z6016,Z1957,Z1957⟩,⟨(R u103 Z2821 103),(R Z6971 u28 28),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 Z277 72),Z3881,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1376,Z5303,Z1376,Z1376⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6386,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2972,(R Z7214 u64 64),Z2972,Z2972⟩⟩,⟨⟨Z551,Z4376,Z551,Z551⟩,⟨(R u93 Z1535 93),Z5578,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2498 49),Z6556,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3100,(R Z7491 u83 83),Z3100,Z3100⟩⟩,⟨⟨(R u20 Z1001 20),(R (R Z5092 u14 14) u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1759 u106 106),Z5784,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2665,(R Z6806 u83 83),Z2665,Z2665⟩,⟨Z3314,(R (R Z7586 u28 28) u83 83),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R Z7743 u104 104),(R u1 Z41 1)⟩,⟨Z1231,(R (R Z5186 u14 14) u78 78),Z1231,Z1231⟩,⟨(R (R u103 Z2025 103) u104 104),Z6068,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2847,Z7029,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4151 u14 14) u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1409,(R Z5457 u106 106),Z1409,Z1409⟩,⟨(R u109 Z2316 109),(R Z6430 u83 83),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3005,(R (R Z7247 u28 28) u64 64),Z3005,Z3005⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4502,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1583 93),Z5662,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2521 113),(R Z6616 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3182 u64 64),Z7509,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1091,(R (R Z5110 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u103 Z1808 103),(R Z5838 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2720 113),(R (R Z6831 u28 28) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3375,(R Z7625 u83 83),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R (R Z7811 u64 64) u104 104),Z88⟩,⟨(R u93 Z1292 93),(R Z5228 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z6152,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2877,(R Z7095 u83 83),Z2877,Z2877⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R Z4182 u14 14) u78 78),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u29 Z1473 29),Z5500,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),Z6470,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3034,(R Z7309 u28 28),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4565,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1639,Z5714,Z1639,Z1639⟩,⟨(R u113 Z2555 113),Z6704,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3242,(R Z7531 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z1131,(R (R Z5127 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1831,Z5861,Z1831,Z1831⟩,⟨Z2762,(R Z6857 u104 104),Z2762,Z2762⟩,⟨Z3505,Z7646,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3852,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1344,Z5267,Z1344,Z1344⟩,⟨Z2235,(R Z6232 u64 64),Z2235,Z2235⟩,⟨(R u113 Z2939 113),(R Z7148 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4314,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1496 93),Z5540,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),(R Z6512 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3054,(R Z7342 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5060 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5744,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R Z6756 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3297,(R Z7563 u64 64),Z3297,Z3297⟩⟩,⟨⟨Z1154,(R (R Z5145 u14 14) u78 78),Z1154,Z1154⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5980 u83 83),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2781,Z6918,Z2781,Z2781⟩,⟨Z3589,Z7680,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R Z7723 u28 28),(R u65 Z24 65)⟩,⟨(R u20 Z1202 20),(R (R (R Z5174 u14 14) u78 78) u106 106),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z1971 u104 104),(R Z6026 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2828,(R Z6981 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z292,Z3885,Z292,Z292⟩,⟨(R Z1383 u28 28),Z5310,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6400 u64 64),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2983,(R (R Z7219 u83 83) u104 104),Z2983,Z2983⟩⟩,⟨⟨Z557,Z4410,Z557,Z557⟩,⟨(R u29 Z1555 29),Z5585,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z6572 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3104 u108 108),(R Z7496 u83 83),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R (R u20 Z1011 20) u28 28),(R (R Z5097 u14 14) u78 78),(R (R u20 Z1011 20) u28 28),(R (R u20 Z1011 20) u28 28)⟩,⟨(R Z1763 u106 106),(R Z5798 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2675,(R Z6812 u83 83),Z2675,Z2675⟩,⟨Z3318,(R Z7591 u83 83),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R Z7762 u64 64),(R u1 Z45 1)⟩,⟨(R u72 Z1241 72),(R (R Z5190 u14 14) u78 78),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u103 Z2029 103),Z6080,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2856,Z7054,Z2856,Z2856⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R (R Z4156 u14 14) u78 78),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1440,Z5464,Z1440,Z1440⟩,⟨(R u109 Z2320 109),(R Z6438 u83 83),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3017,(R Z7257 u104 104),Z3017,Z3017⟩⟩,⟨⟨Z724,(R Z4526 u106 106),Z724,Z724⟩,⟨(R u93 Z1593 93),(R Z5687 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3198,(R Z7513 u28 28),Z3198,Z3198⟩⟩,⟨⟨Z1108,(R (R Z5114 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1818,(R Z5843 u106 106),Z1818,Z1818⟩,⟨Z2737,(R Z6836 u28 28),Z2737,Z2737⟩,⟨Z3385,(R (R Z7632 u64 64) u83 83),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,Z7835,(R u1 Z100 1)⟩,⟨Z1307,Z5233,Z1307,Z1307⟩,⟨(R u44 Z2151 44),(R Z6182 u83 83),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2887 u104 104),(R Z7110 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z4187 u14 14) u78 78),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u93 Z1484 93),Z5508,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),Z6478,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3041,Z7318,Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4596 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1644 80),Z5720,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2574,Z6725,Z2574,Z2574⟩,⟨Z3255,(R Z7540 u104 104),Z3255,Z3255⟩⟩,⟨⟨Z1136,(R (R Z5132 u14 14) u78 78),Z1136,Z1136⟩,⟨(R u44 Z1835 44),Z5868,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2769,Z6870,Z2769,Z2769⟩,⟨Z3528,Z7654,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1348,Z5276,Z1348,Z1348⟩,⟨(R Z2239 u108 108),(R Z6352 u83 83),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2952,Z7165,Z2952,Z2952⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4334,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1500,Z5545,Z1500,Z1500⟩,⟨(R u109 Z2424 109),(R Z6522 u28 28),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7348 u28 28),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z934,(R (R Z5064 u14 14) u78 78),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5754 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6768 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3301,(R Z7568 u83 83),Z3301,Z3301⟩⟩,⟨⟨Z1160,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1160,Z1160⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5988 u28 28),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2785,(R Z6946 u83 83),Z2785,Z2785⟩,⟨Z3614,(R Z7687 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3689,(R (R Z7729 u28 28) u64 64),(R u65 Z28 65)⟩,⟨(R u20 Z1208 20),(R (R Z5178 u14 14) u78 78),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1975,Z6046,Z1975,Z1975⟩,⟨(R u103 Z2832 103),(R Z6987 u28 28),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z317,(R (R Z4124 u14 14) u78 78),Z317,Z317⟩,⟨Z1390,Z5426,Z1390,Z1390⟩,⟨(R u45 Z2297 45),(R (R Z6408 u28 28) u83 83),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2993 u106 106),Z7232,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R Z561 u76 76),Z4446,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1565 29),(R Z5633 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z6588,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7500 u64 64) u83 83),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z5101 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1788 u39 39),Z5802,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2679 u84 84),(R Z6818 u28 28),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3325,(R (R Z7604 u64 64) u83 83),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R Z7774 u104 104),(R u65 Z65 65)⟩,⟨(R Z1249 u84 84),Z5211,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2047,Z6096,Z2047,Z2047⟩,⟨(R Z2865 u64 64),(R Z7084 u28 28),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4167 u14 14) u78 78),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5474 u106 106),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2324 109),(R Z6450 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3023,(R (R Z7271 u64 64) u104 104),Z3023,Z3023⟩⟩,⟨⟨(R Z748 u16 16),Z4534,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,Z5696,Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z6664,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3207,(R Z7519 u28 28),Z3207,Z3207⟩⟩,⟨⟨Z1117,(R (R Z5118 u14 14) u78 78),Z1117,Z1117⟩,⟨Z1822,(R Z5848 u106 106),Z1822,Z1822⟩,⟨Z2748,Z6842,Z2748,Z2748⟩,⟨Z3463,(R Z7637 u28 28),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R Z7847 u64 64),(R u65 Z115 65)⟩,⟨(R Z1328 u28 28),Z5248,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2189,(R Z6189 u28 28),Z2189,Z2189⟩,⟨(R Z2891 u104 104),(R (R Z7120 u28 28) u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4200,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),Z5527,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z6486,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3045,(R Z7322 u83 83),Z3045,Z3045⟩⟩,⟨⟨Z883,Z4614,Z883,Z883⟩,⟨(R u80 Z1649 80),(R Z5732 u106 106),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2578 49),Z6736,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3261,(R Z7544 u104 104),Z3261,Z3261⟩⟩,⟨⟨Z1143,(R (R Z5136 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1847,Z5956,Z1847,Z1847⟩,⟨Z2773,(R Z6880 u64 64),Z2773,Z2773⟩,⟨Z3540,(R Z7663 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1354,Z5284,Z1354,Z1354⟩,⟨(R u44 Z2245 44),(R Z6360 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2962,(R Z7177 u28 28),Z2962,Z2962⟩⟩,⟨⟨(R u12 Z513 12),Z4350,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1505 29),Z5554,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2471 80),Z6536,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3083,(R Z7361 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u20 Z945 20),(R (R Z5069 u14 14) u78 78),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1734,(R Z5771 u106 106),Z1734,Z1734⟩,⟨(R u20 Z2641 20),Z6794,(R u20 Z2641 20),(R u20 Z2641 20)⟩,⟨Z3305,(R Z7575 u83 83),Z3305,Z3305⟩⟩,⟨⟨Z1171,(R (R Z5154 u14 14) u78 78),Z1171,Z1171⟩,⟨Z1924,Z5996,Z1924,Z1924⟩,⟨Z2792,Z6950,Z2792,Z2792⟩,⟨Z3618,(R Z7692 u28 28),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R (R Z7707 u28 28) u104 104),(R u1 Z4 1)⟩,⟨(R Z1195 u83 83),(R (R Z5160 u14 14) u78 78),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z1943,Z6010,Z1943,Z1943⟩,⟨(R u103 Z2816 103),(R (R Z6960 u28 28) u83 83),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z270 u8 8),Z3877,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1359,Z5300,Z1359,Z1359⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6380,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2968,(R Z7204 u28 28),Z2968,Z2968⟩⟩,⟨⟨(R u12 Z522 12),Z4366,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1530 93),Z5572,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2494 49),Z6550,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3093,(R Z7391 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z5089 u14 14) u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1751,Z5777,Z1751,Z1751⟩,⟨Z2659,Z6801,Z2659,Z2659⟩,⟨Z3311,(R (R Z7582 u28 28) u83 83),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,Z7737,(R u1 Z36 1)⟩,⟨(R u20 Z1219 20),(R (R Z5183 u14 14) u78 78),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2021 103),Z6056,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2843,(R Z7011 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4142 u14 14) u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1405,Z5443,Z1405,Z1405⟩,⟨(R u109 Z2313 109),(R (R Z6420 u83 83) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2998 u106 106),(R Z7243 u28 28),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4470,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1580 93),Z5644,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),(R Z6608 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3179 u64 64),Z7506,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5106 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1798 103),Z5811,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2708 113),(R Z6828 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3339,(R (R (R Z7611 u64 64) u83 83) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R (R Z7807 u64 64) u104 104),(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),Z5224,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,(R Z6140 u104 104),Z2083,Z2083⟩,⟨Z2871,Z7090,Z2871,Z2871⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4174 u14 14) u78 78),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u29 Z1468 29),(R Z5490 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z6460,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3031,(R Z7291 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4551,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5710 u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),Z6680,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3234 u64 64),Z7525,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1125,(R (R Z5124 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u44 Z1827 44),Z5854,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2756,Z6850,Z2756,Z2756⟩,⟨Z3493,(R (R Z7642 u28 28) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1336,Z5262,Z1336,Z1336⟩,⟨Z2230,Z6212,Z2230,Z2230⟩,⟨(R u113 Z2927 113),(R Z7136 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z455,Z4242,Z455,Z455⟩,⟨(R u93 Z1493 93),(R Z5535 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6500 u28 28),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3050,(R Z7335 u104 104),Z3050,Z3050⟩⟩,⟨⟨Z926,Z4714,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5740,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),Z6752,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3294,(R Z7556 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z1148,(R (R Z5142 u14 14) u78 78),Z1148,Z1148⟩,⟨(R (R Z1866 u104 104) u108 108),Z5974,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2778,(R Z6904 u83 83),Z2778,Z2778⟩,⟨Z3574,Z7675,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R Z7718 u28 28),(R u65 Z21 65)⟩,⟨(R Z1199 u83 83),(R (R Z5164 u14 14) u78 78),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z1967,Z6018,Z1967,Z1967⟩,⟨Z2822,(R Z6974 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z285 72),Z3882,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1380,Z5304,Z1380,Z1380⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6388,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2973,(R Z7215 u83 83),Z2973,Z2973⟩⟩,⟨⟨Z554,Z4378,Z554,Z554⟩,⟨(R Z1552 u78 78),Z5579,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2499 49),Z6560,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3101 u108 108),(R Z7492 u83 83),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z5093 u14 14) u78 78),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1760 u106 106),Z5786,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,(R (R Z6807 u28 28) u83 83),Z2666,Z2666⟩,⟨Z3315,(R (R (R Z7587 u28 28) u64 64) u83 83),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R (R Z7747 u64 64) u104 104),(R u1 Z42 1)⟩,⟨(R u72 Z1235 72),(R (R Z5187 u14 14) u78 78),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6070 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2850,(R Z7030 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4152 u14 14) u78 78),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1410 u83 83),Z5459,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u109 Z2317 109),(R Z6432 u83 83),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3006,(R Z7249 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4510,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),Z5666,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,(R Z6620 u104 104),Z2522,Z2522⟩,⟨Z3183,Z7510,Z3183,Z3183⟩⟩,⟨⟨Z1095,(R (R Z5111 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u103 Z1809 103),(R Z5840 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2731,(R Z6833 u28 28),Z2731,Z2731⟩,⟨Z3380,(R (R Z7626 u64 64) u83 83),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3801,(R (R Z7814 u64 64) u104 104),(R u1 Z91 1)⟩,⟨(R u93 Z1293 93),Z5229,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),Z6154,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2879,(R (R Z7099 u83 83) u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4183 u14 14) u78 78),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1474 29),Z5501,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z6472,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3035,Z7311,Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4568,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1640 80),Z5715,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2556 113),(R Z6708 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3244,Z7533,Z3244,Z3244⟩⟩,⟨⟨Z1132,(R (R Z5128 u14 14) u78 78),Z1132,Z1132⟩,⟨(R u44 Z1832 44),Z5862,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2763,(R Z6858 u104 104),Z2763,Z2763⟩,⟨Z3506,Z7647,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3854,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1345,(R Z5270 u106 106),Z1345,Z1345⟩,⟨(R Z2236 u108 108),Z6246,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2942,(R Z7149 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4318,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1497 93),Z5541,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R Z6514 u28 28),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u44 Z3055 44),(R Z7343 u28 28),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5061 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5746,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6763 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3298,(R Z7565 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z1155,(R (R Z5146 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1871,Z5982,Z1871,Z1871⟩,⟨Z2782,(R Z6919 u83 83),Z2782,Z2782⟩,⟨Z3591,(R Z7681 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7724 u28 28),(R u65 Z25 65)⟩,⟨Z1203,(R (R (R Z5175 u14 14) u78 78) u106 106),Z1203,Z1203⟩,⟨(R Z1972 u104 104),(R Z6028 u64 64),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2829 103),(R Z6982 u28 28),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z298 u78 78),Z3886,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1384 u28 28),Z5311,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6402 u83 83),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2985,(R (R Z7226 u64 64) u83 83),Z2985,Z2985⟩⟩,⟨⟨Z558,Z4418,Z558,Z558⟩,⟨(R u29 Z1556 29),Z5586,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z6578,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7497 u83 83),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u20 Z1015 20) u28 28),(R (R Z5098 u14 14) u78 78),(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨Z1765,(R Z5799 u106 106),Z1765,Z1765⟩,⟨(R Z2676 u84 84),(R Z6813 u83 83),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3319,(R Z7592 u83 83),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R Z7770 u104 104),(R u65 Z62 65)⟩,⟨Z1242,(R (R Z5191 u14 14) u78 78),Z1242,Z1242⟩,⟨Z2041,Z6082,Z2041,Z2041⟩,⟨Z2859,(R Z7067 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R (R Z4162 u14 14) u78 78) u106 106),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1443,(R Z5466 u106 106),Z1443,Z1443⟩,⟨(R u109 Z2321 109),(R Z6440 u83 83),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3018,(R Z7264 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R Z745 u16 16),(R Z4527 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1594 93),Z5693,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),Z6654,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3201,(R (R Z7514 u28 28) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z1111,(R (R Z5115 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1819,(R Z5845 u106 106),Z1819,Z1819⟩,⟨Z2738,(R (R Z6838 u28 28) u64 64),Z2738,Z2738⟩,⟨Z3390,(R Z7633 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,(R Z7836 u64 64),(R u1 Z101 1)⟩,⟨Z1316,Z5234,Z1316,Z1316⟩,⟨(R u44 Z2152 44),(R Z6184 u83 83),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2888,Z7112,Z2888,Z2888⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R (R Z4188 u14 14) u78 78),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u93 Z1485 93),Z5516,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z6480,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3042,(R Z7319 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4601,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1645,Z5722,Z1645,Z1645⟩,⟨Z2575,(R Z6730 u64 64),Z2575,Z2575⟩,⟨Z3258,(R Z7541 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z1137,(R (R Z5133 u14 14) u78 78),Z1137,Z1137⟩,⟨(R u44 Z1836 44),Z5871,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2770,(R Z6873 u64 64),Z2770,Z2770⟩,⟨Z3531,(R Z7659 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3860,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1349,Z5280,Z1349,Z1349⟩,⟨(R Z2240 u108 108),Z6354,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2953,(R Z7169 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4336,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1501 29),Z5549,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,(R Z6526 u28 28),Z2435,Z2435⟩,⟨Z3079,(R Z7351 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u20 Z941 20),(R (R (R Z5066 u14 14) u78 78) u106 106),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1712,Z5757,Z1712,Z1712⟩,⟨(R u113 Z2615 113),Z6769,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3302,(R (R Z7570 u83 83) u104 104),Z3302,Z3302⟩⟩,⟨⟨Z1167,(R (R Z5151 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5990,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2786,Z6947,Z2786,Z2786⟩,⟨Z3615,(R Z7688 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3690,(R (R Z7731 u28 28) u64 64),(R u65 Z29 65)⟩,⟨Z1210,(R (R Z5179 u14 14) u78 78),Z1210,Z1210⟩,⟨(R Z1976 u104 104),Z6048,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2833 103),(R (R Z6991 u28 28) u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4130 u14 14) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1392,Z5428,Z1392,Z1392⟩,⟨(R u45 Z2301 45),(R Z6410 u83 83),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2994,(R Z7237 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R Z562 u76 76),Z4448,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1566 29),(R Z5634 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z6592,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7501 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z5102 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1789,Z5807,Z1789,Z1789⟩,⟨(R Z2680 u84 84),Z6819,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3326,(R (R Z7606 u83 83) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R (R Z7775 u64 64) u104 104),(R u65 Z66 65)⟩,⟨Z1254,Z5213,Z1254,Z1254⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6118 u83 83),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2866 u64 64),Z7085,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4169 u14 14) u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1462 u76 76),Z5476,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2325 109),(R Z6452 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3026,(R Z7282 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z750,Z4538,Z750,Z750⟩,⟨(R (R Z1627 u16 16) u28 28),Z5697,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2532 49),Z6668,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3208,(R Z7520 u28 28),Z3208,Z3208⟩⟩,⟨⟨Z1118,(R (R (R Z5120 u14 14) u78 78) u106 106),Z1118,Z1118⟩,⟨(R u44 Z1823 44),(R Z5849 u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2749,Z6843,Z2749,Z2749⟩,⟨Z3464,(R Z7638 u28 28),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1329 u28 28),Z5252,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u44 Z2197 44),(R Z6190 u28 28),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2892 u104 104),(R (R Z7127 u28 28) u64 64),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4202,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z5529,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z6488,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3046,(R (R Z7324 u83 83) u104 104),Z3046,Z3046⟩⟩,⟨⟨(R u20 Z894 20),(R Z4652 u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1650,(R Z5733 u106 106),Z1650,Z1650⟩,⟨(R u49 Z2579 49),Z6738,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3263,(R (R Z7545 u64 64) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z1144,(R (R Z5137 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1848,Z5958,Z1848,Z1848⟩,⟨Z2774,(R Z6883 u64 64),Z2774,Z2774⟩,⟨Z3563,(R Z7664 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z244,Z3873,Z244,Z244⟩,⟨Z1355,(R Z5292 u106 106),Z1355,Z1355⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6362,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2963,(R Z7180 u104 104),Z2963,Z2963⟩⟩,⟨⟨(R u12 Z515 12),Z4352,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1507 29),Z5555,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2477 80),(R Z6538 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3085,(R Z7362 u104 104),Z3085,Z3085⟩⟩,⟨⟨Z962,(R (R Z5070 u14 14) u78 78),Z962,Z962⟩,⟨Z1735,(R Z5772 u106 106),Z1735,Z1735⟩,⟨Z2645,(R Z6795 u28 28),Z2645,Z2645⟩,⟨Z3307,(R Z7576 u83 83),Z3307,Z3307⟩⟩,⟨⟨Z1173,(R (R Z5155 u14 14) u78 78),Z1173,Z1173⟩,⟨Z1928,(R Z5998 u104 104),Z1928,Z1928⟩,⟨Z2794,(R Z6951 u104 104),Z2794,Z2794⟩,⟨Z3619,(R (R Z7696 u28 28) u64 64),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R (R Z7708 u28 28) u104 104),(R u1 Z18 1)⟩,⟨(R Z1196 u83 83),(R (R Z5161 u14 14) u78 78),(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨Z1945,Z6012,Z1945,Z1945⟩,⟨Z2818,(R (R Z6963 u83 83) u104 104),Z2818,Z2818⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3879,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1360,Z5301,Z1360,Z1360⟩,⟨(R u44 Z2253 44),Z6382,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2969,(R Z7207 u104 104),Z2969,Z2969⟩⟩,⟨⟨Z531,Z4370,Z531,Z531⟩,⟨(R u93 Z1531 93),Z5573,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),Z6552,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3096,(R Z7489 u83 83),Z3096,Z3096⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z5090 u14 14) u78 78),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1754,Z5778,Z1754,Z1754⟩,⟨Z2660,Z6803,Z2660,Z2660⟩,⟨Z3312,(R (R Z7583 u28 28) u83 83),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R Z7740 u64 64),(R u1 Z39 1)⟩,⟨Z1229,(R (R Z5184 u14 14) u78 78),Z1229,Z1229⟩,⟨(R u103 Z2022 103),Z6062,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2844,(R Z7013 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4146 u14 14) u78 78),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1407 u83 83),Z5449,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2314 109),(R Z6426 u83 83),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,(R Z7244 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4490,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1581 93),Z5646,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R Z6610 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3180 u64 64),Z7507,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1799,Z5813,Z1799,Z1799⟩,⟨(R u113 Z2714 113),(R Z6829 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3341,(R Z7618 u83 83),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R Z7808 u104 104),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),Z5225,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z6148,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2873,Z7091,Z2873,Z2873⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4178 u14 14) u78 78),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1469 29),Z5494,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),(R Z6462 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3032,(R Z7307 u83 83),Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4556,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5711,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),Z6690,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3235 u64 64),Z7526,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1127,(R (R Z5125 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u44 Z1829 44),Z5857,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2757,Z6851,Z2757,Z2757⟩,⟨Z3495,Z7643,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3848,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1341,Z5263,Z1341,Z1341⟩,⟨Z2231,Z6214,Z2231,Z2231⟩,⟨(R u113 Z2933 113),(R Z7137 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z462 12),Z4244,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1494 93),Z5536,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),(R (R Z6504 u28 28) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3051,Z7337,Z3051,Z3051⟩⟩,⟨⟨Z927,(R (R Z5058 u14 14) u78 78),Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5742,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6753 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3295,Z7559,Z3295,Z3295⟩⟩,⟨⟨Z1149,(R (R Z5143 u14 14) u78 78),Z1149,Z1149⟩,⟨(R Z1867 u104 104),Z5976,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2779,(R Z6909 u104 104),Z2779,Z2779⟩,⟨Z3575,(R Z7677 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R Z7719 u28 28),(R u65 Z22 65)⟩,⟨(R Z1200 u83 83),(R (R (R Z5172 u14 14) u78 78) u106 106),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z1968,Z6020,Z1968,Z1968⟩,⟨(R u103 Z2823 103),Z6976,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u72 Z286 72),Z3883,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1381 u28 28),Z5306,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6392,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2976,(R (R Z7216 u28 28) u83 83),Z2976,Z2976⟩⟩,⟨⟨Z555,Z4380,Z555,Z555⟩,⟨Z1553,Z5580,Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z6564,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3102 u108 108),(R (R Z7493 u83 83) u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u20 Z1005 20),(R (R (R Z5095 u14 14) u78 78) u106 106),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1761,Z5787,Z1761,Z1761⟩,⟨Z2668,(R Z6808 u83 83),Z2668,Z2668⟩,⟨Z3316,(R Z7588 u83 83),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R Z7758 u64 64),(R u1 Z43 1)⟩,⟨Z1236,(R (R Z5188 u14 14) u78 78),Z1236,Z1236⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6072 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2852,(R Z7042 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z4154 u14 14) u78 78),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R Z1411 u83 83),Z5460,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u109 Z2318 109),(R Z6434 u83 83),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3009,Z7252,Z3009,Z3009⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4514,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),Z5671,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),(R Z6624 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3195,(R Z7511 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z1096,(R (R Z5112 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u103 Z1810 103),(R Z5841 u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2734,(R Z6834 u28 28),Z2734,Z2734⟩,⟨Z3382,(R (R Z7629 u64 64) u83 83),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R (R Z7816 u64 64) u104 104),(R u1 Z92 1)⟩,⟨(R u93 Z1299 93),Z5230,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2133 u106 106),Z6156,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2881,(R Z7101 u83 83),Z2881,Z2881⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z4184 u14 14) u78 78),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u29 Z1477 29),Z5502,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z6474,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3037,(R Z7312 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4580,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1641,Z5716,Z1641,Z1641⟩,⟨(R u113 Z2557 113),(R Z6718 u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3246,Z7537,Z3246,Z3246⟩⟩,⟨⟨Z1133,(R (R Z5129 u14 14) u78 78),Z1133,Z1133⟩,⟨(R u44 Z1833 44),Z5864,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2764,(R (R Z6862 u64 64) u104 104),Z2764,Z2764⟩,⟨Z3512,(R Z7651 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3855,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1346,Z5271,Z1346,Z1346⟩,⟨(R Z2237 u108 108),(R Z6250 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2946,(R (R Z7151 u64 64) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4322,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1498 93),Z5542,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6516 u28 28),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u44 Z3060 44),(R Z7344 u28 28),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5062 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5748,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6766 u83 83),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3299,(R Z7566 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z1156,(R (R Z5147 u14 14) u78 78),Z1156,Z1156⟩,⟨(R u45 Z1879 45),Z5984,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2783,(R Z6921 u28 28),Z2783,Z2783⟩,⟨Z3596,(R Z7684 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R Z7725 u28 28),(R u65 Z26 65)⟩,⟨Z1205,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1205,Z1205⟩,⟨(R Z1973 u104 104),Z6032,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2830 103),(R (R Z6984 u28 28) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z300,(R (R Z4122 u14 14) u78 78),Z300,Z300⟩,⟨(R Z1385 u28 28),Z5421,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z6404 u83 83),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z2987,(R Z7227 u28 28),Z2987,Z2987⟩⟩,⟨⟨(R Z559 u76 76),Z4422,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1557 29),Z5593,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),Z6580,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7498 u83 83),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1042,(R (R Z5099 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1786 u39 39),(R Z5800 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2677 u84 84),(R Z6815 u83 83),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3320,(R (R Z7596 u64 64) u83 83),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R Z7771 u104 104),(R u65 Z63 65)⟩,⟨(R u72 Z1243 72),(R (R Z5192 u14 14) u78 78),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2042,Z6084,Z2042,Z2042⟩,⟨(R Z2862 u64 64),(R Z7082 u83 83),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4163 u14 14) u78 78) u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1446,Z5467,Z1446,Z1446⟩,⟨(R u109 Z2322 109),(R (R Z6446 u64 64) u83 83),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3020,(R Z7266 u104 104),Z3020,Z3020⟩⟩,⟨⟨(R Z746 u16 16),Z4530,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1595 93),Z5694,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2528 49),Z6656,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3205,(R Z7516 u28 28),Z3205,Z3205⟩⟩,⟨⟨Z1114,(R (R Z5116 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u44 Z1820 44),(R Z5846 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2743,Z6839,Z2743,Z2743⟩,⟨Z3460,(R Z7634 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,Z7844,(R u1 Z103 1)⟩,⟨Z1324,Z5242,Z1324,Z1324⟩,⟨Z2156,Z6186,Z2156,Z2156⟩,⟨(R Z2889 u104 104),(R Z7117 u64 64),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z406,Z4194,Z406,Z406⟩,⟨(R u93 Z1486 93),(R Z5525 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6482,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3043,(R Z7320 u83 83),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4606,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1646 80),Z5723,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2576 49),Z6734,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3259,(R Z7542 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z1140,(R (R Z5134 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1837,Z5872,Z1837,Z1837⟩,⟨Z2771,Z6876,Z2771,Z2771⟩,⟨Z3536,(R Z7661 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1350,Z5281,Z1350,Z1350⟩,⟨Z2241,Z6356,Z2241,Z2241⟩,⟨Z2958,(R Z7175 u83 83),Z2958,Z2958⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4342 u106 106),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1502 29),(R Z5552 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u44 Z2440 44),(R (R Z6530 u28 28) u64 64),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3080,(R (R Z7352 u28 28) u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u20 Z943 20),(R (R Z5067 u14 14) u78 78),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1723,(R Z5769 u106 106),Z1723,Z1723⟩,⟨(R Z2626 u83 83),(R Z6771 u104 104),(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3303,(R Z7572 u83 83),Z3303,Z3303⟩⟩,⟨⟨Z1169,(R (R Z5152 u14 14) u78 78),Z1169,Z1169⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5992,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,(R Z6948 u28 28),Z2787,Z2787⟩,⟨Z3616,(R (R Z7689 u28 28) u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3691,(R Z7733 u104 104),(R u65 Z31 65)⟩,⟨(R u20 Z1212 20),(R (R Z5180 u14 14) u78 78),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2015 103),(R Z6050 u83 83),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2835,(R Z6993 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4132 u14 14) u78 78),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1393,Z5430,Z1393,Z1393⟩,⟨(R u45 Z2304 45),(R Z6412 u83 83),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2995 u106 106),(R Z7239 u28 28),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R Z563 u76 76),Z4450,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1567 29),(R Z5635 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),Z6596,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7502,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z5103 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1791 u39 39),Z5808,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2681,(R Z6821 u104 104),Z2681,Z2681⟩,⟨Z3327,(R (R Z7608 u83 83) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3771,Z7789,(R u65 Z67 65)⟩,⟨(R u29 Z1255 29),Z5217,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6120 u83 83),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2867,Z7086,Z2867,Z2867⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4170 u14 14) u78 78),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5478,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2326 109),Z6454,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3028,Z7285,Z3028,Z3028⟩⟩,⟨⟨(R u80 Z756 80),Z4542,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5700,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6670 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3209,(R (R Z7521 u28 28) u64 64),Z3209,Z3209⟩⟩,⟨⟨Z1119,(R (R Z5121 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1824,(R Z5850 u106 106),Z1824,Z1824⟩,⟨Z2750,Z6844,Z2750,Z2750⟩,⟨Z3465,(R Z7639 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1330 u28 28),Z5253,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u44 Z2198 44),(R Z6191 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2893,Z7128,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z441 65),Z4210,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1490 93),Z5531,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R Z6490 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3047,(R Z7330 u83 83),Z3047,Z3047⟩⟩,⟨⟨(R u20 Z896 20),Z4678,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u80 Z1651 80),(R Z5735 u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2586 49),Z6742,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3291,Z7552,Z3291,Z3291⟩⟩,⟨⟨Z1145,(R (R Z5138 u14 14) u78 78),Z1145,Z1145⟩,⟨Z1854,Z5960,Z1854,Z1854⟩,⟨Z2775,Z6887,Z2775,Z2775⟩,⟨Z3564,(R (R Z7666 u64 64) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1356,(R Z5295 u106 106),Z1356,Z1356⟩,⟨(R u44 Z2247 44),Z6364,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2964,(R Z7187 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u12 Z518 12),Z4354,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1509 29),Z5556,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6540 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3087,(R Z7369 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z5071 u14 14) u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1736,(R Z5773 u106 106),Z1736,Z1736⟩,⟨(R u20 Z2646 20),Z6796,(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3308,(R (R Z7577 u64 64) u83 83),Z3308,Z3308⟩⟩,⟨⟨Z1183,(R (R Z5156 u14 14) u78 78),Z1183,Z1183⟩,⟨Z1936,(R Z6000 u104 104),Z1936,Z1936⟩,⟨Z2796,Z6953,Z2796,Z2796⟩,⟨Z3620,(R (R Z7697 u28 28) u104 104),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R (R Z7709 u28 28) u104 104),(R u65 Z19 65)⟩,⟨(R Z1197 u83 83),(R (R Z5162 u14 14) u78 78),(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨Z1956,Z6014,Z1956,Z1956⟩,⟨(R u103 Z2819 103),(R (R Z6970 u64 64) u83 83),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u72 Z276 72),Z3880,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1375,Z5302,Z1375,Z1375⟩,⟨(R u44 Z2254 44),Z6384,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2970,Z7209,Z2970,Z2970⟩⟩,⟨⟨Z550,Z4374,Z550,Z550⟩,⟨(R u93 Z1533 93),Z5577,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2496 49),Z6554,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3099 u108 108),(R (R Z7490 u28 28) u83 83),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z5091 u14 14) u78 78),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1757,Z5783,Z1757,Z1757⟩,⟨Z2662,(R Z6805 u64 64),Z2662,Z2662⟩,⟨Z3313,(R (R Z7585 u28 28) u83 83),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R Z7742 u104 104),(R u1 Z40 1)⟩,⟨(R u72 Z1230 72),(R (R Z5185 u14 14) u78 78),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6064,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2846,(R Z7026 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4147 u14 14) u78 78),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R Z1408 u83 83),Z5455,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2315 109),(R Z6428 u83 83),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3000,(R Z7246 u28 28),Z3000,Z3000⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4492,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1582 93),Z5657,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),(R Z6612 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3181 u64 64),Z7508,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5109 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1800,Z5816,Z1800,Z1800⟩,⟨(R u113 Z2719 113),(R Z6830 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3373,(R (R Z7622 u64 64) u83 83),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3795,(R Z7810 u104 104),Z87⟩,⟨(R u93 Z1287 93),Z5226,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6150,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2875,(R Z7094 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z4179 u14 14) u78 78),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u29 Z1470 29),Z5499,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),(R Z6464 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3033,Z7308,Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4564 u106 106),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u80 Z1638 80),Z5713,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2554 113),Z6694,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3237,(R Z7530 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z1128,(R (R Z5126 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1830,Z5859,Z1830,Z1830⟩,⟨Z2759,(R Z6855 u64 64),Z2759,Z2759⟩,⟨Z3501,(R Z7644 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3850,Z141,Z141⟩,⟨Z1342,Z5265,Z1342,Z1342⟩,⟨Z2233,Z6218,Z2233,Z2233⟩,⟨(R u113 Z2934 113),(R Z7146 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z473 12),Z4250,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1495 93),Z5537,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6510 u28 28),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3052,Z7341,Z3052,Z3052⟩⟩,⟨⟨Z928,(R (R Z5059 u14 14) u78 78),Z928,Z928⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5743,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),Z6754,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3296,(R Z7560 u64 64),Z3296,Z3296⟩⟩,⟨⟨Z1151,(R (R Z5144 u14 14) u78 78),Z1151,Z1151⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5978 u83 83),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2780,(R Z6916 u64 64),Z2780,Z2780⟩,⟨Z3577,Z7678,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R (R Z7722 u28 28) u64 64),(R u65 Z23 65)⟩,⟨Z1201,(R (R (R Z5173 u14 14) u78 78) u106 106),Z1201,Z1201⟩,⟨Z1969,Z6022,Z1969,Z1969⟩,⟨(R u103 Z2827 103),Z6980,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u72 Z289 72),Z3884,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1382 u28 28),Z5308,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u44 Z2259 44),(R Z6398 u64 64),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2979,(R Z7217 u83 83),Z2979,Z2979⟩⟩,⟨⟨Z556,Z4386,Z556,Z556⟩,⟨(R u29 Z1554 29),Z5584,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R Z6568 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3103 u108 108),(R Z7495 u83 83),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u20 Z1008 20),(R (R Z5096 u14 14) u78 78),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1762 u106 106),(R Z5797 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2671,(R (R Z6810 u83 83) u104 104),Z2671,Z2671⟩,⟨Z3317,(R (R Z7589 u83 83) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,Z7761,(R u1 Z44 1)⟩,⟨(R u72 Z1237 72),(R (R Z5189 u14 14) u78 78),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6078,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2853,(R Z7045 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4155 u14 14) u78 78),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1412 u83 83),Z5463,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 Z2319 109),(R Z6436 u83 83),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3012,(R Z7256 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4518,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),Z5675,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),(R (R Z6625 u64 64) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3196,(R Z7512 u28 28),Z3196,Z3196⟩⟩,⟨⟨Z1107,(R (R Z5113 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1815,(R Z5842 u106 106),Z1815,Z1815⟩,⟨Z2736,(R Z6835 u28 28),Z2736,Z2736⟩,⟨Z3384,(R (R Z7631 u64 64) u83 83),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,Z7833,(R u1 Z99 1)⟩,⟨Z1304,Z5231,Z1304,Z1304⟩,⟨(R u44 Z2150 44),(R Z6168 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2884,(R (R Z7106 u64 64) u83 83),Z2884,Z2884⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z4186 u14 14) u78 78),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u29 Z1483 29),Z5505,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2357 109),Z6476,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3038,Z7314,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4593 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1642 80),(R Z5718 u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2558 113),Z6719,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3247,(R Z7538 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z1134,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1134,Z1134⟩,⟨Z1834,Z5867,Z1834,Z1834⟩,⟨Z2768,Z6869,Z2768,Z2768⟩,⟨Z3527,(R Z7652 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3856,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1347,Z5274,Z1347,Z1347⟩,⟨(R Z2238 u108 108),(R Z6350 u83 83),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2947,(R Z7162 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4326,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1499 93),(R Z5544 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6518 u28 28),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u44 Z3066 44),(R (R Z7345 u28 28) u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5063 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5751,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),Z6767,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3300,(R (R Z7567 u28 28) u83 83),Z3300,Z3300⟩⟩,⟨⟨Z1158,(R (R Z5148 u14 14) u78 78),Z1158,Z1158⟩,⟨(R Z1894 u39 39),(R Z5986 u28 28),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2784,(R Z6931 u64 64),Z2784,Z2784⟩,⟨Z3613,(R Z7686 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R (R Z7726 u28 28) u64 64),(R u65 Z27 65)⟩,⟨(R u20 Z1206 20),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1974 u104 104),Z6034,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2831,(R Z6986 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z314,(R (R Z4123 u14 14) u78 78),Z314,Z314⟩,⟨Z1389,Z5422,Z1389,Z1389⟩,⟨(R u44 Z2263 44),(R (R Z6406 u28 28) u83 83),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2990,(R Z7230 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z560 u76 76),Z4426,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1564 29),Z5606,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z6584,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7499 u83 83),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5100 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1787 u39 39),(R Z5801 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2678 u84 84),(R (R Z6817 u64 64) u83 83),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3321,(R (R Z7597 u83 83) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R Z7773 u104 104),(R u65 Z64 65)⟩,⟨(R u72 Z1247 72),Z5208,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2044,Z6092,Z2044,Z2044⟩,⟨(R Z2864 u64 64),Z7083,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4166 u14 14) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1452,Z5468,Z1452,Z1452⟩,⟨(R u109 Z2323 109),(R (R Z6448 u64 64) u83 83),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3021,(R Z7269 u104 104),Z3021,Z3021⟩⟩,⟨⟨(R Z747 u16 16),Z4531,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1604,Z5695,Z1604,Z1604⟩,⟨(R u49 Z2530 49),Z6660,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3206,(R Z7517 u28 28),Z3206,Z3206⟩⟩,⟨⟨Z1116,(R (R Z5117 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1821,(R Z5847 u106 106),Z1821,Z1821⟩,⟨Z2747,(R Z6840 u104 104),Z2747,Z2747⟩,⟨Z3462,(R (R Z7635 u28 28) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,Z7846,(R u1 Z104 1)⟩,⟨Z1327,Z5247,Z1327,Z1327⟩,⟨Z2161,Z6188,Z2161,Z2161⟩,⟨(R Z2890 u104 104),(R Z7118 u28 28),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u1 Z408 1),Z4198,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1487 93),Z5526,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),Z6484,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3044,(R (R Z7321 u28 28) u83 83),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4608,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1648 80),Z5724,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2577 49),(R Z6735 u83 83),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3260,(R Z7543 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z1142,(R (R Z5135 u14 14) u78 78),Z1142,Z1142⟩,⟨(R u44 Z1838 44),Z5954,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2772,(R Z6877 u64 64),Z2772,Z2772⟩,⟨Z3538,(R Z7662 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,Z5283,Z1353,Z1353⟩,⟨(R u44 Z2243 44),(R Z6358 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2959,Z7176,Z2959,Z2959⟩⟩,⟨⟨Z512,Z4346,Z512,Z512⟩,⟨(R u29 Z1504 29),Z5553,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6532 u28 28) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3082,(R Z7354 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u20 Z944 20),(R (R Z5068 u14 14) u78 78),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1733,(R Z5770 u106 106),Z1733,Z1733⟩,⟨Z2628,(R Z6778 u64 64),Z2628,Z2628⟩,⟨Z3304,(R Z7573 u83 83),Z3304,Z3304⟩⟩,⟨⟨Z1170,(R (R Z5153 u14 14) u78 78),Z1170,Z1170⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5994,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2791,Z6949,Z2791,Z2791⟩,⟨Z3617,(R Z7691 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3694,Z7735,(R u65 Z34 65)⟩,⟨(R u20 Z1214 20),(R (R Z5181 u14 14) u78 78),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2016 103),(R Z6052 u83 83),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2840,(R Z7000 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4134 u14 14) u78 78),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1396,Z5432,Z1396,Z1396⟩,⟨(R u45 Z2305 45),(R Z6416 u83 83),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2996 u106 106),(R (R Z7240 u28 28) u104 104),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z564,Z4454,Z564,Z564⟩,⟨(R u29 Z1568 29),Z5638,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R Z6600 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7503,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5104 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1796 103),Z5809,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2682 49),Z6823,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3333,(R (R Z7609 u83 83) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R Z7803 u104 104),(R u65 Z68 65)⟩,⟨(R u29 Z1266 29),Z5218,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6124,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2868,(R Z7087 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4171 u14 14) u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5480,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2328 109),Z6456,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3029,(R Z7286 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u80 Z758 80),Z4546,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5701,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6672 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3211,Z7522,Z3211,Z3211⟩⟩,⟨⟨Z1121,(R (R Z5122 u14 14) u78 78),Z1121,Z1121⟩,⟨Z1825,(R Z5851 u106 106),Z1825,Z1825⟩,⟨Z2752,(R Z6847 u64 64),Z2752,Z2752⟩,⟨Z3467,(R Z7640 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1333 u28 28),Z5255,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u44 Z2199 44),(R Z6204 u104 104),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u49 Z2895 49),(R Z7129 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4216,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1491 93),Z5532,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),(R Z6492 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3048,(R (R Z7331 u64 64) u83 83),Z3048,Z3048⟩⟩,⟨⟨(R u20 Z897 20),Z4684,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u80 Z1652 80),Z5738,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2587 49),(R Z6747 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3292,Z7553,Z3292,Z3292⟩⟩,⟨⟨Z1146,(R (R Z5139 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1860,Z5962,Z1860,Z1860⟩,⟨Z2776,(R Z6893 u104 104),Z2776,Z2776⟩,⟨Z3566,Z7673,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z3875,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1357,(R Z5297 u106 106),Z1357,Z1357⟩,⟨(R u44 Z2248 44),(R Z6372 u104 104),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2965,(R Z7202 u83 83),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z519 12),Z4358,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1527 93),Z5557,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z6546,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3089,(R (R Z7376 u64 64) u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z5072 u14 14) u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1737,Z5775,Z1737,Z1737⟩,⟨(R u20 Z2647 20),(R Z6798 u104 104),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3309,(R (R Z7578 u28 28) u83 83),Z3309,Z3309⟩⟩,⟨⟨Z1184,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1184,Z1184⟩,⟨Z1937,Z6006,Z1937,Z1937⟩,⟨(R Z2810 u39 39),(R Z6958 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3632,(R (R Z7704 u28 28) u64 64),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30089 ok30089)
