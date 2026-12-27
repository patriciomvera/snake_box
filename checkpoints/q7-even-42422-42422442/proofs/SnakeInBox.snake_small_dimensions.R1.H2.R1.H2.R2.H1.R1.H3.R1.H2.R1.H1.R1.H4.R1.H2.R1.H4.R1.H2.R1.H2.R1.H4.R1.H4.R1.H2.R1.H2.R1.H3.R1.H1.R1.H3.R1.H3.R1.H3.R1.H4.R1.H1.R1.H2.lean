import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s29527 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 123158389833758) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 954875282463490088) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575395639430) (lf 13960085659) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175194343)) (node (node (lf 109962438189188) (lf 123158390112320) (lf 109962438189188) (lf 109962438189188)) (node (lf 97318524510375) (lf 1008911881324724270) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 792723704303091732) (lf 1728595) (lf 1728595)) (lf 135805189939383)) (node (node (lf 99516339626131) (lf 963864888726618140) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 8855301946572114755638) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 130855843856494) (lf 1826911) (lf 1826911)) (lf 3440927)) (node (node (lf 15033680028) (lf 7527055295275178770462) (lf 15033680028) (lf 15033680028)) (node (lf 8389107741) (lf 131954818023502) (lf 8389107741) (lf 8389107741)) (lf 15503777959) (lf 3195235))) (node (node (node (lf 872488965) (lf 918828887084392492) (lf 872488965) (lf 872488965)) (node (lf 8560118005452542083208) (lf 7527082324569524437036) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044949476249731208) (lf 828744803935240200) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16175194345)) (node (node (lf 5167751181) (lf 117661435002915) (lf 5167751181) (lf 5167751181)) (node (lf 8781505959233624260750) (lf 1080980470479323182) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990909030104334484) (lf 1071957876451164182) (lf 990909030104334484) (lf 990909030104334484)) (lf 16980484317)) (node (node (lf 118208171532435) (lf 1008906382558543900) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669479) (lf 117659958624310) (lf 135802102669479) (lf 135802102669479)) (lf 1876131) (lf 3391789)) (node (node (lf 88255274414891845003001860) (lf 900825489194090526) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564847) (lf 117661972922444) (lf 1564847) (lf 1564847)) (lf 1080992019110232232) (lf 3506545))) (node (node (node (lf 13221666949) (lf 123158389964846) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 117661167353900) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 1107986672530669576) (lf 130306155323595) (lf 130306155323595)) (lf 16443662547)) (node (node (lf 2080497671) (lf 15034122435) (lf 2080497671) (lf 2080497671)) (node (lf 7717953587) (lf 9298023803242437673012) (lf 7717953587) (lf 7717953587)) (node (lf 761931) (lf 936857585150640164) (lf 761931) (lf 761931)) (lf 138554573062336)) (node (node (lf 237595) (lf 963882480912924700) (lf 237595) (lf 237595)) (node (lf 101717107974313) (lf 117661167517760) (lf 101717107974313) (lf 101717107974313)) (lf 7852564549) (lf 3473723)) (node (node (lf 30239724216359) (lf 954875281792401438) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 138552827412558) (lf 581699) (lf 581699)) (lf 62129722466349) (lf 711654507528044572))) (node (node (node (lf 11208351879) (lf 100060793167926) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 1080980470345105452) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 936839991487938574) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104664461493)) (node (node (lf 18253725708) (lf 1135039058432458864) (lf 18253725708) (lf 18253725708)) (node (lf 11363716799950764670996) (lf 1080962874132250676) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1728667) (lf 127555698294888) (lf 1728667) (lf 1728667)) (lf 3440913)) (node (node (lf 1302559) (lf 1135030261869674524) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 123159530963008) (lf 1564851) (lf 1564851)) (lf 7047274567) (lf 3293511)) (node (node (lf 8486322024707362447522) (lf 1135024764445753374) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111478853765) (lf 101165472743432) (lf 117111478853765) (lf 117111478853765)) (lf 139104127393965) (lf 1080949679992627228)))) (node (node (node (node (lf 1335429) (lf 1134993975838007326) (lf 1335429) (lf 1335429)) (node (lf 97318121808009) (lf 1134999473396236328) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035271) (lf 134152231018612) (lf 128107132035271) (lf 128107132035271)) (lf 16040911023)) (node (node (lf 13624254603) (lf 1135012667535679552) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 1080973873409556526) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 101166882127892) (lf 14295916691) (lf 14295916691)) (lf 974953)) (node (node (lf 117108525670533) (lf 900815593455075356) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437260579116744491030) (lf 116561655808054) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101321375) (lf 1108013064030961768) (lf 15101321375) (lf 15101321375)) (lf 3178789)) (node (node (lf 303139) (lf 8855220868584682405918) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 131955624050800) (lf 4362592287) (lf 4362592287)) (lf 7584161833) (lf 3211625))) (node (node (node (lf 4630618117) (lf 116559775817772) (lf 4630618117) (lf 4630618117)) (node (lf 3154485291) (lf 9297978762848117375020) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 936838891573641224) (lf 15772262603) (lf 15772262603)) (lf 16175194289)) (node (node (lf 112711552835723) (lf 1080976068271767619) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030849705) (lf 1080987067549089838) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098999269653250196) (lf 936839992964333604) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2023615)) (node (node (lf 118209782210711) (lf 954868684588318748) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418967) (lf 117661972742198) (lf 135801968418967) (lf 135801968418967)) (lf 1892515) (lf 3359023)) (node (node (lf 125905692598437) (lf 963875883977277470) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028284) (lf 123159665279052) (lf 175926223028284) (lf 175926223028284)) (lf 15906726091) (lf 3449251))) (node (node (node (lf 1543577607) (lf 918833290969448500) (lf 1543577607) (lf 1543577607)) (node (lf 11068316684945203691532) (lf 918828887218683948) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886871693) (lf 101166882062348) (lf 130305886871693) (lf 130305886871693)) (lf 16309182643)) (node (node (lf 43433863667727) (lf 138552693194819) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170899) (lf 117661167419444) (lf 12148170899) (lf 12148170899)) (node (lf 1007711) (lf 1098992669294493732) (lf 1007711) (lf 1007711)) (lf 3350935)) (node (node (lf 1302683) (lf 116558702166044) (lf 1302683) (lf 1302683)) (node (lf 105565532897460) (lf 918839882334961728) (lf 105565532897460) (lf 105565532897460)) (lf 16443580645) (lf 3440961)) (node (node (lf 88859811084653856798556166) (lf 9298077834343338311710) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 15034138836) (lf 1630403) (lf 1630403)) (lf 132507057873101) (lf 109961632309276))) (node (node (node (lf 13356032135) (lf 123158390030390) (lf 13356032135) (lf 13356032135)) (node (lf 1062946280693907620) (lf 1135024765385277484) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12322920480632667160590) (lf 1062946278613024782) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1135041812513980596)) (node (node (lf 12013707411) (lf 954849992890368028) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 1135023666410520628) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369933) (lf 135252279689334) (lf 8389369933) (lf 8389369933)) (lf 3277077)) (node (node (lf 10551960982613777399822) (lf 954855490582806558) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 1080981571198910528) (lf 1466523) (lf 1466523)) (lf 7986798663) (lf 3490125)) (node (node (lf 1384489) (lf 1008900885805629480) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 96766955577364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9298240007368015970476) (lf 810737553727979550)))) (node (node (node (node (lf 1335431) (lf 116559507382312) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 1135023665605214248) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 127555698122856) (lf 114912455598217) (lf 114912455598217)) (lf 1657386792662171752)) (node (node (lf 7453250302387237781643) (lf 14228717763) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 1008918478394589230) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 9002893894868871446548) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2072701)) (node (node (lf 954848892909928580) (lf 954862087518453788) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503480342) (lf 1135017069474971702) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843423) (lf 1108019662711341172) (lf 1843423) (lf 1843423)) (lf 3326245)) (node (node (lf 1368227) (lf 963869286907412510) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 138552828035196) (lf 12953575607) (lf 12953575607)) (lf 132506789388489) (lf 3211631))) (node (node (node (lf 9463472261) (lf 123158389948460) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 954868685662060588) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 891809492369981448) (lf 1679437) (lf 1679437)) (lf 16175177937)) (node (node (lf 112711552966797) (lf 14361935939) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607917) (lf 1008906384169156660) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653068487) (lf 114361021792292) (lf 135804653068487) (lf 135804653068487)) (lf 2072817)) (node (node (lf 963870386419851410) (lf 918844285615964188) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135801968320663) (lf 123159665098806) (lf 135801968320663) (lf 135801968320663)) (lf 1990851) (lf 3522863)) (node (node (lf 125906229502117) (lf 918844285750181918) (lf 125906229502117) (lf 125906229502117)) (node (lf 21475369020) (lf 1135030265090900044) (lf 21475369020) (lf 21475369020)) (lf 15772246187) (lf 3375485))) (node (node (node (lf 2617434119) (lf 123157383241780) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856010252) (lf 9298077842039919706156) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 121509793800333) (lf 1062963870664851468) (lf 121509793800333) (lf 121509793800333)) (lf 7852679221)) (node (node (lf 86871016292486) (lf 138552827412547) (lf 86871016292486) (lf 86871016292486)) (node (lf 16308920467) (lf 954875283268796468) (lf 16308920467) (lf 16308920467)) (node (lf 1827037) (lf 1044931881714122790) (lf 1827037) (lf 1827037)) (lf 3514795)) (node (node (lf 10478020865789331144716) (lf 117661972529180) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516157) (lf 8855355995265201438784) (lf 516157) (lf 516157)) (lf 15906676933) (lf 3547567)) (node (node (lf 96218610196615) (lf 1080950779504345118) (lf 96218610196615) (lf 96218610196615)) (node (lf 1459221259950268482) (lf 138553499222140) (lf 1459221259950268482) (lf 1459221259950268482)) (lf 130307900154029) (lf 116559172567068))) (node (node (node (lf 73733) (lf 918839882200670272) (lf 73733) (lf 73733)) (node (lf 1433647) (lf 1008905284254859310) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 1044949472289554446) (lf 123709085556937) (lf 123709085556937)) (lf 2023543)) (node (node (lf 14161436819) (lf 954855490448588828) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025317) (lf 1080987067951743028) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101305037) (lf 130855843790958) (lf 15101305037) (lf 15101305037)) (lf 3375389)) (node (node (lf 12819095695) (lf 7527046288075924013086) (lf 12819095695) (lf 12819095695)) (node (lf 4362575917) (lf 9298239982621621616704) (lf 4362575917) (lf 4362575917)) (lf 16577798375) (lf 3539279)) (node (node (lf 57727112224777) (lf 900819992306958376) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736546106338197510) (lf 114360216412196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129856929839) (lf 109961766527006)))) (node (node (node (node (lf 1597579) (lf 783720904101576748) (lf 1597579) (lf 1597579)) (node (lf 128105521160329) (lf 900815594528817196) (lf 128105521160329) (lf 128105521160329)) (node (lf 936859236700815496) (lf 792714907404632072) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507192107241)) (node (node (lf 1946263557) (lf 15034024131) (lf 1946263557) (lf 1946263557)) (node (lf 8781505959783715651750) (lf 1080959575597367342) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330671253) (lf 114361021677590) (lf 121510330671253) (lf 121510330671253)) (lf 14020088513050675216444)) (node (node (lf 1237015) (lf 9297969746852769595420) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 1008918478931460150) (lf 105015777091751) (lf 105015777091751)) (lf 1892581) (lf 3326247)) (node (node (lf 29140078370853) (lf 954863187164315678) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 117661435019340) (lf 12819292335) (lf 12819292335)) (lf 1080992019110461640) (lf 3375473))) (node (node (node (lf 10000375941) (lf 116559910821934) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 9298023798844391161900) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 1107982274484158472) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16175145137)) (node (node (lf 918828892453707914) (lf 131948912164931) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1080969475564880040) (lf 954868686198931508) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1108007568553951382) (lf 114361558663204) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1974465)) (node (node (lf 188437) (lf 123158725361692) (lf 188437) (lf 188437)) (node (lf 9076626847213796245654) (lf 9298239977124063477814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7315726437) (lf 3359031)) (node (node (lf 8412490009117514285188) (lf 123158725378078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953526449) (lf 131955623329870) (lf 12953526449) (lf 12953526449)) (lf 68726792478765) (lf 3473789))) (node (node (node (lf 10134560903) (lf 864791194952532022) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 1080958476085739564) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 792723703900438542) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104664576213)) (node (node (lf 783713206178758790) (lf 131956429316208) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 9298077846437966217268) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 1098992669428711462) (lf 1827027) (lf 1827027)) (lf 3195149)) (node (node (lf 10537312397) (lf 123159664885788) (lf 10537312397) (lf 10537312397)) (node (lf 516139) (lf 123158187851840) (lf 516139) (lf 516139)) (lf 15369543845) (lf 3293509)) (node (node (lf 100617059360903) (lf 1080980469405581342) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 1135039061855010928) (lf 117111747322053) (lf 117111747322053)) (lf 132507057627309) (lf 123155771580444))) (node (node (node (lf 92368171745412) (lf 117660629598243) (lf 92368171745412) (lf 92368171745412)) (node (lf 11142112669538808283150) (lf 900825490267832366) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 131955422757064) (lf 1107999867072856078) (lf 131955422757064) (lf 131955422757064)) (lf 16577880247)) (node (node (lf 3556941843) (lf 900814493943431196) (lf 3556941843) (lf 3556941843)) (node (lf 1098979476296319140) (lf 864791189248278582) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832803997) (lf 1098986073566904388) (lf 14832803997) (lf 14832803997)) (lf 3490077)) (node (node (lf 15100797085) (lf 8855211861385427648542) (lf 15100797085) (lf 15100797085)) (node (lf 4094074909) (lf 1135019269706186828) (lf 4094074909) (lf 4094074909)) (lf 16040911047) (lf 3539291)) (node (node (lf 101716168335525) (lf 963875884648366120) (lf 101716168335525) (lf 101716168335525)) (node (lf 127007083520135) (lf 12349472923) (lf 127007083520135) (lf 127007083520135)) (lf 13503521126143666995246) (lf 116558836293662))))) (node (node (node (node (node (lf 1106053) (lf 1080953531370700830) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 963882481718231080) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 127555161251944) (lf 114912455614661) (lf 114912455614661)) (lf 132507192058031)) (node (node (lf 1138699) (lf 1080969474624847936) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 109962840358958) (lf 97318524510351) (lf 97318524510351)) (node (lf 1522279351784587282) (lf 936838892378947604) (lf 1522279351784587282) (lf 1522279351784587282)) (lf 1112522164304265398)) (node (node (lf 117108525670547) (lf 1008900885000323100) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 9298023804341949300790) (lf 30239992635415) (lf 30239992635415)) (node (lf 6375989279) (lf 134154378739828) (lf 6375989279) (lf 6375989279)) (lf 3473695)) (node (node (lf 123158188507292) (lf 954858789117739038) (lf 123158188507292) (lf 123158188507292)) (node (lf 1564735) (lf 138551887888462) (lf 1564735) (lf 1564735)) (lf 1908841) (lf 3309923))) (node (node (node (lf 2483101701) (lf 918841537910636588) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034123400) (lf 1008905284120641580) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1663051) (lf 936831194992132104) (lf 1663051) (lf 1663051)) (lf 132507192074449)) (node (node (lf 81000834017453136196747268) (lf 117661435002947) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318524526761) (lf 123159665033262) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098999269653364884) (lf 1062963871335940118) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 139104597410012)) (node (node (lf 118209782145171) (lf 8855256896282189807644) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 123157516763190) (lf 135802102669463) (lf 135802102669463)) (lf 1925351) (lf 3457325)) (node (node (lf 88255274414894044026257412) (lf 7527136360068471586846) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564831) (lf 123159531061324) (lf 1564831) (lf 1564831)) (lf 1080992018976014504) (lf 3539313))) (node (node (node (lf 13221798021) (lf 1135002774548742190) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 123158725492780) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 1062963870396416008) (lf 114912724082829) (lf 114912724082829)) (lf 16443662515)) (node (node (lf 3154370575) (lf 131955623329859) (lf 3154370575) (lf 3154370575)) (node (lf 3691405331) (lf 918844287226576948) (lf 3691405331) (lf 3691405331)) (node (lf 1007709) (lf 1044949473765949476) (lf 1007709) (lf 1007709)) (lf 3187075)) (node (node (lf 253979) (lf 1008918477186629660) (lf 253979) (lf 253979)) (node (lf 106115288719529) (lf 123158725656640) (lf 106115288719529) (lf 106115288719529)) (lf 7852564517) (lf 3350935)) (node (node (lf 30239321546759) (lf 963882481047142430) (lf 30239321546759) (lf 30239321546759)) (node (lf 614467) (lf 131956428636238) (lf 614467) (lf 614467)) (lf 68726792429613) (lf 756694358065217564))) (node (node (node (lf 13355835527) (lf 116560446906422) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 1135023665873649708) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197523471) (lf 101166882078734) (lf 61028197523471) (lf 61028197523471)) (lf 139104664330421)) (node (node (lf 18253725704) (lf 6346391615862070296604) (lf 18253725704) (lf 18253725704)) (node (lf 101716973740197) (lf 117661972725812) (lf 101716973740197) (lf 101716973740197)) (node (lf 1663131) (lf 129754721550444) (lf 1663131) (lf 1663131)) (lf 3457297)) (node (node (lf 10551816850382935736334) (lf 9298239962830412316700) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564843) (lf 1080980471687282752) (lf 1564843) (lf 1564843)) (lf 7047274535) (lf 3342663)) (node (node (lf 8486285992611741450374) (lf 1080987066475347998) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907571875973) (lf 96767426265100) (lf 125907571875973) (lf 125907571875973)) (lf 9298240007368016167116) (lf 1134992876326379548)))) (node (node (node (node (lf 1597573) (lf 774711505823563816) (lf 1597573) (lf 1597573)) (node (lf 128104984289445) (lf 117661972627496) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455614601) (lf 135251742646390) (lf 114912455614601) (lf 114912455614601)) (lf 1080995317913796782)) (node (node (lf 11476787339) (lf 112163609403468) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 1135017068938100782) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309215443) (lf 114361021661204) (lf 16309215443) (lf 16309215443)) (lf 958569)) (node (node (lf 117110136348821) (lf 954858788983521308) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512784544503578662) (lf 117661167435830) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827031) (lf 1108019661100728436) (lf 1827031) (lf 1827031)) (lf 3195173)) (node (node (lf 319523) (lf 9297942726354516951070) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 138552693817468) (lf 4228309039) (lf 4228309039)) (lf 13282160193960349040680) (lf 3228009))) (node (node (node (lf 2483200005) (lf 123156845396003) (lf 2483200005) (lf 2483200005)) (node (lf 3020251147) (lf 900825490133614636) (lf 3020251147) (lf 3020251147)) (node (lf 13758980235) (lf 792724803009429512) (lf 13758980235) (lf 13758980235)) (lf 16175177961)) (node (node (lf 95118293049477) (lf 1135019264605519907) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607919) (lf 1135030263077634094) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804116164807) (lf 101166882258980) (lf 135804116164807) (lf 135804116164807)) (lf 1958111)) (node (node (lf 118209782145159) (lf 963875883843059740) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015642742935) (lf 123159530881078) (lf 105015642742935) (lf 105015642742935)) (lf 1990891) (lf 3408175)) (node (node (lf 99517145063557) (lf 1008911880250982430) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223028284) (lf 1080981572004216908) (lf 175926223028284) (lf 175926223028284)) (lf 15906726059) (lf 3506553))) (node (node (node (lf 2617319431) (lf 918833285130903604) (lf 2617319431) (lf 2617319431)) (node (lf 11068532865973856059428) (lf 954875282731925548) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 121510062301381) (lf 114361021595660) (lf 121510062301381) (lf 121510062301381)) (lf 1108019665060905138)) (node (node (lf 96217938911371) (lf 15034138691) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 123158725558324) (lf 16308936883) (lf 16308936883)) (node (lf 778267) (lf 1107999868549251108) (lf 778267) (lf 778267)) (lf 3416479)) (node (node (lf 1269907) (lf 117658213793820) (lf 1269907) (lf 1269907)) (node (lf 101717040857256) (lf 954875284074102848) (lf 101717040857256) (lf 101717040857256)) (lf 15638241477) (lf 3473729)) (node (node (lf 88859811120682653817520134) (lf 116558836383774) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 131955758366832) (lf 1663171) (lf 1663171)) (lf 132507057873069) (lf 918820090991370268))) (node (node (node (lf 7305658333200028598407) (lf 1135007172595253302) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062946280693907596) (lf 1080987067414872108) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12322920488879339945998) (lf 114361558482958) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1135041812513849524)) (node (node (lf 14161191059) (lf 963857192145109020) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 123159665082420) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241755165) (lf 114362364067908) (lf 6241755165) (lf 6241755165)) (lf 3375385)) (node (node (lf 10671546511) (lf 1008898686111252510) (lf 10671546511) (lf 10671546511)) (node (lf 1400987) (lf 1135024766727454784) (lf 1400987) (lf 1400987)) (lf 7986798631) (lf 3539277)) (node (node (lf 22542605918217) (lf 1008901985317273640) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 96767426330644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9298240007367613317292) (lf 819744752982736926)))) (node (node (node (node (lf 1597575) (lf 123156577935400) (lf 1597575) (lf 1597575)) (node (lf 101716705222793) (lf 123159664984104) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595131529) (lf 936825697433911304) (lf 128106595131529) (lf 128106595131529)) (lf 202317723713644)) (node (node (lf 1155085) (lf 14362935363) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 116559910125614) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470319301) (lf 792723704437309462) (lf 134704470319301) (lf 134704470319301)) (lf 68727329366109)) (node (node (lf 954862087519248530) (lf 963869286773194780) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107957927) (lf 918834384776822838) (lf 101717107957927) (lf 101717107957927)) (lf 1843421) (lf 3162407)) (node (node (lf 1400995) (lf 1008905283181117470) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 138553499123836) (lf 12953575599) (lf 12953575599)) (lf 132506789388457) (lf 3244399))) (node (node (node (lf 10000343173) (lf 864786796906020910) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 963875884916801580) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 114361021562888) (lf 59928551661581) (lf 59928551661581)) (lf 16175177905)) (node (node (lf 774704907278172292) (lf 15033720910) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 864788446912544936) (lf 900825490670485556) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 135804116066455) (lf 1044931881579905060) (lf 135804116066455) (lf 135804116066455)) (lf 2072801)) (node (node (lf 963870385950048390) (lf 109961632399388) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 1135024766056366134) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1990819) (lf 3375413)) (node (node (lf 125906229436549) (lf 109961766617118) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575609) (lf 9298239989218691383372) (lf 12953575609) (lf 12953575609)) (lf 1071986469458493610) (lf 3391869))) (node (node (node (lf 4764917767) (lf 123157382455348) (lf 4764917767) (lf 4764917767)) (node (lf 97318390292645) (lf 116559775907884) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 936830095883141134) (lf 130305886822541) (lf 130305886822541)) (lf 8389566565)) (node (node (lf 95667109314694) (lf 131956428636195) (lf 95667109314694) (lf 95667109314694)) (node (lf 8929043885775664726162) (lf 963882482523537460) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810643) (lf 114361558679590) (lf 1810643) (lf 1810643)) (lf 3547567)) (node (node (lf 10478164980977407000588) (lf 123159530668060) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499763) (lf 9298077853035035983936) (lf 499763) (lf 499763)) (lf 15906676901) (lf 3178821)) (node (node (lf 127005338443943) (lf 1134993975838097438) (lf 127005338443943) (lf 127005338443943)) (node (lf 1459208065340948484) (lf 1135039061720793200) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 132507057823949) (lf 116558702075932))) (node (node (node (lf 335881) (lf 105564055650368) (lf 335881) (lf 335881)) (node (lf 25841409253391) (lf 900819992709611566) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178579145) (lf 1062963870799069198) (lf 132505178579145) (lf 132505178579145)) (lf 7986896951)) (node (node (lf 7748434236364146507923) (lf 963862689703329820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 1135030263480287284) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101304989) (lf 134154378674292) (lf 15101304989) (lf 15101304989)) (lf 3391773)) (node (node (lf 14966579343) (lf 954857689606094878) (lf 14966579343) (lf 14966579343)) (node (lf 4362575901) (lf 112163608445004) (lf 4362575901) (lf 4362575901)) (lf 15638257863) (lf 3195219)) (node (node (lf 1333122667058085896) (lf 1008906383363850280) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1468229558381068294) (lf 96768164585510) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 62129856897103) (lf 918823944785068062)))) (node (node (node (node (lf 1335443) (lf 878297596391964716) (lf 1335443) (lf 1335443)) (node (lf 6789194545579406164104) (lf 954858790057263148) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560226109437932765320) (lf 828743704423596040) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16175194349)) (node (node (lf 3020005381) (lf 138551887888451) (lf 3020005381) (lf 3020005381)) (node (lf 8781442908838841073806) (lf 1135002771931119662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134705007206549) (lf 882806692101259286) (lf 134705007206549) (lf 134705007206549)) (lf 14020088513050138345532)) (node (node (lf 3691175955) (lf 900819991501651996) (lf 3691175955) (lf 3691175955)) (node (lf 105015777091735) (lf 8855355989767643299894) (lf 105015777091735) (lf 105015777091735)) (lf 1925349) (lf 3457321)) (node (node (lf 29140078338053) (lf 963870386419056670) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292319) (lf 123158993158220) (lf 12819292319) (lf 12819292319)) (lf 1080992019110461608) (lf 3408241))) (node (node (node (lf 11074117765) (lf 116559910035502) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 918844286689706028) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601153036) (lf 114361558433800) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16174948529)) (node (node (lf 918828892453707908) (lf 138546787237955) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1080969475564863656) (lf 963875885453672500) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1108003719927611542) (lf 1044936279626416164) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1843393)) (node (node (lf 188425) (lf 1080973872201596956) (lf 188425) (lf 188425)) (node (lf 9076653869361651826838) (lf 918844288031883328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7047258181) (lf 3424567)) (node (node (lf 8412526037914533249156) (lf 1080973872335814686) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581241) (lf 138552693194830) (lf 1581241) (lf 1581241)) (lf 68727060930661) (lf 3506557))) (node (node (node (lf 11208302727) (lf 864791188510081078) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 1135001672419491884) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 936838891976294414) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104664576181)) (node (node (lf 1006739465) (lf 138553498820732) (lf 1006739465) (lf 1006739465)) (node (lf 11363464594523139899412) (lf 116560312778804) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1827019) (lf 107764488994884) (lf 1827019) (lf 1827019)) (lf 3244301)) (node (node (lf 14832345237) (lf 1080981568782991388) (lf 14832345237) (lf 14832345237)) (node (lf 1007679) (lf 1080969471202017344) (lf 1007679) (lf 1007679)) (lf 9003074085041038983332) (lf 3342661)) (node (node (lf 127005875364007) (lf 1135023664934125598) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 1135039062526099568) (lf 125907840344261) (lf 125907840344261)) (lf 139104127590605) (lf 123156242333724))) (node (node (node (lf 109960357789828) (lf 117660629622848) (lf 109960357789828) (lf 109960357789828)) (node (lf 11142328842320922066958) (lf 864786791201767470) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 131956429430988) (lf 792716007721582612) (lf 131956429430988) (lf 131956429430988)) (lf 16577781975)) (node (node (lf 1946329093) (lf 7527046286976412385308) (lf 1946329093) (lf 1946329093)) (node (lf 1098979476296319124) (lf 954868686333149238) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980353229) (lf 114362498351174) (lf 16980353229) (lf 16980353229)) (lf 3522845)) (node (node (lf 15101075615) (lf 9297933719155262193694) (lf 15101075615) (lf 15101075615)) (node (lf 8389107765) (lf 14228717646) (lf 8389107765) (lf 8389107765)) (lf 16040911015) (lf 3318163)) (node (node (lf 101716705222823) (lf 1008911880922071080) (lf 101716705222823) (lf 101716705222823)) (node (lf 1035945575462789314) (lf 12349472891) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 13503516619794991923246) (lf 117658347921438))))) (node (node (node (node (node (lf 1138821) (lf 1080950779504255006) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 1008918477991936040) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 129754184507500) (lf 128106595147973) (lf 128106595147973)) (lf 16175194287)) (node (node (lf 9597722763) (lf 1080969471201927232) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221931) (lf 117661167370286) (lf 131403519221931) (lf 131403519221931)) (node (lf 14430150867) (lf 9002749779680795328532) (lf 14430150867) (lf 14430150867)) (lf 7986913385)) (node (node (lf 117110136283283) (lf 8855211860285916020764) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633258023) (lf 918844287360794678) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101321431) (lf 135253890367606) (lf 15101321431) (lf 15101321431)) (lf 3490079)) (node (node (lf 15033958558) (lf 963865988372480030) (lf 15033958558) (lf 15033958558)) (node (lf 4362592311) (lf 14363033800) (lf 4362592311) (lf 4362592311)) (lf 7584161895) (lf 3342691))) (node (node (node (lf 4630585349) (lf 94568939372588) (lf 4630585349) (lf 4630585349)) (node (lf 8560118009301034107016) (lf 900819992575393836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5302231115) (lf 792723703497785352) (lf 5302231115) (lf 5302231115)) (lf 132507192074417)) (node (node (lf 95118293049483) (lf 123158993141827) (lf 95118293049483) (lf 95118293049483)) (node (lf 106114751783085) (lf 1080981569990950958) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098995421161226388) (lf 792724804888477732) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2023663)) (node (node (lf 100615985488007) (lf 900825489059872796) (lf 100615985488007) (lf 100615985488007)) (node (lf 100617327796375) (lf 1080963973643878454) (lf 100617327796375) (lf 100617327796375)) (lf 1990887) (lf 3506477)) (node (node (lf 99517413531813) (lf 864777995108745246) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 1080980472492589132) (lf 1581121) (lf 1581121)) (lf 7449976939) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 819754099167117364) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 1080973873275338796) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 936826797213990924) (lf 130305886871749) (lf 130305886871749)) (lf 16577880275)) (node (node (lf 5301854223) (lf 131955624009840) (lf 5301854223) (lf 5301854223)) (node (lf 7717969971) (lf 109963243012148) (lf 7717969971) (lf 7717969971)) (node (lf 761883) (lf 1062963872275464228) (lf 761883) (lf 761883)) (lf 3227907)) (node (node (lf 221203) (lf 8855355975473992138780) (lf 221203) (lf 221203)) (node (lf 106115288703145) (lf 1080973874617516096) (lf 106115288703145) (lf 106115288703145)) (lf 6778560549) (lf 3375425)) (node (node (lf 30239724199943) (lf 1008918477320847390) (lf 30239724199943) (lf 30239724199943)) (node (lf 680003) (lf 138553498501198) (lf 680003) (lf 680003)) (lf 68726792233005) (lf 864780749122306076))) (node (node (node (lf 11208417415) (lf 123157517459510) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 123159665016876) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879339946054) (lf 114361021612046) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 134705544077493)) (node (node (lf 18253709320) (lf 7084261378811794538524) (lf 18253709320) (lf 18253709320)) (node (lf 101716973740181) (lf 123159530864692) (lf 101716973740181) (lf 101716973740181)) (node (lf 999920077649821850) (lf 130854233178222) (lf 999920077649821850) (lf 999920077649821850)) (lf 3490065)) (node (node (lf 10551960965571011592206) (lf 6420223629252828135454) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 1135023667215827008) (lf 1564827) (lf 1564827)) (lf 7449927751) (lf 3391821)) (node (node (lf 8486322021408760414342) (lf 1135030262003892254) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377247941) (lf 114359612309516) (lf 125908377247941) (lf 125908377247941)) (lf 9298240007368016167084) (lf 756694358199435294)))) (node (node (node (node (lf 1138823) (lf 864783498371137576) (lf 1138823) (lf 1138823)) (node (lf 101716168319113) (lf 123159530766376) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 13960151067) (lf 128106595147913) (lf 128106595147913)) (lf 1974385)) (node (node (lf 13624270987) (lf 13422411843) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 918829986730311726) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 114361558532116) (lf 14430134419) (lf 14430134419)) (lf 206716105818216)) (node (node (lf 117110136283269) (lf 963865988238262300) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578646) (lf 123158725574710) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967038111) (lf 1099005866386817128) (lf 14967038111) (lf 14967038111)) (lf 3260709)) (node (node (lf 352291) (lf 900818892124225566) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 15034138824) (lf 4228309023) (lf 4228309023)) (lf 132506789404873) (lf 3244397))) (node (node (node (lf 4630683653) (lf 123156846370860) (lf 4630683653) (lf 4630683653)) (node (lf 3154468875) (lf 7527136367765052981292) (lf 3154468875) (lf 3154468875)) (node (lf 15772246155) (lf 828753600028393480) (lf 15772246155) (lf 15772246155)) (lf 132507057856721)) (node (node (lf 112710479093893) (lf 1135019264605519939) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766697) (lf 900819993112264756) (lf 106114751766697) (lf 106114751766697)) (node (lf 118211661586583) (lf 882802294994272292) (lf 118211661586583) (lf 118211661586583)) (lf 1958079)) (node (node (lf 819742003734659206) (lf 1008911880116764700) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322663) (lf 1080980471016194102) (lf 135802505322663) (lf 135802505322663)) (lf 1925315) (lf 3457327)) (node (node (lf 125906229469349) (lf 8855301933377975222302) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926223028284) (lf 1135024767532761164) (lf 175926223028284) (lf 175926223028284)) (lf 16040943819) (lf 3187075))) (node (node (node (lf 4764803079) (lf 116560313475124) (lf 4764803079) (lf 4764803079)) (node (lf 11068532857727317475340) (lf 963882481986666540) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323589) (lf 114361558466572) (lf 130306155323589) (lf 130306155323589)) (lf 2007157)) (node (node (lf 96217938911367) (lf 15034138819) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 1135017069340753972) (lf 12282388627) (lf 12282388627)) (node (lf 614427) (lf 101166882275366) (lf 614427) (lf 614427)) (lf 3449251)) (node (node (lf 1269899) (lf 123155771932700) (lf 1269899) (lf 1269899)) (node (lf 105565532897448) (lf 963882483328843840) (lf 105565532897448) (lf 105565532897448)) (lf 15638241445) (lf 3506497)) (node (node (lf 88859811120685952352403462) (lf 117658348011550) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 138552828133500) (lf 1728707) (lf 1728707)) (lf 139104127639757) (lf 918841536836894748))) (node (node (node (lf 1122313) (lf 109964048228416) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 1135030262943416364) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920488879339913230) (lf 1098979473678565390) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1103514964915290292)) (node (node (lf 12013723795) (lf 1008893188418813980) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 1080981570393604148) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389369885) (lf 127557308907624) (lf 8389369885) (lf 8389369885)) (lf 3408153)) (node (node (lf 12819095703) (lf 7084324430306089467934) (lf 12819095703) (lf 12819095703)) (node (lf 104465551409306) (lf 1080987068757049408) (lf 104465551409306) (lf 104465551409306)) (lf 6912794663) (lf 3359055)) (node (node (lf 57727112241189) (lf 954862088323760168) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 96767426347030) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1957999) (lf 864780749256523806)))) (node (node (node (node (lf 1204363) (lf 123158389915688) (lf 1204363) (lf 1204363)) (node (lf 128105521225897) (lf 1080987067146436648) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035209) (lf 792711608869699592) (lf 128107132035209) (lf 128107132035209)) (lf 202317723713640)) (node (node (lf 1946263563) (lf 15034023971) (lf 1946263563) (lf 1946263563)) (node (lf 131403384938639) (lf 117659421753390) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 936838892513165334) (lf 117112149942421) (lf 117112149942421)) (lf 14020088513050675347548)) (node (node (lf 954862087049461892) (lf 1008905283046899740) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957911) (lf 954875283403014198) (lf 101717107957911) (lf 101717107957911)) (lf 1843409) (lf 3211559)) (node (node (lf 1466531) (lf 8855247890182446678046) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 1135039060915486832) (lf 12953575583) (lf 12953575583)) (lf 128108474212521) (lf 3285391))) (node (node (node (lf 11074084997) (lf 918829992434565166) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 1008911881190506540) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285601153092) (lf 1044931879700856840) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 132507057660081)) (node (node (lf 918820095354028164) (lf 15033024579) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1080961229026328744) (lf 7527136372163099492404) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108007568553951430) (lf 1098975077108449316) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2072769)) (node (node (lf 963870386419851398) (lf 116561655595036) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925158) (lf 1080987068085960758) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8929278100447367282850) (lf 3391797)) (node (node (lf 6641602578041397330052) (lf 116561655611422) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581247) (lf 14363033678) (lf 1581247) (lf 1581247)) (lf 1941613) (lf 3416479))) (node (node (node (lf 4765048839) (lf 123158390014004) (lf 4765048839) (lf 4765048839)) (node (lf 97318390292621) (lf 117659287535660) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 792716007318929422) (lf 130306960629901) (lf 130306960629901)) (lf 8389566517)) (node (node (lf 95668115988618) (lf 131956429054064) (lf 95668115988618) (lf 95668115988618)) (node (lf 1482805) (lf 1008918478797242420) (lf 1482805) (lf 1482805)) (node (lf 1810635) (lf 1044936279760633894) (lf 1810635) (lf 1810635)) (lf 3383707)) (node (node (lf 10478164998020038606868) (lf 1080980469271363612) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499755) (lf 116561118085184) (lf 499755) (lf 499755)) (lf 16443547845) (lf 3195205)) (node (node (lf 100616656707719) (lf 117661972545566) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940561512599404548) (lf 131956429471856) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 132507057823917) (lf 117658213441564))) (node (node (node (lf 110512261111943) (lf 105558351306816) (lf 110512261111943) (lf 110512261111943)) (node (lf 61026049810471) (lf 963870387492798510) (lf 61026049810471) (lf 61026049810471)) (node (lf 132506252353737) (lf 1071971070053826574) (lf 132506252353737) (lf 132506252353737)) (lf 7986798647)) (node (node (lf 1220629) (lf 1008898685977034780) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 9298239976024551850036) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804045) (lf 135253890302070) (lf 14832804045) (lf 14832804045)) (lf 3440925)) (node (node (lf 8191210140077751713934) (lf 963864888860835870) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389140541) (lf 116561924390988) (lf 8389140541) (lf 8389140541)) (lf 15638257831) (lf 3359067)) (node (node (lf 1333122667058069512) (lf 864783492666884136) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 127008023060679) (lf 101166211096614) (lf 127008023060679) (lf 127008023060679)) (lf 62129856897071) (lf 918821190502998046)))) (node (node (node (node (lf 7158066364012550996100) (lf 864785697394393132) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 963865989312004140) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1044945627757707400) (lf 936830095480487944) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507192107217)) (node (node (lf 3020136461) (lf 116561923375171) (lf 3020136461) (lf 3020136461)) (node (lf 8781505959783715651726) (lf 117661972676654) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704470204565) (lf 114361558548502) (lf 134704470204565) (lf 134704470204565)) (lf 114852565098911132447113276)) (node (node (lf 3691241495) (lf 954863187030097948) (lf 3691241495) (lf 3691241495)) (node (lf 135802505339063) (lf 9298077847537477845046) (lf 135802505339063) (lf 135802505339063)) (lf 1990885) (lf 3244331)) (node (node (lf 88255274414894044227608610) (lf 1008906382692761630) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564855) (lf 1080976068271784012) (lf 1564855) (lf 1564855)) (lf 8855486620552901755048) (lf 3457393))) (node (node (node (lf 13221601413) (lf 123156979630115) (lf 13221601413) (lf 13221601413)) (node (lf 15771984011) (lf 109962706141228) (lf 15771984011) (lf 15771984011)) (node (lf 12249124504285601103884) (lf 1044936277747367944) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 8892402629997261095088)) (node (node (lf 1171471) (lf 14363033667) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 1008911881727377460) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 1098979475154960420) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980517089)) (node (node (lf 172041) (lf 1135017067730141212) (lf 172041) (lf 172041)) (node (lf 9076653868811560468630) (lf 109964048318528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315693637) (lf 3359035)) (node (node (lf 8412526040113556504708) (lf 1135017067864358942) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581233) (lf 15034138702) (lf 1581233) (lf 1581233)) (lf 68727060930637) (lf 3539325))) (node (node (node (lf 13355786375) (lf 918834384642531382) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125901) (lf 117661972660268) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 792724803412082702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 134706483601589)) (node (node (lf 149534520999944) (lf 138553498501187) (lf 149534520999944) (lf 149534520999944)) (node (lf 11363716799950764785700) (lf 117659824406580) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1826971) (lf 108864000622662) (lf 1826971) (lf 1826971)) (lf 3375377)) (node (node (lf 14832345229) (lf 1135024764311535644) (lf 14832345229) (lf 14832345229)) (node (lf 417835) (lf 1135012667535769664) (lf 417835) (lf 417835)) (lf 1892455) (lf 3162439)) (node (node (lf 127005338427527) (lf 123159664902174) (lf 127005338427527) (lf 127005338427527)) (node (lf 112713432342661) (lf 96766150270984) (lf 112713432342661) (lf 112713432342661)) (lf 139104127590573) (lf 123155771842588))) (node (node (node (lf 900812293645844612) (lf 123158188548160) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11142328850567594852366) (lf 954868685796278318) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131956429430984) (lf 828744804740546580) (lf 131956429430984) (lf 131956429430984)) (lf 16577781943)) (node (node (lf 3557007381) (lf 774704903049543708) (lf 3557007381) (lf 3557007381)) (node (lf 1098977826827436180) (lf 963875885587890230) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832738461) (lf 127557308973160) (lf 14832738461) (lf 14832738461)) (lf 3359007)) (node (node (lf 15101075613) (lf 7084333437505344225310) (lf 15101075613) (lf 15101075613)) (node (lf 4094009373) (lf 14362935374) (lf 4094009373) (lf 4094009373)) (lf 16577781959) (lf 3514795)) (node (node (lf 97318121824393) (lf 116561655693352) (lf 97318121824393) (lf 97318121824393)) (node (lf 963880284776317062) (lf 107763951951940) (lf 963880284776317062) (lf 963880284776317062)) (lf 16175194347) (lf 123156242350110))))) (node (node (node (node (node (lf 1204357) (lf 1134996726899245086) (lf 1204357) (lf 1204357)) (node (lf 101716705222821) (lf 123156577239080) (lf 101716705222821) (lf 101716705222821)) (node (lf 110514274869385) (lf 130853696135278) (lf 110514274869385) (lf 110514274869385)) (lf 16040943791)) (node (node (lf 11476770955) (lf 1135012670153392192) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155303) (lf 123158725509166) (lf 105015240155303) (lf 105015240155303)) (node (lf 16309199059) (lf 792724803814735892) (lf 16309199059) (lf 16309199059)) (lf 974965)) (node (node (lf 99516339626117) (lf 9297933718055750565916) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 109963377229878) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843423) (lf 1099005864776204392) (lf 1843423) (lf 1843423)) (lf 3522847)) (node (node (lf 15033958556) (lf 1008901984646184990) (lf 15033958556) (lf 15033958556)) (node (lf 4362592303) (lf 15034122440) (lf 4362592303) (lf 4362592303)) (lf 7584161893) (lf 3178857))) (node (node (node (lf 2483134469) (lf 116559776604204) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1008906383632285740) (lf 1400875) (lf 1400875)) (node (lf 7181295691) (lf 828752500516749320) (lf 7181295691) (lf 7181295691)) (lf 16175194321)) (node (node (lf 112710479093899) (lf 123158994116684) (lf 112710479093899) (lf 112710479093899)) (node (lf 132503030849709) (lf 1135024765519495214) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002017000365523092) (lf 828753601907441700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023647)) (node (node (lf 118208171532423) (lf 7527136358968959959068) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968418983) (lf 1135007169977630774) (lf 135801968418983) (lf 135801968418983)) (lf 1892547) (lf 3522861)) (node (node (lf 95119098552453) (lf 954868684722536478) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223028284) (lf 1135023668021133388) (lf 175926223028284) (lf 175926223028284)) (lf 16040960235) (lf 3424633))) (node (node (node (lf 1105927) (lf 864790095440904244) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 1135017068803883052) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 936838891842076684) (lf 112713566560397) (lf 112713566560397)) (lf 16577880243)) (node (node (lf 5301985295) (lf 138552693514364) (lf 5301985295) (lf 5301985295)) (node (lf 12282405043) (lf 116561655791668) (lf 12282405043) (lf 12282405043)) (node (lf 778315) (lf 1071971071530221604) (lf 778315) (lf 778315)) (lf 3293443)) (node (node (lf 1286299) (lf 9298077833243826683932) (lf 1286299) (lf 1286299)) (node (lf 864792845495992488) (lf 1135017070146060352) (lf 864792845495992488) (lf 864792845495992488)) (lf 15906709733) (lf 3408193)) (node (node (lf 56628540203047) (lf 8855355976573503766558) (lf 56628540203047) (lf 56628540203047)) (node (lf 1614019) (lf 1135039055815114830) (lf 1614019) (lf 1614019)) (lf 110016382146554406048989228) (lf 864776894858919964))) (node (node (node (lf 13355901063) (lf 123157516673078) (lf 13355901063) (lf 13355901063)) (node (lf 792728653582860428) (lf 1080981569856733228) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12322848423038629232654) (lf 1044931880103510030) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 1135041812513980628)) (node (node (lf 10134659219) (lf 900806797361922076) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 1080980470881976372) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810525) (lf 134152768061556) (lf 1810525) (lf 1810525)) (lf 3522833)) (node (node (lf 10551960982613777399830) (lf 7084306415907579953182) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 123159665180736) (lf 1466539) (lf 1466539)) (lf 7449927719) (lf 3457357)) (node (node (lf 8486322024707295297670) (lf 9298239963929923944478) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 96767426281486) (lf 117111747289221) (lf 117111747289221)) (lf 8855504637150434525356) (lf 774708756708950046)))) (node (node (node (node (lf 1204359) (lf 92369916117032) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 1080980470076669992) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 13960151163) (lf 128107132035269) (lf 128107132035269)) (lf 62129856946281)) (node (node (lf 13624500363) (lf 14228717635) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 963882482120884270) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309182611) (lf 1098979474081218580) (lf 16309182611) (lf 16309182611)) (lf 1024123)) (node (node (lf 810733704834072708) (lf 1008901984511967260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512780695877238806) (lf 1080973873946427446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826975) (lf 1099008065410072684) (lf 1826975) (lf 1826975)) (lf 3309861)) (node (node (lf 1351843) (lf 954862087652671518) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 131955758268528) (lf 4228243487) (lf 4228243487)) (lf 128108608430249) (lf 3162479))) (node (node (node (lf 4630814725) (lf 123156845584428) (lf 4630814725) (lf 4630814725)) (node (lf 7181033515) (lf 864785691690139692) (lf 7181033515) (lf 7181033515)) (node (lf 1053954476615417994) (lf 101166882029576) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 132507057856689)) (node (node (lf 112711552835717) (lf 14227718211) (lf 112711552835717) (lf 112711552835717)) (node (lf 132503030833321) (lf 819754093462863924) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804116164759) (lf 891809494249029668) (lf 135804116164759) (lf 135804116164759)) (lf 135255903944894)) (node (node (lf 963857191810515078) (lf 9298023790048298139676) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802505322647) (lf 1135023666544738358) (lf 135802505322647) (lf 135802505322647)) (lf 1925283) (lf 3506479)) (node (node (lf 99517413499013) (lf 9298023791147809767454) (lf 99517413499013) (lf 99517413499013)) (node (lf 21475369022) (lf 1080987069562355788) (lf 21475369022) (lf 21475369022)) (lf 16040943787) (lf 3219847))) (node (node (node (lf 4764852231) (lf 116560312688692) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059404) (lf 1008918478260371500) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323533) (lf 1071957875780075532) (lf 130306155323533) (lf 130306155323533)) (lf 8389566579)) (node (node (lf 783713206178758790) (lf 131955757547587) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 918833285265195060) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608356753915930) (lf 114361021808678) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3482023)) (node (node (lf 1286173) (lf 1134992876326469660) (lf 1286173) (lf 1286173)) (node (lf 105565532881064) (lf 1008918479602548800) (lf 105565532881064) (lf 105565532881064)) (lf 16443613413) (lf 3522881)) (node (node (lf 100617059377319) (lf 123155906150430) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 131956429455472) (lf 1613893) (lf 1613893)) (lf 139104127639725) (lf 85767142006812))) (node (node (node (lf 73735) (lf 918839888039215168) (lf 73735) (lf 73735)) (node (lf 1062946280693858444) (lf 900818893197967406) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100949364644899552838074382) (lf 936856484162600974) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1135041811574325428)) (node (node (lf 14161207443) (lf 8855148809891132719132) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 1135024765922148404) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305045) (lf 129756332163180) (lf 15101305045) (lf 15101305045)) (lf 3424537)) (node (node (lf 14966579351) (lf 900814494077648926) (lf 14966579351) (lf 14966579351)) (node (lf 4362575925) (lf 1135030264285593664) (lf 4362575925) (lf 4362575925)) (lf 16040927463) (lf 3457359)) (node (node (lf 57727112241161) (lf 1008905283852206120) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 96768030367780) (lf 1630279) (lf 1630279)) (lf 62129856929871) (lf 864777994370547742)))) (node (node (node (node (lf 1335435) (lf 1134999476013858856) (lf 1335435) (lf 1335435)) (node (lf 128104984289417) (lf 1135030262674980904) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044949476249747652) (lf 936826796945555464) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 202317723697256)) (node (node (lf 3020005387) (lf 15034024003) (lf 3020005387) (lf 3020005387)) (node (lf 7010555477762724118670) (lf 123156979892270) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704470319253) (lf 101166882144278) (lf 134704470319253) (lf 134704470319253)) (lf 14020088513050675347516)) (node (node (lf 954862087519248516) (lf 8855247889082935050268) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802102669491) (lf 963882482657755190) (lf 135802102669491) (lf 135802102669491)) (lf 106994141370981130044981282) (lf 3309863)) (node (node (lf 1351717) (lf 900819991635869726) (lf 1351717) (lf 1351717)) (node (lf 1581247) (lf 116561923391564) (lf 1581247) (lf 1581247)) (lf 132506789159081) (lf 3309935))) (node (node (node (lf 13221568645) (lf 918829986596020270) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 8855301941074556616748) (lf 15772000427) (lf 15772000427)) (node (lf 12249052438445024641036) (lf 1071953477465128968) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16175145169)) (node (node (lf 918828891447050372) (lf 15033983054) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080969475564880044) (lf 864790089736650804) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 999917328870719638) (lf 1107982276363206692) (lf 999917328870719638) (lf 999917328870719638)) (lf 1974497)) (node (node (lf 1543675913) (lf 117661167222812) (lf 1543675913) (lf 1543675913)) (node (lf 9076653869361651925142) (lf 1135030263614505014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1876069) (lf 3424565)) (node (node (lf 8412526040113757855906) (lf 117661167239198) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953526449) (lf 15034122318) (lf 12953526449) (lf 12953526449)) (lf 68727060930667) (lf 3441021))) (node (node (node (lf 9597689991) (lf 1080962877555081268) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577771) (lf 123156845674540) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 828744804337893390) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852564533)) (node (node (lf 95668115988614) (lf 131956428636227) (lf 95668115988614) (lf 95668115988614)) (node (lf 64324987412517) (lf 8855355988668131672116) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810587) (lf 1098979475289178150) (lf 1810587) (lf 1810587)) (lf 3178765)) (node (node (lf 10478164998020038606860) (lf 1135023664799907868) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516147) (lf 117660629712960) (lf 516147) (lf 516147)) (lf 16443547813) (lf 3227973)) (node (node (lf 127005875314855) (lf 123159530684446) (lf 127005875314855) (lf 127005875314855)) (node (lf 1459221259480481796) (lf 138553499238524) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 139104396091565) (lf 117658213703708))) (node (node (node (lf 110512261111941) (lf 116561117995072) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026049777679) (lf 1008906383766503470) (lf 61026049777679) (lf 61026049777679)) (node (lf 123159329734856) (lf 1098992667818098702) (lf 123159329734856) (lf 123159329734856)) (lf 16577880279)) (node (node (lf 1946329107) (lf 7084324429206577840156) (lf 1946329107) (lf 1946329107)) (node (lf 828761849185206420) (lf 900825490804703286) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16980353237) (lf 114362364133444) (lf 16980353237) (lf 16980353237)) (lf 3473693)) (node (node (lf 12953313437) (lf 1008900885134540830) (lf 12953313437) (lf 12953313437)) (node (lf 4094074925) (lf 123158994157644) (lf 4094074925) (lf 4094074925)) (lf 16577847527) (lf 3473755)) (node (node (lf 97318121824421) (lf 954868685393625128) (lf 97318121824421) (lf 97318121824421)) (node (lf 118210990497927) (lf 12349472795) (lf 118210990497927) (lf 118210990497927)) (lf 62129856700463) (lf 116559172583454)))) (node (node (node (node (lf 1089541) (lf 918828892922937388) (lf 1089541) (lf 1089541)) (node (lf 8560081976655523119240) (lf 1008901985585709100) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1044949476249747592) (lf 792716006916276232) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 132507192107185)) (node (node (lf 5167620109) (lf 116561924350028) (lf 5167620109) (lf 5167620109)) (node (lf 8781505959783715618958) (lf 123159530815534) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269653364932) (lf 1062950677196406806) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980549869)) (node (node (lf 100615985488019) (lf 963870386284838940) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 116560446996534) (lf 101717107859607) (lf 101717107859607)) (lf 1876163) (lf 3375405)) (node (node (lf 88255274378863047984037892) (lf 8855256897381701435422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 1135019264605536332) (lf 12819226783) (lf 12819226783)) (lf 1049465172316979368) (lf 3482023))) (node (node (node (lf 11074183301) (lf 123156980588590) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 116561655726124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 1098979473275912200) (lf 114912724082885) (lf 114912724082885)) (lf 16577896691)) (node (node (lf 2080497675) (lf 15034122307) (lf 2080497675) (lf 2080497675)) (node (lf 3691421747) (lf 8855301945472603127860) (lf 3691421747) (lf 3691421747)) (node (lf 778333) (lf 936856485638996004) (lf 778333) (lf 778333)) (lf 16980385985)) (node (node (lf 153933104447496) (lf 954875281658183708) (lf 153933104447496) (lf 153933104447496)) (node (lf 106115288719541) (lf 116561655889984) (lf 106115288719541) (lf 106115288719541)) (lf 7315693605) (lf 3391803)) (node (node (lf 1368103) (lf 918821190637289502) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 131955757547598) (lf 565315) (lf 565315)) (lf 68727060930605) (lf 3383707))) (node (node (node (lf 10134610055) (lf 100066497511478) (lf 10134610055) (lf 10134610055)) (node (lf 97318390243469) (lf 123159530799148) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 828753600431046670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664461525)) (node (node (lf 149534520999944) (lf 138553499082876) (lf 149534520999944) (lf 149534520999944)) (node (lf 11363716799950764785684) (lf 123157382545460) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728715) (lf 13960151216) (lf 1728715) (lf 1728715)) (lf 3408145)) (node (node (lf 990878240020267148) (lf 1080987066341130268) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 94905178124558540946620442) (lf 117661972824128) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7449944167) (lf 3211591)) (node (node (lf 6715398561535624495238) (lf 1080981568917209118) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125908377215173) (lf 96767426232328) (lf 125908377215173) (lf 125908377215173)) (lf 130307497500845) (lf 123158389817372))) (node (node (node (lf 109962438189190) (lf 123158187761728) (lf 109962438189190) (lf 109962438189190)) (node (lf 11142328850567594819598) (lf 963875885051019310) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1080987069898653896) (lf 936831195797438484) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16577650871)) (node (node (lf 10182836931262867980292) (lf 954857689471877148) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098979476296204436) (lf 1008911881861595190) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16980353181) (lf 129756332228716) (lf 16980353181) (lf 16980353181)) (lf 3408159)) (node (node (lf 12886196380) (lf 900815593589293086) (lf 12886196380) (lf 12886196380)) (node (lf 8389107757) (lf 15034024014) (lf 8389107757) (lf 8389107757)) (lf 16577781927) (lf 3162467)) (node (node (lf 128104984289447) (lf 123158725460008) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035937878814244998) (lf 108863463579718) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 132507192090799) (lf 123155906060318))))))
set_option maxRecDepth 524288 in
private def p29527 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c1198d510bd53a1631f869f0ccd3a0e11d836c9d03009425e4e7f9ce60a24663846318b539f60c5856d0395379e2ba8de69cf7379c65c4e79878215b41f94e778ec2399c0e44e7587820cea739c28b1bc139c615786c09cdf09541b64e6d827a320a735cd830ebd39a61db834c9ccf1dec38b4e6584c6114c05b4e638d3e15062f2852b0ccd12f61df854107ad12ee25d84d90979369e0348da69cc3121425c4e5f8c7e155429a4e5d876e05fa72dc68b19720bcc664402180460084623433b8ad20fca19cc33906c20cea72cc03119e1395e2a4859e9cab199c16585ea80a3062c0284e53800e000c09640518ac601440e543fb87920fea728c06307fd25960d5810d05fd1e36034878c826b00c403c800d016d04c609a800f026119be06280c712c919ae073810e8bd719bc28e866a8bd317ac28d85e89c9f11c427884609c9b1a3c27480a11be617141278e4b8f721c8e3cf87228e4f1d443934e49845209f2723c5590379391624a84e49c8702140594e418c7e19a271fc63f0aaa19a271ec11f01da0bf41a44e3b863a0c5c1b64e3987320cca717ce2f19f938de67e8d010c1e33fa71ac0c70bee31d2719c0a1128538c62a88d78833f06240138247033d38be3458d029c5b039c08a4e2b82160bea714c085019d33c604280b699db33bc678860f19d9389e0c881e78afe079a21ec39308793896679868b19d9388e0698235010a09b239dc7a90e75388604280b49c3f121c3254e1d8d1631da70dc08501a138367068cec9c330b940874deb9bd6338270bc193046a007270ac0110a690fc61e083f09a171a2c6854e13858e0db2708c1910af614d2707c0e9021d37760078ddc9a5b1a3c6964e0d99e61a1467a4e0b8ade166a704c38707511e9e1b983aa8d9b1b343d347ad86ea1a5a1eac3bf07a91d763d6875c9c0f06240cf46978d1e1a5a702c05900f5380e347837b0d2d380669d860a9bff19042724dfd8466022c06740bb81ce044205cc0b9000a02ea6fdc4f507b211626fcc143071a04740b34df782860e3c06481689ba70e1c6e94df58cbe196429a4df386fe171434d443d84660a9414e44398872130421e411789d216f469641138226001c08b40818102000c03f4df18b5a10ba6f7c015011204cc6f6c4af09c9100603384008ddf1ea43774401879212cc2be84009bd71a246744de987421aba6f3c191063e080c0f24de5832207ec18f81e49bc70ef431d82b89bc306442ba81ff03c5377e045828f019d377600a80d09bb70614279817e9bb30b3c1b64dd789ea11726e7c16b1b9e033a6eac0410229374e1ba83ac9ba333f43448d049b9f00540974dcd81ce04ca6e5c3bd0a2a06126e4c3c7031e010c00e4635889a18d423d4dc7890a13923c7c7870f5a1e3a6e2c55900860fa23acc77b0eb1370e0b5812d002a033a385c7af0e1537060b580d49b7f18fc3414dbd81d20db26d6c03f05ea0452388c16b1b591b263648710812305340484287850e0a041b64dbb811a03421fec3c907f936e61e483fe9b4f0f246d34db7834e00726dac4ed14d936ce2818a569b63119c6d7c6cf0e051a5634786949b5b034400a812c9b570eec64b4da983ce15ec2bf86ae9b4f16041ff4da58afe07926d1c19103cd3686076812c9b3f039c0964d9d84660a8c14e4d9b829e061a6ccc109020600726cbc52b0cd13656119829c9b2713d42504d91879210026c7c3c90b0210026c6c1910b02079a6c5c4f108e211626c4c6b10d722dba36dc7a50db52d466c486bb0d6e2d426c4cbaf0d722d3a3cac7950d661adc5d94795975e1ac45d8476d8f7e1db2374c7950dd1361e27884589b0b1ad42f08a349b071ebc3aa478d8b0207923b7c78d0f4a1d5a367c6cf0edd1c863da87209b031d643bd870e9aff1cdc3d486f49afb05240a680d09af719541bd86989af3169c2f24d778e6e1ea43db4d7584660a626b9c5710b31168e11985df035209a22d0c5a10a32168a6b8c6f90f7535be04985b51ad11e76367879c9a870df46a14d5d86f235726b6c367054135ae0c9819506d935a6119826a9acf10ac2724d658bc21a8a6b1c5890c291dfe347877e9ac300140684d5f80be03426aec68f09da195434c4d5b870a34d26acc6cf0dc603826abc7470de71ed43794d558daa0ea2372c74d01c21b4636886e49aa708cc15181a51aa2113c1344d51834a099a6a7c7470e6b1ed439a4d4d87960f342724d4b815e06bc1364d4985c634ea695cd2b0c2d351e07a864d094535162df824e9a8713b42df869a9a830b1c69d4d3f86ea0dcc49e4d3d818a140c6934d3b84660db269cc14109da05523d9c68f0caa0ea434b86d59a521d1a365c68f06fe16fc30987990f361b54365876d0f661a6c690c4bf1a4134de136826b034a0ae2539c387070a29ca69ac2bf06191dfe27686988e271c2406bc7ad0e25035606a800d01ad1d3e1d486d38da61d3a398c6d30e611b0e361877f0a2d1cb63cf872c9a6709f43cc87298f7e1ca2698c0e7003934be24284a29a5b184c34d8d2b8f3634a63da87b29a4f050c1c483ad02d234963a286fd8f7e1bf2382c77d0e09348e049826a9a4313042354d1f870e0dcc0a083ad013a1d340ab86f98da21be268ec141013a055c68dc0e107631bcc3da86de875f0ec41a883ae9a3317dc30a4d178852115a68ac385075d344e2d9836b09c9) (q (ReplayFast.packedGroup 6 0x353474641178d1e045a3d7c6b31b091ea61be8d1c8f4b00e4641479f86fe39323c2c05f1b851e0e02f8dce8e23017c388477d832236a23bdc37f1a891de602b8cbe865b151c1964777878e397a3bac68f1be51a7635b8d8882ab05040aa41638286058a0b4c14302d10676347869c831306240ce41a38312068a0d0c1890341055e0a0815682a305040a841538282054a1e8c3bf07a1059e0a1816682cb050c0b241c9831607222d1c2a30b451dce3478d428ea31a3c6bd46998d1e1a6234dc68f0d351c1e3a887068df71d4437d46e78ea21b9a3b4c77d0ed11b1e3bd86c68ecf1e7c3b3471b8f3e1c6a371c79f0dc51cde3d487368d8b1ed436247658f6a1d9238ec7bf0e391ce63df873884631e9411844838f5e120a36cc7af0db1145e3c285168e831e0c28b44cf8ef2133a39fc777099d1c763ba84ce89071dcc241435f8e820d7a362c73f06bd08c638e823080031b1400046c78d8e00022a0c69f0a9e1502723c52b0bc937de02c8e9c9be3015473e4de78792394229fc18f1c8d067e29f819e9bcb0f2c6f84ddf8a0637da6e2c0651bc936360308dde81e7052c079423f832608fa0f1c19103c507860c881e0885f0f2c217415f828e057a0dec18f037906ee0c781ba836f063c0db41b9831e06e20efc19103bd0fb61e383ec85a706541694491879a12420dac18f036905d60a481748eff0e043bf43e9878e0fa21f9c06507e535960328de6999701a46c64cc1878e371265cc4fb1ac932c60e780d4992b121425a407d806e101c03e4c8382b2043c00a80b2804b15e46dc4021804a008465c868919960c8c66043b98b4e178a012cc95004a04e46414025996200940108e5b077232e2663c05b198d0cbe197816d025936fe2a88e949b4b016403c4d4185720aec3a1c3991a811c663a187188773084c1dc834e9ac30e7c0c24cc988561172189c31306d9331e0fe80789983009465882131cd132fe109807899530eec0c24c4780f230a600280d28eab04cc003807887e706441988da487e3358403c4025985201cc01243d78322311a012c02507e239cc6144025997230a40108cc10782158402683f30ebe1ebc3aa868b199204f464180210d12332c6618cbf0a7600941eb4c5b9aae0e9a1f8ccb918520084344868b199633247498ca90ac6012c09d8c95064636fc352857d198e33041f88c5b00be37347364e938afe0c846df4e8d9bfe139407784909c8b03ac27244998932391273bc3bf07ad072e0c581ca87e3062c1f882771ced079e03281910662079a742c54f1d0939ce010813b192a12cc7394e7b82b2043a739c6891995363e1dd834e998b018c6c84cc38c7e15547494c478afe3a325f8c5a909c91e4e0348d8e896312c475147618e32145c3a187848e7b13d4251462f89f213922b4c3a502fd0cee310859884ab1e943c941cd82d604ba023c7bf0e7a0d7a010c021008e017461480671ce5011e0108047198633041e08cb904aa016c02b8ca918b615b465883f30ec21dec38b818b04320edc1a68301039a09c413b8569057109566618021197218bc6548cc10ada0954658821500be316c0c5804717e20edc1a7834d058e0c0418d836d0676073438c87430ec60fc46638625050a0ae219dccb1198609c413b8cc70ade18942d7860a84ab18bc6548c29197233040238bf1192a01ac09b8c831d4201cc19d8ccb19620edc1a7834d05ca0c7473d82548c5f30a40328e72895307a404043f18aca118c1f8407f8a56182a010ccc3004230a41ff807e87a700cc03d407f804230a46618cc1078232e410c807f00f2104c00f8031197e311c7558de7195201542b683f319621d7c3d7875509520f4c1eb8cc9086210cc29b8cc50c5e166c291869f0bc53aae0108c29198632e410c80790066320c09c8c9487ff0f242b9840d07fd1e360c8878c8953007c01b84bd197d129625284d309510fae1e383ea9d5300cc03c4ea78a36182a752c5710b353a7e26f84db09693a7601880789d3300c403d459f8826167a010c02119853a561e3803d1d4939ee141836c9c330c8c1a64de185ca0db22b4c625198d095631c82b8804301cc037856919823a646658e7b19520954623802101b632c462d813b192a378438a87af0eaa04f465c8c83042a0edc74b834f197e0bcc74a4de18ad6062c0e48de1039509565f88cb11ce604f465c8c83042a0edc01c815901ce09541a68e1906360db273fc15902fd39ee2b48cc10ae639ec739c13b1929399e2938529003915a674f85690a8e15d41968cb08ad333142b48e9e9bc30c041388dc28f2f0f041f9433b87820c1c19d8e7d0bf7399c3b045699d32332c2b4804d1962378473982711cfe3a7466387610b4a1dec3cb85fa9d4b114c1f44e999d3232c2228c451088e139274cccb9042a3a62751c4ab09c93a7e6548ea11962012c65c83b71d3e0d32750ccb1042a32e274fc56d07820c0473e87190e861d8c1f94e9d9ce639fc663856507e13a6e0ac8039016939d60268e74865b07fc317859a864f0c9c196836c8f031ebc3c0851683cb06440f24e99827632541918e689d2f15cc202859f8a96167a74ac4bd19913a4e24e82f30cd93a4604280d284ab00e40ac808704aa02ca743c3bd0309398e2d385e69cab3a1c731869f04ba3954747c3a106d93a3619081e49d17169c3054e898c3215bc3054e879cc6) (ReplayFast.packedGroup 6 0x2faa06ccc0101b22f7c5f18365039b052c26e84e10292036c5f3813b1da62fe45f681cd1b3e0c8c25a43658e1e03660cf80450a8e2f8c1b584d709c200d4019826709423004316841501b215d46f740d9980e0dac0a3836517e60a6406c8be704ee286c04e890a8eb31b2428b421984322fe206bc62b0b31011606b804517fa067e01b8bdf0082067a022cbe3180a035c022824717de00d401f870f97be067e09e8bea808b135c27183cf08be2f8c602843301ae0dac1358045007e2fe40cf8beb05e21f34510419f879e135c27084a71495011626b84e3079e117c5f18c05086614f406b801f06d609ac5f7870f17be01145fc8433029214f41ea875b0d92067c0f58bf31ee604ec5f6470f97de051c47d801f00662fac07e81a30e1e1d641ea47cd828e03f447d46238aea078a06bc7cd01ad03660a6814901b1035e06b836b04d6138c0a5836509ae05340a48c0517c6301c5f7881f048e117c1e3801d03220a645f9881904ee03645f340d786d609ac271814b09ae05340a48c0517c61f345f78247103e117422f83c7003a064429487e717e6188c0f48fbd033e2ffc384856d00aa035c0e4827101b220940648be68c4706445f985290a42202c0f68c030c463b6a40fcbef048e052c0a6881f086630045fe83c7003a06442908bf307d210442078bdf043e07ac40547cd97c630141b5826b09c6052c0a384d7029a063c6e4801d08be2ff42198823013a1f327dfc3890755207e0a5814d103e208c00e4fbd9b72206e2038405043d20660a5814d1036206400e4ec38b0201a47614fbb8b92174c29a4fb98aa2153c24f4fb787563ed639d87489f6716b42724fb18326064414b4faf8242049c00e4fad890a128214fc2f5053d3eae11c829c9f530f1c1e584569f4f196c33085349f4b01cc0724fa3890a0f6422d81591b2519b629285190cd93e8621084190ae636427cfc0a700393e761fa84169f3702b40af425189be136c25c424d84a20d541264f9585523e527ccc37d013a055a7cbc47d08b5398e30e8e629f2b073c14d4f939bca13927c8c3711ec50a7e2ab81bc85370a7c1b1829a9f1f160c1124f8d9f12086a7c5c1cf06713e262a681bc83f70a740fd82a09f0f19545c54f0f99ce3c3c6554f858e5209e27c1c2290f3d3e0624680f29eff01840ef4f7d99c61a7c6734f7b812609227bcc55303711cc613e873108d53ca607a8f289eef13a434d4f758c8a12427b9c31f00ca367a7b8c6471dfd3dbe023871f04953dae7b5827c9edb17dc13e4f6b8e0a1cba7b4c6a506693d9e15f82dc836f06dc7b2c5570aa61a8a7b1c229049d06762e284e903391dd627487749ec3109421d4f5f931a195416f4f5d8a0e1aba7adc1d91c711d0636387409eb317542e585349eaf16f434d4f418caa3d027aacd4306713d4e0d282f69ea3151c1344f4f858e0bea7a6c4db08b90fae2a883ea9e97355434c4f4983aa0cca1d4c3a91e8f1b5434d4f4589be11727a1cf1108693d0615f8f3f86f635dc34c4f3d8e761c020f0c57b03c13cee30283a10532018414e4f39859a12240794cd183d6334279bcd290d313cd6133855303753cce2c486169e6334ac34a4f2f870213b42da869a9e5b069417c4f2b890a12da794c64d05f53c9e0e0830a9e4b10942354f2380c20072790c655158d3c7e0338d9e9e3b15f41fd4f1b81fa05526bbcd7705bd3c661b382689e2f131c21d4f1581ea12824b1c5c512c53b8677084349e273c4c21b47318e621dc2789c7670ded3c463b487ba9e1f155c0db4f0d885e1392785c54f0cd214ac2f14f09839e0a5a783c6cf08cd3c1637187029e07153401a81b89df7152477d4d3180be34c2780c56d0391384e709866c9dff03a41694eb980c23ae277ec05f03990d7e13e872d06bd3bee2b786210b353be603180249a8701846a14ef7808e1c7c127407f8a4a01fa77ac03b03713bce32182d29d8715640218ec29de3078c3a181e49ddf019418f81e49ddb00fc2ab82f503753bae2ac804307d937960448de49dd31d1c1d545af8b5e08fa773c52b0a3619b2772c60d08f53b8e01c81590cd60b547648e769dc31d9c39f4edf85de06ea76ec54507a93b4e2b98ed29db7103c2ce4ed9885216ca76bc16b00be386a76ac1e90b413b4e2048de69da316040f14ecf84a60db2766c62708f93b2e2ab81ba9d931d6c36481a0867715bc19d4ec78a8a381c762cd811ced3b0e0f281e303761d0c0dc4ec18ab206ea75fc5590371097e12f81b89d7b01741ff41b5806a06d275dc03500f1118600a811488b7116c26a84609d730a542bd8da29a870a546a1448f891e191c0794eab8b563aaa75bc57f03c53ad60ac82fe9d670b3c70f4eb1847614d224ec49d07d93abe29185e29d5b16bc755c087047d3a8e2b785470c32166a750c5470b353a561a68d41069d3a4e02e80789d1b0e741b64e7d8e860d3273cc3bd057539ce2bc8d909cdb0bcc24f4e6b89de1282734c3bb030d397e16287809cb713c422b4e55820a03ca728c2c705f1393601b805d00f538f673587969be7128426f84589bdf08142ce4dcf8d060e6c6e1c50f02e936a621580909b131b1c38b4d7b8112111c6f2402d9af614ec01687891b0639da6c2c6fd02cd35ee29d858a8bf717ec6f84d458516350e2bd81e29a3b153c72a4cbf80aa39e2641c0e71c791efe0068dee8f6b))) (q (q (ReplayFast.packedGroup 6 0x34a43a586e309d21a6480486390c6e337a804d009055e27bc0398adf2017031c07150098d163382428c85114463fc456a84731ffa27bc1d7874b0dc62b941ec845b1ccf024c7d248518c0a0e841ba82a704660ebc3a386f31a522b944288ad508e63fec1ec845b122a024c733485184660a9c428885509d2397434c89150c9a13e46b480ab1d12056424484a2a00f17b430a500581423d827e9c5c51fa5400e05080e0a00308dc76c406f95e62af41ba885110aa01bc2da86c1200229c41c38dd30e8a1d1c39487211a521a6c34b8ae509ce13a4276864d15aa245423985d907b2288c1148f910496024c0cb845915be137c21580c7094e09e41a78d99037e165c03a8633043d40062da8abd06ea214442a860507420ebc3a387211a521a6c57284e709d213b456a89150bb2288c1a783490b2e0aa40e78f950532089c11c824f0496024c0cb815f1f8e366218bc3851aa901be57986c1157a0dd418b8a231fe20ebc56a87450e8e1d2c23987290e421b8c57283d908b6024c56f834f069207a41808ffd14e20e1c1148f91018e09242e1827904fa03742b3807100de068438981ca9ffb18142cb82a90c790c5e55e8ffd14e2374c3a386f315ca0c5c18ecad508e60f6422d809301623c0c48a4317957a0dd47fe8a711ba61d1c6948ae50de6214442a84e91cba1a6448a864d028e0d3c1a490010b2e19f433c8317063a0db411b853503520f7c2ad5001869e0d242cb82af073a4004357850b15d540063138e0c9ffb1814153823307420a6414e8f3b017a3ff41eb8de9075e1404287874513263ffe37e838902d13ff611982a703f209a27fdc0b104d53fe60618ff7823a058a7fac6071db13fce06281689fe30dd43ba879f0f7a0d643a74fef87360db212fc03b04bd3fb60d282af1da20bf27f5c5bd1a563dda7f4c7bd0da60eba7f3c4df08ad3f9608580b102bd3dde2de8f769fc702f406580cd01ba0074049810702bd3f862768f989fbf0f6c2ad4fdd8ee613b46b88f989fb706b429a4fd986ce09b27ebc2e904d93f56137826d04660ae27e9c0a1049d3f4613e87290e893f3e0ac82f69f9b057c04980dc9f970a9c0d88f23846609a22ffc0a11f49150e2ff86030a690b662a182d89443158c5104f1b854e3c8a5f6c54b17d93b1e1bc8f1a9ccb00bc7634483807a3992118c3c5090506360c682309b7f0a8c6df4f038702399a76ec02f1db93c0602a8f00833b0dfc0ce47b386ea1eca685c6891a15365e1768d96893b155424e4bef87922fba75fc0431d7d08461088f028a7f010c29f4fc9828e1a8c2ed85cd09ca122c29a4dbf874218240e98d74998333046df82669f8f075402b821e9f8b04240af4f29870213b43798d2902aa3ca43bf4e39839e38e27e1c45708b6137c04984a701ea05427e0c371074d39762758e5c993304ec64c4fbd9e4614d41658d3a9ef308cc1d086051a763dce1648e889e47074c3018d749e33036c09e81509e1305a476dcf0501c53b4e1cc8f089da30d9c764c1a504d13a2614c829d010a3c8a736cf1905f1399e27681569cc70e5c1d183a1167a03545a183a1072e29e435b86ad0a2a38d45a243eb808212641f54e5d813e055a72bc2f70202385a6e1c3a31b8538561c283a6862307e41eb40458a9e0112187c31106ae0c3a0b8c171074203522fcc5a50bf137be2818db102c9365e0748ef2893b010424e4d8180b23732603cc5918ba07ac60a44bd829605346034207840e0bea1eac545005e0f5216cc4bd05b23b22608c02f0a8a381a605c0611c3530260098e1487ab0f546c08e06980f063c01d801c8c3b169c2bc861d0c15300601d8c00980b019c25a4bf580862ff25f0cbf517c1300e01e841a97eb30440f78bf49803154c13281b8865b15d41964bff828e052472e4bfd84c23de25f9c7131c0d2fbe0a5814d032201a400e4bed880a0cea5f5c03101692f8e14680d497bf138c0a384d7029a02e4059803d08ad01460f78050944314e40f7858a943707b4010482589da0e0434d48239a4a0eaa40fc0691da12066391874a9017051c3f3c14902fd1f3637d87bd0d3516762a3859c8f87051c0a4870f83021aec0bf462d828e05241dd817e8b3f169c74443ff8aea166a1b2c1470292060214fcd970bc9080e01f829e81b3154406c41cd808219aa06cc44d1cc5035e0268796808b169c708402797f2009c601814b0292011409683230d12302a022cbed008a036406b814b028e135c27081111cda043a06ccbed004e300c3448c0b02722fac661868b181101165f680450066035e09c8bea808b2fb409d8bde804f30045f1814d02960364013801d078e2ff401483c917fe14b40cf80450a8e0dac31680d704ce2fbc2f3854508620f543a9875d17f2166c1018cbf17e5035e2cd820f17f1009e5f1818f17de009c1b582670a5e03640cf80450a8e073406b85970bce10c4600818f17de103c2048bfd17fe15141b2875307a9035e2a380d6839b07345ef859f07fe2ffa2cfc1cd17be2f8c0c78bef004e03640cf83650ea6167c5fe84bd1802302420a8e568b3f067c2cf436583222fcc02a856d04331d743cb41cd97c6063c5f7819117e60dac133814703d6202c04e87c2833f052c0a68e6681b3067c022854709c60dac26b80d90c32169c2b781cd17be00d413385e708b2105410c859c839b2f8c600813d039a) (ReplayFast.packedGroup 6 0x143c357905b1bfe0db482e845d1a26029c11f505d885210ac11f4dff86ce3b646ff505b8afa107a689c5230a561abc68986830956107a82ccccf08e613f47d484e30566165c2fe86011fbe3ba4808c3a303093ba66b58dff06d9333e1ba82b30682320c1d387470de64114667901112863f847744ccf8566084c2cb8341028e042c27c818502be143c1d18ccf0d5e18ec3568cf1816e33c43df8174a0ab3eb420d857d0d05333e0a385fd0c02333a5cdc60505522e6c1a6505194be3f844a94bdf9bd213942be864509561a0a5cdcb9b030d138e26b84e317be11725cdc2c707422e6a758c3a10cfa19e43164b9b828e0db414181850a1e05d470c8de88d5b00f4210462d9ad63ac41b644dd857a0d9c18581bf05410f5e1ba806f0d820c441eb84dd0682165c64183a70e961b8c316863d08e641140c3810b09f2057c04980e120963fc454880c7173518b62cb85fd0c02189c35686ab0c5a061c6b58ccf208a13f47d48dff06da3f7e756823f011e11726ffc2e705c60b2c7ef8534999f35ac08584f902be3534756836d05c60b2c2ad853489bb41441a682c7073a18b40c281870a1e1abc6b5836d0cfe0c8c33c8dc3017a022c6678dff01a616c400784dd09fa139422b83d9092113761d7874b0dc6137482a90579fe22ea282aca57143e01cc8055051a0a20d32829cb23018e29da641c3871905414630085fd058e0e7431086270d4a06143168dc11b860db40928129047e36440028079083d0f5e03786c1062218141eb83411ffa11cc8228185030e143c08584f91bd2057c338809320963fc41d78b190e8a1d2c39c86e301c2413e05e904d9b860a6c08c81bf061d412e1ba8a27149e295c1c284e9084a0eac3a387651a5210dc34c83cf209319342524ee986ea289c527838520223ba2822ca5f1fe22e8a1ebc06f0d820c441eb81849fe70e247f9503580c207921ebc605074205242878de91c3205d405e80cd07ae0a640c9823b1bfe0d3280ccd57075d404669486f30eea39744814dff8cfa19e40c38ccf0c7a164429a8d4d106213f47f888a6999f11cc26e83af0e961b8c317c07301c513764f48ff114090c463178dff09ba41140c283111102052428783a30d5e406411a8237199e370c70c81e7030e165c0d2901104de087c217815d015601d427280ef1c2d333e0a483a3203208d428786af06222a040698061209218f42c88597206a27ec57f81c1199d41260a483a3203208d418880d300c2015c31b903f069a411e33f8b66a08b06141888a8116b2031c822862718c941161d18149203208d41b3831102d6034c02b80610c421a9419e9041869a40fe0d2821e9c53056413744dd89ba18be319862e9a9337f47148d5099070e1453b462f8c3606143e185d90b96143c1d186af1ad618c43158d491b86410c1918e190802079c0d28187043e01d4822867b0266005464180ef085e18bc7424d498c5618c43e183a31ad6143c35785d51a9240d41a68187034a40fc2bf9040a07f40fc822c5d90baa172c20f841700ee0f1c3bb83ed1eb2042c27c8645094540fe1e4903ea06b19f481a4d498f8635ac2ea85cb1a9235d406683d71f7a061c0ae8d4ca0870e846ca5041843e01d4069808b010a354281fcf5900c619dc6c8503d85960db226ecdff09b9156e1ef86650ab540ee28e85190d0540be7ec82fc9bff18e46ff502d89f2057a6ffc629030a0abc18881490a1e0e8c81686af0c763864817817489bb0c446ff84dd0b22165c2c681850292143c1d186af1c3205d41a69035858e19e41b68235046e302406944dd862218f4239903506820694134826f06c6024c26e8dd30e961b8c07080e5017a01b44e78dc3043e143c81cc0650ef940d618883af0e961b8c81a8184939f273c54b80c5130d40d628783a30d5e40d41a65037940a397447a50358746143c0a482c7064619e433e836d02ea08d411b80bd01a603846048093036209ba6ffc6210c4e1a9435686ab1bfe06124e7c0c3018e273a819c36d046a034a6ffc1491ad60c442f686010bfa40cc1a081a504d209bc11382350126061c0ac901102ba3fb421784dd1a9a37fc1c38dd30a6a1d14332872904fa031c5db503382920d34163836d046a061c6e08dc3024a04a408f8d911b9209bc0ae80ab2063353470b4dc9835e372403c841a9b83350c6e0833c8cdf19bc50344dd86ea29dc548838509d20eac3a386f31a523c0c34c890f153e19340858fec86230e8430282a7046635d479d826905c60c4469d84dd0d5d40be7118cd900c6107a686cda51b85336602b8e229437336450d8d0ca05b0b8c767502b830a143c35747138e260682814c6450a69409e02b8dc2a04b143c0c2502381260392810c421082e01746c8501f80b6077a6a4c2330f863524133501d87b2115a80dc0c50a0605a280cc269202f0b8c1b650158a1e0e8c35750138216057a808c4fd0162057c177826ea01b056417e431d8c1214d2037caf3157a01bc18e86c1201a288c7f88ad508e6403e3198cdea01b16d41ba85d915aa13a4804cfe90d35214633c8534863b2af4579806f06ea1b044288a71070e374c3a287470e961ca439086e315ca0c745118ff104522b5423983d908b6024c56f8249018e065c06e827900da01cc0df89ef0b2e088218ecabd10a229c46e9874715ca1bcc18e8abd06ea21445388dd30e8e)) (q (ReplayFast.packedGroup 6 0xe741638d6b06da08dc0c390970c9a1ddc2d2863b0c7240822d2c2410c1a0dd467283af19b61d1c69486990d2e13a42d2853d07a21dbc2e350658d4a412e31086291bd538a6300839d058e0cd419b861b0c5201940f181a51c520bda821c101020e00726ffd0a50d820f5c0378dff03093f8e4eb8bb716563e8e2818df89ccf34940b14dff9cce061c3028f3b202a143c1d0827104aa1e2c66f82a90c6618e427e81491ad635341d787450e961d2439c86e30dde37fc1b6828302ea0464200841b141a01cc821441b89fa042c1ec815f1bee106a6ffc4fd0ce2412c0398dff16560e147f14dff85920b2c27e810b07b23e8c0af9055015a37fc74e504b941a3e8c5095043827e03d420b8ebf05ed3f8e1648fe309b933c61b382988f17052482284f90216057c678800307c200c47d68fa084ab3fc430684730c6218ec31b8b191a2a41146718ce519c21d2c27c810b0b86157c371815f0bf2024c12a8fa50f16162a733cf3b030e289c1c2837507561d2c3718a5f09f2042c821815f1cce27a279dc2a71e75410e513838506ea0eac3a38d2914be13e4085815f0126410c7fe85b520ca1a6c2748a4ea08711cc8254f3b8c0a40542878149074208cc69d90431aea35ac79d82cb0afe3bc42cb81a51aa23b4411285d91eb201dc6a6815d1c41429636083d7214a01ba855c01d2153041c0d982f6a14f10047ad8d90a14b06147f490a50c0a405433f867d0a1e052485082c706ea415c23990a7055218cc31c90a9215542b61ec845aa1570be475f9020a15319e433f867d0742193434c877f09ce35348549085199e3fd43ed8850a1530f6c81050a78c0a405433c867d0a1e052416383a1214e19340c3847309fa0db417c8d4d210a154c2c8863ca14f11cc30283750d2e1a642da84e71f5218f40c38591199d429630290150cfe428453250a38c9a38aa850c2c70c0a0e8415382331a76410c79d8d7ca13f34940b4500589d21714802509d870e0e244c3509b86ce0ba4133509983aa385a84bc2f905f606c40ad90959a9a14d2849c0c313c542462df8ce28efb079c3be908f80c2370a846c1a5043a089403a877c9d4f14647534eb99d721df40328174a1172c64548908714094226113836ca10f0704666508586ce0dac316508381960072226c41f089a1072840c0cd03a20a82325c2cb0c9537fe0668dfea0ff325c6d28c2ea0fb0be417d803f037141ee41688310a69235646a88d90a6941e61f982a0a0ef042c27c815f04ca0bfa806c2c900393dae174815e9dd3181c30483a10292143c6a68b9a9bff05d46d2813300ce106a5cdcd3b1ad60b2c29a46f589d22e8a1ebc06f0d820c441eb8a3517362a043928b4f08e63ba437a82b30c6618e41a08213030a138c43e88810a1e0e8c80a905b1bfe061c27e836d20ba115c2728d1307b640a237acb9b1dd228d45408725169e1bd42da85c90ba61f343e1892d030a143c1d1901520e619ec5b346f597363ba451a8a810e4a2d3c239863d0b22165c2c681850b0628d428783a3202a19c47b5892d1fc21bd4366868d0c9a2d847cfc4f507b23f9c24f4f6b89c613f4839852b1db216c468b836708ba3afc1ec866720193ba651a8a810e4a2d3c239822906fe17b42fe860116b2031c60189ab02920e8c30d86210c523ba44968fe1013a1bc437b87290dc61c8c13d80dd049206fc036819703d6087c4fd4ee989fa3ba2601cddf071e3daa392c22906fe13a42e280a11fa61c943b48c0297bf09e4181816297372e6c3028a3510fa220483b85b51f3e17242e984730c561f3449681850f86143c80a885117be419c1a647cd86fe13b43e68fe097bf0e8427e8bde9f3f41dc2da8a35169e13a40508f9f0ee941de3028a3506fe21f44409059169e11cc7fe863d0b22163483b892d09da3f8437d87bd0d3219345b084f507b2115c68b834d09be14d416388510c9541de440834d199e40540c2505986fe13a42e280a10d363e7e3dc8767180710ec2128b5887af01bc360831107ae300c2da83750c6241642e485d30c3618ac1d787471a521a6c34b84e70c9a061c3e181850a1e0e8c80a8d4d1ad641cc428867b20b60d3403b807517920f6408584a702be12247cf502b873a40aa83ac4fd02bd41ce27e8d6b1a9a14d4165864520e30db482e84e4a0b3300c2da8375075e1d1c3908d290d36139c27484ed20b22a44527894302163e44830c09302bd300e60186330c564182837cc0105f9418623986050ba641840c348518cfa2142830c7c3074213f48308341030a143c6a6906717bf41bc0af844908a62f7c20b506f9ad60b94083906d820241ae1b6906984720072833c1d1019a0a6a832c4fd14be0f640858fad14c9418e1b68227049d41863e1834d20c21a9c6a68ccea0c340946f44c038c66061c30286310f860e8460183410b2e411408584f9030a057c2878de919e201dc3564c038f860e846b586050c5616d41ba83af0e8e1c84694869b0d2e139c274864d114e293c82c810b02be024c600824f05fa089c16382c905320a74744878d1cb2300a3a6c6d10e9941665d1877514bd414614c90350539333e0a382c71d610f5e1ba806f0d820c441eb8b9b05660d042cb821319060e9c3a386f3199e11cc82c905107b21082774cfa91fbe3ba282ccccf08e60acc1a082130b2e4164808905f89fa3ea42718d6b030a) (ReplayFast.packedGroup 6 0x42ee11785f104f942e61b1826ca16f1bf480d50b386e63972858ca1703822aaa857c6fd214f0e2480d50a5966a3f7449050a187ee12ea7b9c36106ce3dca84bc4d309be117a849c19705fd42360ca900ca11728547bb8a04a107024c83ac69b1ae23c0a6b7cd290de613b47818d6f0d353d362688f4ca0e708dc1b64bdf82861bf43948bdf008d419627e84f9174541663a680e2a0af278c3bd89769d231a3c39086c51fa60af47488baea08f16fc114824aa08b424c5544fdf816241d27bdc8ed0186243a7b7c36d05ee06bc70b4e9185ee13f40cb8f7b02bd35666ac87029c53287c7f0890e9a27015c10d4725857a011a382c38f02d1187e694869a8bfb031c5ac45c782960b2469d448f89da0e046ff815484131cbc3828162835b0334841406f84a60f5c037861f035a08240c2441b8cfe0cda104ca350412143c3028de90cf219fc33e839d058e21f44408b59214e3cec5a78e911a262d840ba841b030d082651a8a810e4a2d3c2398149073a0b1c10485fd030e13f41b6861b1fbd082651a8a810e4a2d3c2398149073a0b1c43e8881202a19f433c8fbb030e13f41b6905d0b8d06b6129806f07ae187c0c28a35035a143c3028de916c20e8c5ac8f3b169e11cc10480bd02ea061c20083d90836165c20b441b88e60fcc20d86390535082651a850f035a18145ac8f3b169e11cc6f4887d110238a4154906718d63ff406581870ba613f4388848f04120072247c2c9020203cc17d848f0912199a79dc7751e224012748c4731f763ff2714cd1318d618ec6314d1393f601cc1d18149019a032c0c38d13185e3a747548c4902be028427e8b4e9a2721f4440828306da41641648b4f003a336627e8209820e3e6a0d6ca3515021c945a7847316b2031c6358a3515021c945a783a30a1e2bfc5ac9045125a1c440638cd9071608a41bf887d11021a3c0d685ed1d7209f4395862917ee325c66683030d8906b61d1850f0e22165c23990150efa06b45fb863d192e333410e85b50606065c7b741ad8b2e13f423983a30a1e052431981ad06da022c82e823f01a6015c68941ad8746143c80a877d09fa0d9c1648ed9035a088403b8075003a3a44046845c835b0e8c2878149035a08248394cd995022bfc4fd82b303821e2e6318f7f1999187e30f81852142061c3c590471c511e2e82390148c3f187c79d81848c3f06143c5861e98bf37dc0ba478b8746143c2cb82af2119187e57f8a8116b2031c1d1850f13f60704039878b1d72317c6668c2d0c3e336402b81af00f1412e0cb82f6a08b031c27687a89bff35c43bf478b8746143c80a877d199a18ec66946018e461bda2d2c0bd1b85094e129818484ab02ac00e4253830e01bc1eb86c11bfe169412983a30a1e052430090150f160db412a85230cf608fc00680150116429212ac3a3029201bc1eb86c11bfe169412986010f160db428790150efa21046a68d6b20961a0c12a82b30c6618e431d90570a6a08fc0d68087011e156c22e9044a0af143c0a48d4d074616c411e84e51a26123403b8075003909560a4904b04aa3332825c51d0a5618fc8398e2b208909560a4836d044e0dd43478c83074e1d145fb804719ca2104341825504ee318c388808b192e08fc18185b11b8e2caa3c5c3a30a1e40543be8149108235341ba8c83074e1d146b5868f057a0b2c164878b0b1a19ec5518f6b056618ec104822100ee01d400e81331b860214046815f09ca042c24842098412416a3c5c2c905960d9c15e8149108235341ba8c83074e1d146b5868f0d0609547b582b30c6618e431d878b0a6a06b42ad8221208a01dc03a83db003a029c22d478b9db21e2a7e7c64d0d313dae6728bf7199a09d402342559082287c12a8a9f0f16042c775c3d91f59180642083a30a1e05242fe860106da08fc00680150116023c0ba813309ca12bc825484189fa13e482246018c0217f41ba8c83074e1d141d181491ad61a3c15e82cb0c521a9430d862119c22fdc6748047079221046718cab0ab6091452f48418aae1a1467343c9a0f614d4114884084a7061c1d181491ad6143c641837507920db411b8dc920ca40543be83ab0e8e34a47e78f6b0a32163412982f705f2042c3334253846e08d41ba825304b6069431e8ce3189211cc217908b09d210cc34c8cdb0c9a3bac24c82fa9ed70dd484b8f6b0c9a1ddc2ea81b10cca1a6413784e90c76116c5d14fcf846e08d431f864505f60be40ad825309ca10bc2398cde9ed7425c29a866709f235326e4c2591f9d0f261d181491ad6320c1ba836705960b24857901507561d1c69490b120ae3dac85a82e902be139c34d85b504d618e431d83c90afa42ca1e4c1a50a6a302400c83c91b9142d6136863304cd42ce1b39057035e0ba40af84e709fa13e434d83ed0b6a105c31d826a9ed70d9c2e585b304da13547b550b186ea320c15e90af202a19c41d587450e961b8c39c809321660c3408c90b11b8542ce82980e0a16302f40498c8306ea1b941d550af85960d9c1d181491ad6143c2fe86010c52186c134826b0362057484a50a5826605d282bc5d5036209b27c2c15d01623e4a3b7c3871ba608a47c287448b4b41940c290150cf219fc33e850f073a0b1c2d28187029235ac1b68a6520ae11cc82e84fd1a9a3eec2e3c45d08ae05641ed83d90cce0bea2d2d0150cf219fc33e850f0292)))) (q (q (q (ReplayFast.packedGroup 6 0x5240bb816b023e049462b8f6f058e30bc6668c6303d6036c1b68cab04b231227b7c2c720e6205440988f50d7221441b68f6f1ef206c42ef8e17007209ba829c2ad21d243dc87e905321d6421c4b59101823a318c3c28c96a1ff15c43575053a0a643de87d89eaa0a7414c0b590f6a1fb27cc87dc073185d43de617813b192d43a615690e921a6016402b90f714ee261c08e8c96a1ef318c875c66f0186421c4ce50e9a1a6435e02c9026a0a7318c82980c7210e281a869cea91d3a01e40d782f721170d9c1334fed834a00cc0188fec9fcb13e47f250378362152417c4fbd8cce14d424d8d4c9ef30e040a790371ae2422a7a8c2e906d93bee2a782fe855b0ef41564c5780b2315c03c4ee38df23c0a75bc3370afe423c0f14e71824a39b608f8e6d030d315e0d790e8855b0ab462b82b89cdb05247138e1706d9389e0d7810705ed311e02b8c4698af094c10486f585aa01bc5a145378156315a156c2ad1ce108261298b6f077614dc1298b6f04120b1c37a8e271cda1f0c3a14e6d8722279455580c317f32fe46318d8d06d9389e1298b6f04120e4437a82c7066a39b47138aaa9cdb1a946ba4e2784120b1c1298b6f07220ccc37a853713ca030c6fecbf918c60db402f8dfc84131bd41298b6f041214dc4f28e27142e0e4c11988df0d722f6c2c48bf919c239b48288575053139b67e58efb1d4606c47364e27955642c4061878a8eab01643aa4be7800e04ca29bc253029208245f386f50e8614da6a9c1db053114de50b8b6f072a01cc46f82c7185e14dc199833700b63ada29bc2c70292049408f85368deb094c37a4be784a6082437a8be69a930a7414b857b1983016c0f24be7942e2dbc1ca807317ce08cc0a488df21ea42fc5ed90510b123f2c67081b11ea12f9e7bc8c2e8deb0ef45b745379d523dba104c25316de0ab437a83910a6e069446f8cc10436073c37a82c71e5a06941298b6f055a237c29b8391198208942a4821b03aa06fc4f288db15560e3c0618d4917ce41cc1b68851044e0cdc13c8119041133060d282c705ee3cb40198181028e0564085810106da09bc7428cc08deb14dc37a4c5782b2029480682f68deb27940d2825316de0ab446f83970d721bd410d82250aea315c11981d104d235442a387c31f96386c21e42559aa2029412a4c579556368c06190d28deb2cdc4f286f5023a016403a805718ae030c64e8aab1aa611fa37ac8df11b6060437a82330b8e354401880a500391bd64f28aab1a92030c631453784a614dc5b78395058e3d240d282f7055a05dc4b0814903d2237c46d824106da08d465586f5003a00e40208c4919b6027c1ea46f5820a2f422e5c6f50b963ef23d5c225043a016c713453796de0ab41ca817712c205240d288df04821ae486b82331a7609a46a882cb0b6a024c29b8031007202bc10d822505fe2ec42c1864d008a13ac80a8671178a1a347b087690f5514de1198d51034a09a42e3814903d2237c46d8e89035a3f2c6e185370a9e168c2a882ff08f633dc010802f1dc5435e0f490e7043608746558b931cca104c66d509983ae0cd27a4c1251e91412623d8cde84a70e941294fcb8742435a7bcd0b1203e33326f1c5b508b9330684c833484a7094c36048699ca63692432c39f1a751bd62ea8fca84a7094c46f88db1bc60a9c1198187028e43dc6a880ab1ef1094e6f182a721ee43ac0c382331aa202ac05881a504d2051c16a8253198221941c283751aaa1bd2432c2a710d221947bc46f584d216d437a86970216412287bcde3030e051c87b46f584ce09a405885b50dea1a6a87cc0ab04cd43de15382330e86061487ac39f0c0a42fc82850f1818e2f12872c129066d402e08e830c9bc7378c5558387030e0ebc3a2874b0dfa1b8c87882af034a237c46d814720160b1c1a0839d06da0bdc6e48235020e040486d801d0c56075410e500b855e069487283a30a1e1df480590f380da087c2cb8b92a017402c55550f19bc6285c0398aab075e1d2c371900ba0162f127f6cd5106ce0bda6f1c2d504a6378c0c38fed06ea43c43de86d31ba62a1a878c341034a0b1c17b810b1e5a193434c869709d216d45d180b121b53fb616a8253030e378c641837507561d1c6948b8709f23f940858fed09d22dda877cdc3017a038a7f6c69b0d3216d43268feca02713e48094de3875e1d1c69482d504a6378c0c382c706ea051c1ce836d170e13e47f2810b02be2ddc12c84e91f9e0bf26f1c2d504a6378c1a690ed810230bc4ffc07313fd378e1a682d504a602044ff80731bc630ea875c399046606941a081cf04d235d430c821ca1d300cc17b50e78a1e0e8c3be50e5955627947fc8b36a16342c459b50e386ea1a62870c67f0d5d437e08c8166a197338c6558245219543763a283ae9b93051c6e4836ca097412c12450db834a0abc13750d98c1237a286bc6090c0e2e6a86ac0930142057c27e8bb0a1a7018463150d1a03603146ac50cf8eca3d82866c0d518c5432e5fd8bf70e4a0bda40ccfc110323e425efc6fd01862f7c2648168a193316c72e50c78c9a1a32862c1ab05ed430e67186a31f4e182467290150c1e15c467050c187420d9c16590bf20a2181c29a8fa70bb61a8a85fc3a10c120a642bf9014a17b0e842878d4d0a6a06b430482a09d73024c136477d8efa3ae480a41e18746143c0f0877d2029) (ReplayFast.packedGroup 6 0x1a7c0098c35102a13fc0a38255041206146be8d8d8a1e35326bec6610cb6198c0a381a503d209040c283a30a1e1df46b58cd106ce09b405583ed08f633dc73280208f170b1c3c5839d20e535be3318b6099a3143c1d18147034a0bdc713836d20e6040429a8e1718af435c1108c418ade43fa61ac6b100252fe606380e0902b08240c347db879a0f1c253478b873a0b1c3308fa710a2426217ac233054609a212ac25504120d9473e80130412061c27f818506ca095417a82b90bae1a8c1a682f305ce0e6c737815e85eb004c104818709fe06141b2825505ea17742e7834d058e0e6c1b68d6b03ae1a7c17e850f020e04046a6853710a2385c847833c84a7094c6598cd118690bd61048013030e13fc0c2836504aa1a8c17a865b0cc20bc417380ab069a09a41cd8193046e14dc2878d4d10a20cf4708901484a7094c0f781f1194914de0b78125023e40c2130c38d1e11095612a820900260d940c3818509fe0cdc6b585370466171c69d82cb0a1e35343c586a30bba173c1308fcb0a6a0bfc80a857f020e42f23c5c4ff0a1e353469d85c7046635ac33082ed1f96057c80a80ab035a41e46e145378026082412a86b10571115602b805b052d095619b820900260d940c384ff04aa1a7c17a8dc906ce0bac13442f584de0bd40af425589fe1a8c29b836704aa115417f425585d2095229bc36d04b60be219bc20920210c1e06d8c2e84cb07bc670425584ca057a0ebc2e303ad094e61281ed1855082635a801282a7027c0a9418d87023972009c013072e404205dc3811a7100060c680008027094c05d8013060e0824440887d030a052419b8d3b03a209540c3443d87e64052183c013017608246ba86050d81082600980bb054e1b02022c0c501c5004e1dd8307032202ec15282330412004c0d28d5103a209a40c085370162147c29686b90bc5004e10480bb0302051c3a180bb04120604152830700261464291857b03ba10f470d86b91ad2051c2f18fdf213634ea009c1470466079482880131f9614740d8826904ce011475a45cb80e630ea22ac15904cd082605d82a5060e06441198209029205dc22a81a51aa23dbc13487df0b961f7c0a481910b8e1e2c6ce86a51f96168c2a3847b1ba11e2e3ef816b035a00c401c80af08f617f664e8c3b026e323222ac0bb054a0c1c19bc149046642fc3a18ef1206a0cda183c3bb060e02ec1528455034a086c10e8f6b0301115605d82a5060e1ae405d8d7504660a5c22a80130412181c30485fd028e3f2c0d8826904ce153c75a45fd84660a5c02f831100ae004c6ba85fd0f16382c5f08b9a8f17000c00681b104d2099c2ef80b48bfb25ac4f988f5140e0e341c0901b1ade1bfa22ac23301a235f470d801904ce06c47e5430781760a946ba8233060e0d140d2821d1aa209a431085470b4e178c22a8ee8860f0eec183455b870235ba183c0bb04660a9414b816b060e0c461638332860f02ec1528233052e0334869816b02ee052405e8d75041243d42ad83110d4a01cc6208c21060e30b22adc233102a23d47e58f790362177c134431193e62484039838101c635bc36f40bb84a6156c05d82090d820c445a1425586ce0b2412a455b877602ea198c0931dc50ab61c084ed20e9078e6ff8f0283af096c1b640bb855a094c05d888110fa075c0f181a50ab60b1c0ea82f7030e041c198455b8176061487381d683c7156c0c281e300c20cde0328dc283c70b1c44081e30afe39b419b455b95023dfc2fe8c6283af094c05d81d715fe06141638333110239c20ebc0bb055a075c0d2821b1fda094c43e8881030e0cc403a8b42866306942ad41d784a602ec54082ad210e27ea05dc2ad01760cc40d281d70f160b1c0ea82f70302389c0ac810b020235444608e168f171e2c4e78bf88f1706943c582250aea368c030818106ce3b446a8862b0162273c23d8c6a8d4f1a0c3538f2a8f1706940c8805b1fda368c29381810ab714dc6a883671cad075e10482ad06623dbc0d280bb032205240bb87df121e439c16381d71e5a41cc2ad8225206e14d432e89528ab73dbc0bb8191034a0b1c79681d703aa08147f6807b0ab6318c337c0c71299156e0a482c720e605dc3ef816b066e18fc29a854f0ab6254a198c331055a02ec0c087db0cde0b1c0a3836d1b1a1e2a337c1bf21f619ba3c5c9cf18c519be337878a866302ec0f082c71d6e02ec0f080650662078c2bd90148fb7016c86940bb855a082462b81a5043608747b5818102923dbc3ef87db121e02ec16383351e5a41cc2b8863f0a9214d27b7c1a507023dbc79682f70c9a03d43bf8d711a713dbe276838106ce3b446a885b521053dae7f681a51ede3cb417b854902b2042c0808d5104de199c0c982350c5614942988f6a9edf3fb40ca836705923b446a885470c5602c405285e30a5a148c7b5c01d00ea16626fec059025902ee1568c57034a086c7f681770176409c0a482ad1bfa40cc6e14dfd829206541b382c91da235442878dc300ae0214710801d08aa353205dc149055a069410d8fed043a01640b5816f00f610542ca85970b1e35ac6fe8f2d05ee41cc05d865d1f7937f610482bd06ce3b446a880931d161a3c63280c7164625341c583811e063dac3784c57a0a60b1c1998c57055a08247b781811b9230bc6fe80db189143a660a8277186d3dbe1638333066a)) (q (ReplayFast.packedGroup 6 0x93605085c1049a3e940728617032e27ac0368f8e845f1a7436080130d3a1f6404d8177045e095c536422f813605dc1cb80130d3a1f64117822906fe273c2df8bdf18d20e2c4ce82c71a421ee439187252026275a690c6972146275a634c9d706fe1a3c809809320ae1c8c3dc869b0d2e13143268ef7057a38aa5efc5bf06fe08a434781470286030c1c78c690f621ee437e872917be011c391816304f20af408c81bf0e4a0c448098b2a98d3050c1bf868f0d361a5c25f864d02d21bfc39086c5057a0ad24e7c37f0fb208a4347869d0136278c8228143071e273c38f8bcf2026042c3928e91058e1bfc7fc8b34939f0e3c0a186fd17be011c0b18b35057a31a45ea422f81360ef40bb839700261a743ec814714d625dc06189cf058e08ba634c1190835273e8808a268fb31a7404d87d902ee1b023ecc69d0136004c0c28a1f15562aa42df83bd0fb22a4406a89cf18d231942279013153d1f6650f8aab155216fc21885e919c51a763ec8d210d3a0e1c0098a6d06e20eb43a2874b0dc61d1c39087290452026c5e280c704f206fc5e890130216024c392824f0492039416385b5032e01b485890cb0c720882690c7d90d72026c16a806f0d72250c114837f0d1e2e1c809810b01262d0c6e983870e8a1d1c3908d290e4a092415e8197008e13147e782fe9287004c52147d98d720b54555806f150d1ea60a38d4d09fa229a3c5c7591dea0bda3bec7751c9607823acc2f70aae0bea3a0c06702651c9604981592095194e1cd8f488c030b1c7f744998452180224ac68506190ad617c836d032e089c1254263821638ac17f82cb1fb508be1b68227045d095e4f28bdb0452030c3008bc484ab153c6bc422f8c02295a0f0c0a10b8a09320e2c6ef027d046e0398a168137061c35a809a81f74224131409b830e03ec4b0801312060dfc487822904aa1ae44af85bf072e07840a4850f0f3e250c04d82c705f2065c82387230f721a6c273895320e212144ac409b81f6243c009890312c2095435c81e10a1e0e5c4af87dd0fb224843be822f077a0e2c2df868f06fe08a46738bf718c63334329864f02d6325c08d83030d8a3bdc3958097013642ec0e2422f87161a3c1bf8229077a2fdc6668277045e339402386a5060a33a2117c5bf0f32184a0f0c0fb0d72257c4878013120608a44768f7b0f1506261d2818681f7061c0a0825500261ea407d8a6d04120df411482630e4a0af41638d21166d03ee3d486b904aa03ec04e8229056a0b1c13140fb89da0e0435c8255002629ac07d82c707220be417d803f01ea34e437d8a5f0f7a3ddc34d8a4f0b6a13d40c081490a1e0db4838905d092a34da07dc0130d7229ac415882f09da0e043d4814104aa095c24c82bd0302439c0c48d391e0603ec07b8095045e1ec434d85b703c108be1c5868f008e08bc0f0c3bd19ce3334329864f0389062687382bd00260e2c415882f07021a3c0a082d50de21bec02387bd045a08bc3bf86530c9e1d0417481e103d20ef46668cab038e1d640c447419b4603ec07b81c5077a33320e2c1c7038a1d026d1c3bd191135f602f812c89330e2c276838104aa004c17c82fb1e5200fc07a86ff1a723fe437d8a5f12ee1ef41cb850f02923ddc34d836d149e16d482e84f5093234de22f8087016534861c58047077a2fea392c37d0de21c7c0a88d210491098e1be82f905f6065c07a8262856b08a404e837d02821a3c7f086f10dee1c8c124877b032e2cd417c838b0e49078651382b503c2421c4f4426384c60542690c0f52125334602b80788f53004c35c87a8986b14340ba481580e604fa3d4caab143e3f74554425584aa061a337c6d50efd095635a82548baf0b1c87242558026095435c85d712c2240c4af866f129a17dc36545d784aa1ae440a809d186a2f6c87885d70eda2f142fb8d210f5130d612a8c35102b004c3268a6d070220543bf87b90f761b8c37c80e3027a34e261ac64d066d06761bf819d1c963f4a601c50d025205d240ac013018e295a3c5c94d0c0317dc60145d78dba038219bcdff1fc1098e300824884ab1934009825484af429451342559556243c6ff8e28841329b404e89608027004c1048255102a051c27f878b0d4617742e78257074236fc6be8b9a84af004c40a84ff0f161a8c2e785d70bba16d40a38255034a30d41a08337075e1d2c3ce8cd10a1e439c1d18d4d1ad6098c17e836d020e042c08082571c2e435c10f85830c2e2f3a19bc013102a1e2c10484ff0d46095461a83410b9e17740d2888110fa0cdc66890e704c60bf40858b6084c7143c0d282cb05920b9429a815f188202ac0528263043e435c00e4cd18412061261ac013102a13fc3c586a30b9e17740a38255034a082479682ff032a0d8416582c701ea30d41d7874b0e921b8c37781850a1e439c6a6853518820884036813f023243ba61ac013102a1e2c10484ff0d4641dc5b0478b84aa0694009878b0d3e0bd23c5c0130cc2196c331881509fe051c12a82090f1617840588fdf030a436c69b82f305da041c08083a30326143c6a68da30efa33423c5c0130cc2196c331881509fe051c104878b05e60b9c0af8185015602941d1850f1ad641cc6a68535170e2f247d7867b07ea12ea3c5c78b1869368e1cd8f491c2e384a3c5c013102a13fc0a3825504120e746b5878b1afb40946a64c358026) (ReplayFast.packedGroup 6 0x3ec12ac3c917ad0826352836d038f0a4419a40fb8302052407f82c7038e026c1c983c9041203ec4ac42098c9a0cdc4ac40fb813a03ea07fc09b0726004c0c081490d72095446d88df0412312407f861d217e16bc81e86070d4a14d466f847d0b2a37aa2d7c61d07261f6414e8039006205ac6d18c2f026e325a07fc2091892046c07f8c2e84ab1ae40c081c7002616bc35282550c22257c384c5bf19c6339c6748d790d0a151c67046118e1a0cda12ac64d0c2216fc12a8ce28b5f026c1c981491ad6143c0099015144216bc3ef895f0b7e273c41645af81360e4c0a48d6b002602747ee88d9179e1c242d74a218026026c326863f0c220cdc2df882d19c617a468e854f09ea179429184291b8e1a0a2d7c5af1891273e3848952933b12144a1c4f507b2127a47ac0c5112b35647d1482d92be23d42c48ce319c2151c2cd85230bc91f661c98e430c3a0a722d7c6e50b5d0846092811f0039071e009882d106229b404d83930d72060410881c719ce297c38486a50e1b1a1c674470992ca05241c990670e1a1f620e3c0130c9a071a108c50f14d6240c1c089e901b216246178feb19c203fc86b808100f200dc5278211082a3104754845b1df6166a0f1c5a500ca0a5a0e3c9031b6a29b40f18709038d210671c816b1f2920661b382cb217e3fd429a47d9872635ac17d836d020a41a23c4cd0b1a0d1dbe32e8a5e8e1b0d9c16481ad05391c261c08a5f09ea1dfc3dd86f914ca290c0aa848507b23c52372c03900760bfa30ec367047202cc01c90c48c232f6c19b895e83c729b40f189028b4b169414e45af9c8602cc00682391f56169614b857b03c9093627a8dc6845f046c1eb89fe838f071c481809f149d071604585ae81ff3a74018800d0165036603989e88137026c00980ff049a08bc0a384ff030a143c1d186b1056e0714163834106da16940af82f30d4616ac11f800d01163aa46018dc30dd238643578ea301b2187420e8b8c8b4b03fc1268185074608bc0a381c5058e0db404d80130a1e13fc0498eab1d5a1a8c35786630646370c257c0bd08372d84178c6e5075d071607f822f049a06140a383a30d62143c20d84ff0026026c3848387075e1d143a587290f3a0bc40af80f505e60b94351836d0b6a089c2d5823f001a022c0478dc309ca04646e684af0d5e17b413e81c501b620643098a6a838b0ebc0e2874885e3026c07f822f049a06140a383a300261c241d7874b0f3a106c1c3834d21ce1ac415b84ff0126184403682f10d4616d4755881906da29ac17185a485e31844036809b01fe08bc1268185028e0e8c0098709075e1d24366834d21ce1ac415b850f0c9a0bc4173821f06da160c75686af0e1719c434646118126026c07f822f049a06140a383a300261c241d7874b0f3a1b8c3a2873908360e1c358850f09fe037405e8dc302321c2c35185b51d5620641b68a2714d60af418683090d1209dc308470b8cb60b9c1b680871d5a08fc35785230b6237b43414709845e0934384901316c11c2607f822f09fe09346b781591a6e2d82374cc3318ca036c62545a5843e160c30b441b81fe08bc27f8a9f0cc6042c6978aa2849b0eec04d41c7813a38ca07fc09b002608bc126817701fe0d0420d8a6d15562dbc50b838706e201cc1d3874b0dc6071a20dc22f049a05dc04d80ff06820e6c16382d507ae2e34601867f1b8240aa177c093202503fe117824d02ee03fc1778b92860704642d242ef8136004c5368aab04522dbc1b88c83074e1d1c39082490e961b8c1a690e707460c0c03682ef056e085431d86290c662f1482f80c7060b400c5d842efa1e61b02124c19705de4354124430380262dbc5368371074e1d2c3718aab038f068487880dc8343024c0a2d01317a103fe04d822f049a05dc1a681e900260b541eb8a87128608a41bf87d919060e9c42087450e8e1d2439086cd01fe0adc306814500e22c345c38897112a404c0498f91049216e42e181a10e121c2c3c48629202a2dfc33880c70ede28840e3868d0c9e1b0a0a2c94306fe0e9c3a586e3170e404c0498b7f018e037207fc69d02ee08a4641837f0d1e0d340f490e7029e0b541818071161a2e1c44b88952026042c0498f91049216e42e181a10e1a1b24374841b01fe051416180468607320c34790e718562f740238b0d060a0c0c61c8c1f0d4a05ac874469d8d3a041c018815e8fb308bc126817701360b541eb8b428d3b435c03d441b990e2fa40e38047058a145a12bcea91d3a057a126cca9013508be734809b8d3a004c11786b1056e1f641d1809b09fe051c12682c704ae0db411383c914be2d9c1b883af0e8e1c845518387139e1a8c2da82b487930e8c094841a849b026c3ec8147045e0e8c6b5869d00261ac415b850f09fe267469086a30b6a34e41b88c831f821d1c3a58bf717f63df439086e30f3a0ad415e82cb0d8a08a4554824d1522176c2e683c9188233843428ce90cf62a8a69cc4ff16c2042c69bcd2f16cd3486009809b045e1a7435882b70fb226741d181470c9a34841b88c831f821d1c7be89cf044e09141b682eb1955348611786630d3a2d824cec4ff133a297c0858d2f14c931a624684e497bf041c86249cf97f6193439084ff17ee3df436282bd0e4a057c6248203048e32aa4cec66314bd1f6634e81848e4706fc199469d8d6a08ba12bc6631c55))) (q (q (ReplayFast.packedGroup 6 0xc8c0ba430589b205d2037c09b045e036419f822f01b2046c163818700260b5415d871f0c7601bc04085cb1419068611781848237036404d822f030e0c140d0833f023506865b7801314da0dc459b8385074e1d2c37181a101c90c1611780d9060a1b0404d82d5055201bc4ff4305813608bc06c8305067f0aa43604305813608bc0c2839f030e0d9406c801305aa0aec1a683d70a1e01bc31d85c31fe22ddc66c8305067e05d21ebc0130dea0aea182c39f05060c1219fcda518750c16213836c851f08e40538da88493091434b422f877a036616a80d904920cfc1a0822f01b2092419f8185030e026c16a86c10c0a4054190867f053602f45c683d716de0ebc3a586e303420372124c0d90136004c2ae8187030a0d941cf834d0b7218445368b3716de0e141b88fc10e8a1d1c3a587390e421b8c36086050c7e0c141b68227051e0924879463fa02a19c4826461181b215741a6809b030a0e7c0c3836500260b5436086051ad6143c83383d71686290c7f890650f522e1c5bb901302163364053801d091213942238d928b7315740c2818701361b0430290150ce216e459b8b6f1a2a1d143a587390dc6068482780dc8b7315740c2809b0d82181480a850f073e061c1b28d6b01b20b541eb8b43075e1d2c37185c31fe21ea4832869d186e2dfc3088cd90b72370c60a840108c630c2308c4771865170e1d7874b0dc6004c52f9023202515ae7d7856a8b7302f40d680dd020241822b5c39f0a1a05d406680cb19b2109c00e81011f0115761dd80d884ab140c0628260837304744ee419d8a56148c341415b8dde1c020a2c48501f70f646c940d981b2051416380fb04aa061207dc0fb01b2051404d8399058e051c009818502b61934287836d044e06e4418819d0f5106e60c286c1073215740a382c70a82181442090151d6242a40dc415b8aba0b1c2a08399028e0bec083810102b641ac28f907d1c7205bc6a6455d873206447d8816b062115060928f5a866f05cc21342ef85de2d620a2c14501b21b02104c54f0bc9051610480d901f6026c009814506ce0cdc5368b3716de0e140c28fc10e961b8c182846d8c0a0a72182c01314da026c05e8173084e0c1219bc14506ce082406c80fb01360b540c286050a1e01bc14e809b066e109e1648195086233643d481ac866f11dc66f42ef9e762d3a131c57f0d05051610480d901f6051c009826314da2cdc5b7838506e23f041b68747044e1c84392814484c7082406c80fb028e026c3028d6b06da08e40c2850f04c60bec083810102b635340d6801d1b86019414d42638136181480a850f028e0db411c8d6b05aa01bc009863f04c6147c28c87590d06041c0808faf035a05d2131c63f0a1e051c33384f90e3e1a746a6862d188215fc11141dd8792041c08081ad1f560a6c0ee801c841303646b0809a81b303ec0a3809b02ee0e4c06c82c704120db413181c78d4a071a131c147058e0db411c89e5066e2f1406882628413026c07d8393028e036416382091c560bec17c81070202063c1b68239118200740ec8f69066d082606c82c701360e4c07d81470412193406c82c701360e4c07d8177028e004c35c836d044e109c298851f1062236433382ef139d109e0a382c706da08e411383c9066e034414d81cf0e3e1504213879f037233645d7847b0b7e33ba213c97704c6295a1e4c19303220a620dcc14720da06e219bc1d91eb6017c14d40d981b203ec59b817713ca047464b8bc50e22098e0628c6281b303ec0bb80130d720cdc06c82630d4a1c2459a89e3178604740628c630e22325a131c33701360e4c07d81471ad6098c27c9013021638ac37287db1ee5098e07d809b072605dc1318367053a0a640308da11656325c08e89d684c703ec0bb809b07261ae419b80d9028e0f245e740d981360e4c0a38d6b02ee004c41880d9084e181c304826314bd109e41881471ad6297c8098e2b12ca3dca19bc09b072603ec0a386b91ad605dc009864d066e17b430386ab0c12109c2dc84f90cca197484a4427813609c4009882f105625dc5138a6b14ae0e346d9811d1f46031406c86ff0e061c040f48d290d9e1cec235846d0982109c34c869506a616ec184830d0ad63c043398760866f026c1c980fb0d7205dc19b855d06ce0a7414c80610b86386c80945c3802616e62a0882c8abb0cdc1bf864d01360e4c07d81470d7235ac347817704e2004c741836d044e08e43ec86110bca20b4809865d0126273c46988d713c623540a1855d03a60a6c05e8711166a0e3408e81631942327c37f85f90b72170c3628e5f0f21273e1bf85bf0ef6392c34b48958a161aba308c51f0c2120b68488bce8fb31e7c38f854119c616fc59a89e3142a2ebc08e807319b241fa3b7cce31956091c624471fa026042c3c5433781360e4c07d8177002625dc513811d071a0cdc15e8367053a0a6405e81bf02c63cf418443378026026c1c980fb02ee1dbc06c8831028e35ac1b68337047218465ef87590aae0404308801c866f03ec0098177144e036404d8393028e3a0c4bb88311ad6199c29a901303a6024c14d80bd112a295a06cc977144e047406c83368e1b0a7460582988c3b07c4617461183a2344c14d41b985ee1d640dc45af80ae386a1e4c5bf06fe0ad438f86fd1fc50cde6178869192d03fe0e9829a81f7061c07f82c70302) (ReplayFast.packedGroup 6 0x1eca46cc3a50309234e01f8266908305ac25c482f86ea1a6a416c7010e761efa415c22906ee1b1240cc4e90ea11f6e32a86968fb317647fd47bf857e402a3dac0f505bd1e4637f873505bd118600284608f1702ac0af42d79a521a5c125c7210d8a0b5c1254761a0323b1a3acc2bf070a38547da830a8d0b069c342472b835209ba392c2670b4e154c2f14723802e004406745f58bea161430a471f811a10ba389c35d057a1c8c13c4709802a003c06944cb84fa1cc439584cb0d891bd628d86688c87190c33446e59afe3b1a0eec38103b91aae30590148d3b00e40874685815e099a339c649091a0b4a330c2cf0669196e15181cf0ca70e646ba42d185a20db2328c015000e02d2322c373219118fe1bd8f768c6b316c763461f831e064410e44d987821362308c60f0d1912be37e84ae8b8716d432686a28b730e7487045178ca2195c28b427f8c9a09fa2b5c5f708d5159e00180d28abb0e6c6014551839e3b4c14d81c786ce071a26cc0551b123c02257c7451f81120e6e98d270e8e12fc30f444f82ca04647c58e390d4a33c2221c38d0e721bf41848163037e02f414b4427870a3f020e2c29303890f5e673829f19c50a1e14381fe867f06fc184429f8a9e0a7a19bc325052d0c1e1198d6904d200ec17dc54d03750bb61758ce085bb07c4670427f832e0b7213dc27f06b209ea175c5490b36149433442e588e642b216cc0fb09be37ea143c6fb0f7a3572105cc490f4a3222103cfb71ab504060808c8883ff13b476341fb8066043a0eec18d1ae23dda0b9c5190cd105be113826a820f010c76041019d5200cc007810e81370afc27680fd1e7d01be003800f00f1007e2768f3e802701bc04d855d0b72051c27f8185073e35ac1eb8013058e0d043298e3906da2f7c0b7811f0472082a009c3d70b72051c037809b0aba06141cf8d6b09fe170c0ee86a3003e004c0af9013020e04040b9820706ce0b2c172850f1a9a07ec352831d0bb6151c23d8d0503fb340c3428cfc83f7370c1cf82a1202a07fc0fe840103f5083e6268c3b01b631aa105cd4d0039081e04d806f0b72051c2ae8185073e35ac27f801302be040408381732026007c0ee86a30b860f5c1b682390a1e370c6a68faf0e823604103821503f5081e17c820b03f707ec20f8b8683f711f431a841c8027007c03785b909fe077435185c307ae051c04d855d030a0e7c6b5801302b2143c6a6820705960b240fd828d063a370c2ed85470aa211ec19f8de50266139469784ad09b107ee009809b00de16e40a384ff0aba06141eb81dd0b86007c0ac820706ce0b2416580930d460e7c6b5901503f602f4065833702e63964241847b0dca038410a86e30e960ebc5a1905516c107ee0fd82a103ee0bfa103c20705f9007e03785b909fe077435185b50aba170c1eb8147013606141cf8d6b003e057c8098107020205cc2878d4d041e41ac00e82e5051e4122107cdc320ce049c2f68b67075e1d2c3ce8613179d06ae624830718c5007e03785b909fe077435180130aba170c1eb8147013606141cf8d6b02b2143c6a6820f0596007c352831d0bb6151c23d8e0c803f07a47b9801f0356336401e847b19e6322c67582d90041083e0a384ff0a1e35340ac86a3073e35ac1b6842705fa0bec11c8cd90bb6113c22984490ad6083410784e5050e1824352831d1c3e40845c34287a02a419c322868320b600742448b8683bb170c1eb85b9028e01bc04d855d030a0e7c6b584ff0026196c330850f1a9a0774175815f05e60bb40838101040618b41438c5720d50bae0a3839f1ad6196c33084ff0a1e353418e866305d6110a18ec60706390bae17582e705920d9c0f4814704e20b542578337051205cc72c847b003e00f461d8cd319ee34040108567009607242a28712895f0e7c8409015028e143c6a68dc305421efc20081ff003a336401e847b09b1110e2878d4d073e0db43168239050a0a0c62090151b8619ec2be87b5095e110c22384d9882e2e1a257c33f17ce02da0eec5b9028e01bc27f855d030a143c6a6869f0cc2196c331809b073e35ac26c862d095e18240ee906089b319841738819209112be2dc814700de13fc2ae81850a1e35341eb809b073e18b430481d3095e0a6a213c14702b20db417e8239035602da1ebc5b9028e01bc04d855d030a0e7c6b584ff07ae0b1c2878d4d084e1a8c308815f020e04040b9906b024a370a213c14709fe143c6a6839f058e3a0c6b586611f4e333c304901487af157400985c3057616e40a3806f013606141cf8d6b09fe0f5c0af8107020205cc1a68dc31892318c6d2830687af13fc1eb86a3069a13621ebc2bb028e06141cf8d6b09fe1a7c1a6850f1a9a0f5c0af842705da29ac74190c287af051c27f850f1a9a0aec1cf8d6b07ae4304824461182b241ba2e1c6b100dd16e60c3855d8d6a01ba2a0c003022105ce0b98d4d035913660ac8c0105fd109e0af82030edd0f5e0ac878a867f003400180b6845f0f9c0868d92834313d422f84df094d046e01b845a81b314942cd406f8136004c06c811b058e0e640d08149045e0cfc0374311a02a0c8c6e1406f8136046c163839903420524117806f030e3a0c46f88db01b21504143836d06220cd411c811f21562142037c09b02360e6416380d9002606840a4822f00de0cfe1a082bb0a1e18141b690150506)) (q (ReplayFast.packedGroup 6 0x18763e1836c8a6314c430e8caa87930a741e481ac9d07003400180b49047208c0b34e6589de0f646c584df094136ce2f08ffa964b0e244118704960308ec6d9499f966a267c3598b38933f3994580837502f2267c1c48b249cf734946ef4e6582fa2cd2713c48d024212e270fc67b0cee14d21d4c37507512c967df8745216e2c9270bc4ff02123e6a6a3c0f51c4d073625181cd093d1d363a680e497e70dbc276863483971bcc69480bb1a8e1a62011c02303d6012c5f981ca9c23085c7514e05a0323e626fac0fd203205421fec06307f936de1ee80ad08b132562828c949a6316a4044842e8017002c6984c278016309a6b7c00b1add34060058d009b33002c8464ca9801632a26c6c00b208508460058210863b002c18e41ad801606b26bcc00b1f952e6e0058b9a8c5b002c3164d7180164212428c00b10a1333e0058cce9a9b002c6b84d0f80163d62678c00b1af1150e00585429983002c7d74c5580163eea46fc00b1f4d23360058d989183002c70b48b780163842453c00b1be914d60058534803b002c00e41f783ee3b0a44cc0e71cf522062a38880912315d41028cc0910318ac2f2485580f600cc0af482b90561d1a418c0371c0920067c38f2115990fa6242849e807b057c25084a3007a155422383e88fcf002c1358269010a36da25ec00b097a009a330c00b0cc20c723efc3731c291ea61c982a51ae91b5607a81548a630ef4296c3bb19c1149e6558ccd03da3382005c7e70015147e0618c548a030e247e044e786a23dda236c3751eed0f361b78e1487970e8423643c78bda11aa005c5010d62387c293851f1102237c28083cd07960f1c00587df0a5a139c27488a70bb22262296c65506ea1d4479f87bd06ae1d3a293c51f110220c446f8187030a0d947f888a709fa363228fc6b90a03147c4408cf10a01147e35a8e1f05aa1b543ef852d0a3e14c433488df0caa1ea42f1852708f6343a3d4c4310f52142c46645018daa1f7c1d286c11a9a140428788011fe622da36acd9b0d6a2242253c6d51f7d0f3607a88551c3e03d428f8531078e0f3416a88c109f2129c3348d4d0d6a409242ac7df118203f442a8891078e0f3433184f7094d35360a384ff1a99355e6ab81549cbf0dd470a4be58402079244cc0b108bd1f9e5f286bb0fce22625f2c14709e6399246ac2a51ad1231628284b4913f141425b48918016237a2a8c39d0aa1222e28584e48a4f14b4293851f0a62235445385bd11bd1be61638f528a270a9c6b4401989da3d0c412400b8df2144c005814f0032222c72f80b51122227c462809f08ea2f9473248c583ba2312448c8910df139f608784a49cef027c7894e718bee358a37cc4ed0d22147c29883c71c3e004c3a8866911821eec25286f91cdb03d405d4e5f88e213c472f4e1f8026215244cc5110a263532445c88b113122461e383cd09de387c73484a09117224444584f10a2a397a734c64d01ea123a448c3811cba1bec3de877f0c9a224470fc3c7079a387a732c5071a99397e1e583c71f5211642da86ad81260ab218cc0310d590c4e18c83129cb3169c2d5829c9caf146429185e69cab153c34f8e409c9700bc73b47778afa1dda721c04317de3b0a6aac3811aaa209271cc413010138ce01a8e92997f016c03c44d9807e3b7a0c5c18b09b117ee2fd8cbe8adf15bc2bd821e9c570ba477f449987120dbc15f83a704e61d1219bc367066d03260648498984f0e646134e29885211720d1c02f0345389e37980ba93ff27fc5784e1f89de127a70cc1991955384e26f84d5093d38362828f2a9bdb13d424f4541801e15026e6c4f302bd37262778d2e9b8f06948174bf19f722fc42f14dc186ea16fc7a38fc09b67173476c4d898bb6197c3514d8186de0eaa311c0610c45054e27581529a430dcc6904d7f84763fd26bcc4ff1f9135c61e48e889adf410c84682fc9ac30dcc6b042d182960b42088c015022134861be8d209ac3316c0ab4d239e523c0c1b38d228f4f0e243d3470581861c126adc00d000602ca1f9c3f3096908f611e85b29ab3137c26a84a29a730d8417c4d13831e344a69bc4ff0d4534861c08a3899ab122466a46018292180268ec37302ad344e0c982689a033e9c351445789fa115a653c18f194d33561648e549977122c33b84b8994f064410d4661873a19e43304c3d86e60dc41ba8906985b0e2484f4c2790a21aba0f8c2c71d1907be61e81ef03da07c461641ef984e07bc6534c3d997633540f58c3c99e70d9c17e4265999a09946174cf18dfa4372674c09f11ed336637e8df89953051c6b5900d06d932860e08cd2993f0dd47a54c87985e315e09e8c88989741641d74273871e050c1394c2b829230ac0ba401f8caa007a61cc4eb1d8d09ce37e8739008e058c13983088f6b19343da4c379ee20db20dcc1b9166120b61c6882c98670dd46934be797a2195457247238e462f9c29a4c318aa606f2615cbdf06d930561b78d269817069c87c4c0986460d225efc32917bd081e1c2820687e3015c1f84567800a159a601c005000603425f4cd4d205213925f3cc090032033a5efc0ed17bb191c1694bb1833227ea221c11d0885056e09f815b02c52dde27c80ab1f892a1e0328da0944303f44a94a0d8a1a39824ffca15033229aa4e7c09320c51f6e2df87da84570dbc16f40978456025c12749658b7e) (ReplayFast.packedGroup 6 0x209c0e082b187661872156c01705ee009c0c9818f04cd006e00b82f7004e14a429081910326063c10e85990826006c13341c3856205fa00dc52105ee005c0c780270a5e064c0e1801b0bc609a200dc5210a6619a400b82f7004e0904004801b086202c473e833483870bdc0e18159104e3a240e0c4570f8a0f544418457110e1f1400b8193031e07040ee8d5104d221bc2da82ac87ab3b7c44343358a4214cc33480090036043c0c787d1118e32141ea8c9085ef0cd440682f7107e204a19acca705ef115c40b87e51dd220341c48375075a1d1437e901b101d0aae73d8dd2832b37e46928d14830713a41d440178306065435b82ab030e064c0c88183032a0e8400b80110c720a9c15482ab0012063c6548079069e07bc7a44195877a065422b86c0832b0ef40c184570a5e14a429083a1032a0a8c749859b104e1f1444382f717362ffc40d42f7877a115c7498827110e060c151880d0a2a14840c88533031e19a417b8655143506560c183a1077a115c29485210a6606540e081470c590cbe06285031859070641387c5103a220c7ee888683070cd40e0818310fa115c19783bd1066109c22b887d0306070419a832f077a14bc29485210a661c8c441852f0a52182c43985151c690cbe41f832f0fd2210c403886b01861fb668a811d1ccd1fa6413883f065e0e941ba83ad0e8a1d1c37e8d290fda12fc27487e90fe63f943fb8b2510711fce1ba88030fe630ca3f4c5330a4214bc29487230cd20d243f48c6d0d2e1fcc2da80b11e8d1fa63f48df910891fb61ba83ad0e8e34a441383a9193e16d43268f4702b202c442688571eee212219ac4271d0d07061de8335030e060c22b81c1076e0ae41a082b102fe0cd60a38d6a856320fc0bc8887108e0a1c3e241c188ae07040bd883f02f21f14443881b1dbd07060c88011003606541ce83348307109c43e82af05621ff440688330a5e14a429085330e461fb406188b3038221641ce8e930d6e060a459c1910c7631823fec45711661adc1ba84270ff922ce35b88da90fb0ef415b887d0a5e14a429085330d6e41ea43ec2b7084e115c35b88db10fa0dfc3fe483f82f2209a19ac335066619fc09747fd907e1ff4459850316493d4e32a8c9e9e97140c0628c329e930ef415d86b71025380e05e8c4a9aef0dd43d98e0306ae35da7a3c193031e09b279ec191031e2382796c1a905e90fce3c683f29e2b088c01a821c86570cac192836c9e270b347c045e78a56179a26cc55909b1133e2748425099d3c26003800302653c061bf90089b0b0e247e08d851b811d661b78758838f0e740e34eb789ea3ada6dbc4fd1b6d21960a48864866f0d8419b4efb80663692713c50d1c4d3a461d08e9087d313bc1f44899807222626c4c4fb1b11068e2a281a29ae31524720436386c635c2491c99f124534c62248d309def17448004ef5829242f2125c37704953bc627a8fc28e270d5c389453786d614da26ec36109b93bb60a38f848fb70ddc3ed420786de081a3dfc38d0f7d2c062858de91602387a3ecccb90bc202c47ef8eed1fa91dc618683531c291d3e11987d88e630e1c25f84c108d61cc43b883550e9d3ba63e18193032a3b8e1cb836c855b024c05882ad0f893b7e14388469db3140c4114ec38a5214842cd4eb1857e08aa22bc4270d66115c1cb8eb088af109c22b4ec1884e061275ac3d920413ac674981809c970bcc1a44e3d87320cf26a3d0192165329e0a48eb0906b030c61642f7904e211a0e1c195031e0bda000c1c103860002067c64d019d0bfe2768373075a0bfc64f47f3906a030c3f9485f8e8e0eba426c195031e0bf2413c3a5084e05fa17fc64d0e8e351c17f481b832a063c17cc2f91cd20bda3f5c4ed1c090c5e1ba83170d31129e1ba84a70ea119be33783aa884f0524725432f87120e143f540cf81ea3722013cca71d6a38f442680cf065e3b040bf810b104e3ad4760817f0216009c0c9881b070a109c3a286fd1bc20e843fb8ff91071206e3f583891f821d1437e885e892702740a844578d660612197c84d065e3b0c009432f909a004c4268195031e0bf4294852103220024008818f065e01ec10f86b70b310cbe4268663004e3ad429785290012005c1978ed909be124c40d80b3016e11c422b888120413b6642680271d6a002400b80fb016e206e8098e4b02fd0cbe27781910326004400d8195031e1414242832f1f59033e4268e3d019d0cbe40d8c95096e0cbc1b64ec38a4214cc0ca818f05fa1acc33340cf9d6a216400481930022006c00b8ec102fe04b43f6811d19520e8406788329d83009c725c193032a0e8c1b6484d9c7a329c75a83488fa31f444264df5813a37d271ec0271ad70e746b54ca7994e187c0c880090022063c03d8413081a336c66e8cab199a15142b680551c7a392a310c6212029147e27f815e819f033c28f4eb5876a3ad2422c65510891fa632a87e8909319544244eb788e6407275ac193032a009c1b648c7918e195442648e1995630bc0f58ccc804f00240088017028e02cc013461d8326065430e485790ae19544704eb1872a35aa3e8c0fd0fa1200e3f98f7710053ab62f18d129d5705840bf4ea981f605646fd44af895e406a42fd01b10bd18d61bc86349d27051c6b54d858e8a12fc6c24c2d985a0eba748c6050d5d3a3623d847d081e117a744c6bb0025))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2340479013069230ac1b69015096a3bcc24f8d0b17da100c67e473f8e7e0c5a1e0c0190f9e1f742858177112e051c27c848509ca203c6e183c107ee02341a4801d1f5a100c20385fc86b7006424280fb06b622d2257c389095d0d6e0a1873f06b511be6d7846e906714340e18174905308dc11a8f0c9043353c758481b814e02b400848178a92151c69b48139c2611623e9c4f9024e070c00e87d29023370c4078063011a06b406948098b7e3c02402c655062d1fee27c8d2e8ff33b6445a47f5838628323f8c4ff090a198c08584a28baf0e8c33f85d68f833a44360473f803213a4452466f8c9a32e21e2c6050cb50f0e42983c18032004a1adc3c507820f0c3e080c50a060d6c39f40198d7619bc00c886c8f930efc1e283c309d21f223e5c429002d1f262de8ee08cdf00641d787470f961f243f88893003219bc067cd290de602ec067877e8f9700640bc87ca8fe3006444747e38a0a39823f0c14702fd1f2e3f8888d07121f0606288488ed319542748c9e8d5b193469b466f8d66226a2b4c1610ad110d63b487a080331ab421a84750cde006423888a9109a05e43f0466f8d6600643568149086a11d4238866f115a1f043e58fdd10421f1c42587e31ba61f7c3fd47e389da1d1c3798d2901761dfc45180f50c9a372440b47c79fd235723e0c1790d5919be00c86ad109a19bc3e346ad886a11d4238801910261fd440286b3101219be1ba84e90cdd10d640984350f821ab23e3c1790fc51f0621a88130f8e1f023e9c3e11f591f1e3598019086a213445687c711a223243e7c1290cfe28323e3c3a5077e23241ec8cf719d60d3410ac21504261082356c6ad0f831acc40446ad82f21acc3f1466f877e0f0c2de8f431eed10d6356866f086a05e43e98019086a05e42828375074a0efc1e083c309de121435b87e1075e1d143a3876d1a523ddc3e5881b07b23bac32687cf21c612fc2328cf70bda16e4725443580320dd440986b7100a0ebc3a38d291eee10d43fc466f8f8e1f0400c87c7066213b40a4884d050e1adc702884b0cde20841c283870ff721743a188368f8f006440987f9029213b41d282871c0a213c41487c70e8e1d2c3798d290e3602ec781877f104a03d4049864d0b6a1adc6e388c310221fbe7ea858900e61f5e0cb81f48f8f374c3ef883b0e86218a356c8130d5a1fea3e0c81306621fd435b88508d5b05e43eb8019117a0cc442688a286630f64198864d1f3e384c2da86ad1bf510d6242801906ea204c3e087f5107e03ea00cc4350d761fbc3e386b3111213b41c088770d6e221400c887110660f6437d83310f7a215e326869b0b6a3e7a3f7c8130d7605e43f7485180322012419c38109da3c0c0aa809301ea20ca00cc3bf0786006221ac47508e2204c359843508e2204c428817b0fe9214623a8813077e0f0c42884eb013e10dc3b387b902f6202440283811ead2146409817b02fa1f0221ac6b3077e0f0c4448871110a1fbc27485bd086a1dac37d818d02f21f1a409c6b3102521361df83c3216613ac73b484987820f0c2818db102d1211e2da8d36908b05840a7817e9027204c35d888907120ebc3a286fd203622ea421c10b1b9120fe1ec83e90c9a056434b85b51c9d20e61c48822906721dc7328870904f0dd47df466f870219bc1d58d550c9a1d1c2da86f31f3e02ec07a8dc9119e16f44514813904e12fc28188330d7605840bf83890d6e22bc45c88b11072204c64f483986ea0eb41d48c9f0e8e16f43268d29114637243a8810b109520ce35d8874904f1aec28383c10786209c41988751bde046408e885b10f6207443b4833818a21d2413c50706ea0e2461980c51046046408e88af1162218440ec67f1cc1206e3e589430fa5205e417889d0b7a230a39fcf070e7d00662de8018902719344ce480f8a1a3caa406c80d018e030c4e8480d953203144c4480782b2234c08a4593855e06a42c98224900715746e747fd84b2405a3fbc31d0a411fce0d681748fd305e400947e7863a0a6a3ddc233059a09a4289803b00210c8618f832104a110fe21f8e451ba9123e1b780fd18b60542198c4f5091e1dfc07a87bb066237ca3f2c3231ae21ad41a447d185463b4a3e2c79d0e361b8c2c480731f4a3ccc12381f485d30a8c17481068eef1ad40c3472380262b2a330c03f05f5187e11982a086c30d846b641838b7a060a30ecac701fa24d22a1c54f0b52005a004c009160114d60048e1e8a6700243f3452f80121982294c0090eed002e004800a8a4300246134457801235ba213c0091a01104e0048be887ab00246c642118012084218ec009063906b600481ac87670024428433580123bd217bc0091a1d0ac60048cf0855b00242a141c3801233020c8c00918a9063e00488de803b0024466401b8012229a00bc0090a69004600e80098012004400d81e900f2070c0c78191002e094c35b8ec28387070c0048011003607a400b80791e79064e75b84df01f5009e09c813d183d006e77480270036061a013c017031e064c17b802704ce344c00d8457066a18ac30f81c387763b0200dc457003507062828d9080371adc00b82f7004e06440c782ad066a006c10d81c10562070a0e0c191031e0bdc00b801b0436009c1568335104e070200dc01705ee009c1568335003507061a281c0866b005c297852101623ab200dc2f70036) (ReplayFast.packedGroup 6 0x243454285f115390376120817901ba13b41c38dd30752327c3a3874b0b6a1934379879d1a3a02ec04980f50b7617c45da8715179617dc6b18dc7141516ee120817901ba374c3a386f3017603d42768d1d01260e1c64f864d075216d4278851508ba35645c240dd870e10c41ba894b0faa256c06385f71ba61cc469687450e96327c2db85bb0e521b8c3ce827b04fa038c0708615045a01c42b180a30dae193c3614019826e1adc06e40018032000228bc0190a2d1b0e00c86c28d8f006436347ef92823fc448040dd80a204dc06e83550fde2a3c52685bf09063f7442689c289070dd40618482909b213c3f7c4e90b7a3fc41d4838714390d565d58ff114cd03761aa884d06ea0f043f7895b1756277c55284e901863d4c1d68aed0e8a1d2c5e590130dfa1b8c0498163027603723f7c3c106ea0eb43a287470dfa34a47bb8941151e270c0a380c3164a2e840b184bf023a327c7a98b170c9a2b4c0f882c70216404c12c82fc87830e241c3898486ab0f0427683a506aa07746e98761070e1d1c3a58ad3193e0ea4379871b0c9a16d46b080bb012603d46e387ef14052136426817912b521364268375075a1d1c6948f77109f05e44a0484d870e1e860bc890c87832eac1e08aa485d3031c2fb82e880a30d4402847819fc2297238ac4ed1d8e2b8a21dc5bd08751bde1c582bf1e4d0d5655281dd151d0d4635d813685d316f408b861306aa0d446994051826e1adc09b805112562da41748b4d16be2d042f8c4710661161e68d8f0285d313b40c6809f0b7a1bdc3b38f6116ad014609b817d00a10b0606180c51529037e78280de84f317640588f4c80a3014435b813680a304dc389805116d2051c13c83a10a2a0b042da85bf146608cc0588fdf1ff609b41b682e908b50b0609b8713135209e40288b5716d20e8428a8b410a0e03142818b5f07b20b0451986cb0bda37a42c285830c2e1e643d086fd0da2059409d80448b0b105c2be902085830f640a3823301623f941b68dfb1c9e384c2ef864284f304dc389805116d226a45a684e90b7a2d5c79d8a3304f23ddc3a883511576406c5af90130dfe024c8674279818a140c3d887b90dfa1db43ce8fa31e4a3ccc57e85ed0cb627e2028cb6914fe26a41c780c309e601445a68b571bbe140c86885f70e06024c367879d08d6184c5a084230b6a11c422e4051935229fc27485bd109a024c6e680f5003213a42de884d01260e3c061887916be404c55d837b0caa1d447f581171e7e1ec43dc85850b0e17c41ae82c1057e1bf439486e304f21e040b180e30e2a0142426c0c301c21b7436f86fd0eca3c5c382471382f204da0c9c5f7018e1b2a09bc1370e26064c5b38bd70d82004c575868314ca3fc45d483af0e921b345e4850f1d2219c43e486550d1a2e342c1847307b2105a172ce031b85064e5eb871316ce1b045518bbd06ea0e1c0098aeb074e1d1c5e4884f14ca3fc41148ba9109a16d45c681930f4a0b92427c375070e004c57583a717921d2c3718bf901262e347a984e917521764172484d9a521a3c41787ad098a092a3a7c2a70e9d1a0e11982a7073e05242878e910c0a42fc1b68d750c8e0c9c341484b870a29d2424cc2b20291b663af86d9014510de1e78436907f0e1c1148fd11f811e0e1d990148e5b0bdc17a471397ae04dc0bb895900260a1c575469992962efc7ee8a54826f04dc0c24697870a266a227c8570d3106e63a286fd20362f020b7c751122504de0c08bd7002627741cb8aeb026e1ae45ea83bd077605bc3d887b90dfa1b8c0dc8a1300e601145de41b98372140c5de41b99bf2113c598416f8caa0dec7bb87db0d2e2ea453285b50162235209bcbd700262bac1bd89dd02860e5c0c08aa301860e3c35c8bd5077a0eec32a8ce718c617ac3c184f9192e06e40b78705097e1d443d887b70f721ca439b86e30e260b7c07a81371f9905be32a837b0d1e1bfc3818d290e5a3ddc3ed86970e262ea453285b50d8a02c40b7444f839e154405e844e83e707cc13b8d62906f0bdc3dd482d8126147a411c82d1bf10be60d282c705f104ce076806502651ffe11987d9054636ca3fcc10301f51fd60b081808f9315f43e447f1885210ac3eec5350fe91f266c884010e7f018c6e143bf873a19e4357435b8916192a00cc019077e237435a8d9b06b50f0e33f8e9087830e1c32243bf80320efc32a83c2877f0d6c6ff801906b613b476383c286b7006445f80191196006428587dd028e13e424284e507821ffc1df867f04a222d408c850306b621fc1c4882306ea0dbc46e87f110a50d6e00c83c10ffe12141df867f116a140c28587dd028e13e427282510256050c35a835b0d72237400e88d70d1e10ac3e488a4877f00641e087ff0286225c28587dd028e13e424284e510ce0e3408e83bf0d6a0e5c46e868f06b603d40858853057e19541bd82df0e661ce40238d35044e19c41b68251096a0fdc6d0435b80321ad446e83c10ffe0d6c44b43bf8032219c1e088970fba13e443f83bf0ff63bac326873f11ba1fc400c87ff10fe219c08e838d10a60dbc3fc43bf80320f043ff887f10ce047444b850b0fba051c27c848509ca0efc0858853069220dc00e83f7096a20ee3388206906f142c006842d1b3e398464d83df0a690f0600c88970a161f740a384f9090a13941d181770f9e0f043e981210112)) (q (ReplayFast.packedGroup 6 0x1d2c38d879d000207cc17f819483e701cc2c481f318950bfe1d787470e6a1d14394801315d60c2c1c382ff177a0d740638f6c86170ebc3a2876d0e520c045d48bbd018e17dc212827b0bf611a20cacb6717aa0654598801305b22baa17fccb91fbe193407a822a85b30ebc3a5879d0e8a1ce41318d35023204ec17242638ce21a24803901483730c9c3238262833b14747234195870e212a09bc6f31a450376266835e812b3a3422e401997ba149429586aa8003000409b80dd00020d445b5801913c20e240dc83ae8033000409b8195012a0d445b5817912ba00641d787470e961d24379879d0d9a2f345c883d908e2067480a85ed0c1218542c19020833b0f6433885850b06185c34685b50c9a3bc200cc373003106560ca82d90002067216cc001026e03740008aa7026e02540ca8bc1018e17dc398838702f225741d78d61172214541b98747179a024c37986d505b10656000835116d505a61c4811d02c61c0437e873b0e8a1dc204ac00106a22dac04a89e1033a0e245d6864512ba05a453480a121a22f020b4c147071205a4599874315de06e46c0416982d206520cec9e1154e030c61681698a062f0207bc3890fd9037635b8bd8812b00041a88b6b175a1c4c6a3895c803305e44ae400181ba000400c8051026e05a41aa83af0e8a1d1c37e86f3012a3f844758389061502561d787450dfa1adc07b89df0712025207bc355075e1d1437e87471a521c841d080f7033a0bfc26e87db214e264226ec7db15b90bfe0a39013058e0db404982270ef506765da84dd018a275207bc355075e1d1c69485bf0f5a193441784bf0e961e743a286fd0d6e141c07b86130bda37a40ce903b0bca156417f901b136e156e2388f9e8ab32ca40ca89d489bb0dd42df882f097e349c4ea435586ea25d41c483ad0e8a1bf480d8a5482d304dc06e8001003205a402842c18c9a1eb20b4c5090d6e05a40bc83af0e8e1d2c379879d1fc2256c2df86170c26160c2f689511bd2145449b83d90b0905a652e81790dae240206ec00100a204dc35b80dd0d6e0d540bc87ef1fba07745264001826e014400c8001074a05a4160817e861723ac80d894a85830e842838233028e02c47ef836d01d20b040f882cf09ba0c7418544dd89e2177c1368557007e156408a9097093d0c2e77b8520858305bc2da80f706ea0eac3a5879d0e8a1bf435b82c10bda184c04a416f874208cc7fd82a302dd0bfe4e68195164105be7ef80b1028e05bc136851d207a00fc0dd42c181ee051c11983a106da3f7c2838de91dee40ec3238f71173605bc7f2857f0b6a0a841d480bd097e30cc4ea416f828e02c47ef836d1c5609b20b4c233029205e40b4838502de07c417f82a30fa20c2c276876105822b8a185c0bd126e312c238816b19310bfe119814903e21adc0bc83af0e8e1d2c3a486f30f3a1b3417f84ed0ec20c2a17fc95b05fe23cc2f684dd1e6505be48f8b290be22c2a0b4c17902921adc1198375075a1d143a587490eda1e74366816902de07c42db84c1097e13b44a589130f6613742f682ff08d602f43e844dd846605240f889130caa256c80a865b0ce2184417f416f846642fc1ba83ad0e961e740bc86b702de13b44ad895109ba17b430a8583126e11c475a44dd923e08cc85f81490742405477b8d750ce240ec0df8b9b0eb2244a0b7c375075a1d2c3ce87471a521bcc0bc86b709e208cc1d48c9f0b6a19346bf84dd0bda156c0b78ec905fd137611990bf02920e84283901520762e6c209816f01761c5407a8d5882d30dd41d687490d9a1d2c3ce817902921adc11982a302d207c42db84ed12b623cc17f89130b1217b432a84dc8b6f0dd41d687471a521bcc0b78635061505a61518375075a1d24366874b0f3a05e435b816909da256c47982ff0b123ccc2f6869309bb1c2c80a4169874a0a8c1a68375075a1d2c3ce87470de605e41d086b70a0e05a42f6828d02ea3c246d282ff017614541e0c13d18750bfe4ad8d6311e505a61d485b51afe0dd41d6874b0dc61d1c37987450e7205e40a483a109e208cc80a8671207605a431a830b173640f42e382ff0afe06bc19a430b8e2a0b062f88ac882d3247c479807310ca038c05e84dc8003014400081370d6e03761ba80dd0712277c0b489c281bb0dd41d687450e8e1bf469480951eee037207bc3890d2d03765cc901b138502565df901b13bd000609b86b7026e00640288179029208cc16084ed0ec200041c283af0e8e1bcc8598ad303e22c5a000c4ed0ec205040a4823304820dd434783ad0c8a0ea406e87450e8e22845d58ad30b6e1ce437981f110ca35e468e80bb0ab62c5c15e9015012a026407b82a3008e19c4501800106150b061ba894112b605a67f48f7681bb13b41ba83ad0c8a0ea43a38ad30b6a1bcc0d88eb91a39006609b86b701ba006402881370d320f042dd8aa5143a26142808dc10e8a12fc37e82c102d116ee1d282b701aa16ec238864f018e319234cc0dd026e1a645528a1d1fba1e8234cc0dd00a2006409b8dd30e8e1bcc0bc86990d8613b468f87810daf17c452046c39202064c4ad40dd826e1adc00c805106ea04dc06e86c3152a34f44c246c381ba374c3a38d2906ea16ec238864f0556031c4ef85f70e62113c4ea464f88e2374c3a38d2906ea27345928bb5097e113a2ddcb7d055626da06ec17901ba) (ReplayFast.packedGroup 6 0x1cd47b342498d1e1d143a380471a52092216bc37b0d1e0b5a355c38909da370221ec45b1bae0f943e5428b851610f2097c067025d0e9e4bb86ab1325009e0138c7b02763062121c485111505061c28371074e1d1c0a082428a4314841d986ac848703f415f82428d5706644b5465f80fe0efa261c42b0021092e32f86aa84871cd4379815502a20b6c16f84c3048e090c12546ad9d660c722f9c6ad05c10cf61b682910679176e2ed885a89931d142648cd8837b13fc7b281bc84ff1cd4362822704fd17be0cc89f289af22bc2d04427846609a46b483a10b8e06c46a686090c0e35e426b842684eb09d466645178be617bc28b435b8a6a0d6a2eecc410bba166a0e5c381039510b65fd8387057e20ac216495b87661aba4a8c51519f91a8e1a4822287930b441e445dd8bba152435145e784660e642f3494b8caa339a4a1c147105925060a3882d059a237a495c93f01fa2b4248fc3bd1b55244e11c8010921b0f540af48f38c9a21c2301c2a707360524119860291d7084436a427f84d209fc3514847870e360238ac8470c2506be0d28601046a0e74163814920e606c40d783b30422405438a8dc291bf1a4c0d6853091bb069422c46038c0637642ea82f7055a354a3ddc87b0229180e15382330736051c2898269014a0b3c1b68297019a1eea2d6c1db0f510cfe19f82a087870f0c36043e387c601dc2ca841c847716b411d842e81ff0aa430180fe847708ec14c48db8a6a3a4246bc84d0021234e2e0896291a3142c40e48cf804a12d2466c8cd085d225e2de85c112f5192e44b84b4831f063c32548cd8b620db2048c8c1012110ee274843a899f1a3c26744d58776135201ec4df007921c61bc887080a31a440284325864a2a1a3e8c4071c99015e02b8e9c8a6308cc3e844d5877a14c201ec4d500790f261cf83c891970e1c1c4898884eb09d436248c98ade182a463c2fd0b6a3f62461c0a117f110b61b88e08847b10b411e48bf8d1a087a0dec1bd007e00ec28f468d80621a3245ecc41116920de6908156859f08cc16745b98a1616e433f88368ce719cc44541379a5204da45dc573096922e644d889d00f104de79781368b972f742e548b5902e1662459c52b05a522c671f8fac915f22b42cd41ed98b2319c0f68c5c897b0e446ec42cf83b20b3c25e836c8d4308cc34282330b46074418e82d10d31173e35085cf1e1920de14a8338859f0b3c0ed8836915b0fd42b884ba91530d9c07988c090933a2c42448a3877a228a453c50b0b71229620f84190a96382a451c3bb19bd1e8609487a080f7121444e889b00f52286285889a913b00dc01984a090932124305489b80b20174795489783ce12da449c35502b2048e0918f12911f142c25b433b8446086c2a6833a90fb030c43e488d802a001c384883291130db43398bdd097107ae0108c3b03d6334a443c5d11a95221603080570445220e15282331e6a2352425c4bb09720fd4425487f8a323aba270c4e10ce521f60628a9a90f7052c6de4879818e272a43bc13d191521d6135855304cd21ce6ec85d08ce719cc1b6409180220d540484871857e03f416f486f82420b4a428c86f10a22692437c0c5018e25f2436c417006e107a435c4d31fcd219e09581230d31218e2be8571083d2166352885890c31994355485d890a12d40338e6090b713ec21348599dee14d242bc67f0671214e4ce8e6902890f0e28583c290a3030c53d47a18cfe1e82427c01b0d4521360a58c689097122c2e846998d3202a400843ed883e10642a583ec909308dc135482d84663a3a3ffc0b10bc2116a3fcc62920291fce336860a8fdf146428e851b05a638023f6c05f1b3d1f5606180c515251e8625d90151df2370a3c0c5cf0ef73b9c69b45ad8b5a1c7a3b8c12b024600423acc54f04d11c5e54d80c513151c566a186d68c37186c80a47139f5a38fc3fd470b86ce3f5a36bc2c70679164e2c980168ba3177c2e880168d331a64008445984660a8c13343eb88b20fac22e4697814a1a5a36ac39f0fe51b1e0838ecb093d1b0e7d98ef68d570f946f64699918236a234bc0ab03851a4e11982a31815008e2a280228d1b00cc28f464f822a0044052851e8c6b07cc69b45b78b6e30a408a4611802a123478645fb8156069c13745f18e9e1ffa1aac0a506a9179e166836c8bcb0fdc20c45cb91820db22e1c063002116ee6cb8eff1a6e14742f345b7801e000c08a4559888211ea26ec195099b1ad4000448983b638f210ac47107b21062103c207042910e61a78cde832b06541e7c6b3000104ce099829686bf1b1c38b419580021ac40ca4355815600421a8c5891e66170c3464207879e10e20cac19516ce004c5758a6506ee081c6fa8958840f06140008b67032a004c57583af0e961e7437187470e4229941bb8bd506a22ea41aa8bc91c2e0d7c6e1830b02322cc41038671202a17b430486070c26006c423435f817a033406580e1003a20b21aac19517aa29945b38aa3177a031c2fb883e86a30e8c28780a10b820bfc0708613044e02f42f68848862b12243fc430b9b860a3c10842ff8142170412742d98bee39220cac187030a00040a3819504660e7c1b687ff17aa11ec5e48b7705b20b340d68dc30fa20c546d285cb14250b665b3801315d62cc41c282d883e717742e78016832b06145b38bd51546004c57583871b02))) (q (q (ReplayFast.packedGroup 6 0x61c0098abd06ee090430682710452064c2fb80c7056e2dbc0de850f012a1b7436f86e70e521c8439a87a305b209ec17f86130c2a358c1ab838b037e2d3c2da858313f62bfc69b821f0c9a1a3486b82df01ea147c5b080a71036084479c40958482004c3068b5903262dbc0de84ff04e20adc06385f7157a230c070862f01c62d0c5a7809313f601b4123872905b209ec1c581bf15fe087c32f858f0b9a10a404a42478126147c07a83770e661e6430985b5048e17ca37cc3410df1231e5f8826c8753327c1d4864d118d240664e813b187523fe2ef83db1c9d23f629a8f1c91f70bf4163834c91ef0e744ad48299d2e019c7d0436b86d620a2471cb5111ee25145d78179138e1acc5d988e3104d23de3ca8bab175e2e940678747104e397c4e387cf1635238e3a286fd214e2e7241cc1af19e618022b4c485091a0452264c655052b0dd44138839052a1d1a24ccde71b720fec35080031065119651e8b830fb62b120bdc9030932238c0bd88f9120615a448288f7075e1d1c69486b3120e23fc23688fb09921d143b6849911c611c422784c1097e251c33890150bda240464a88fd07de11924a3c94712021a942b4890511ee0ebc3a38d2912061acc483846d11f623fc1ec849911c6142423884ef02921f3c12686771f5a19ec1f48429002e150c72589958a9238da4a3c569120a23dc1d787471a52240c359890711fe11b447d847107b2126447184ef12021f3c7d683e91c9634122b4c6b71205132648186bb0d6630f447b4499920615a435d88f686bb04741d784c909310cfe113835d067d24be6958824876303941d88150922f0a1c0098a7091d7308409e8c7c91a723ec2df8946912f225c4b885bf139122fe48288d31289217e1dd8c2e852b12fc79b41c588763c4431f40cb837a40542878149073a07140b580cb051a0a546ec836d06720c74475834f102e22fa2dbc39b0aba22342db472b857e03f416d468191da264c14389e48a672a046ef8b5889270e6434089de878b07a412082d503320d3c787436195e2072c3598af483972bc41b08995078a0d844ca8af1039605ec55f41cb95ce2bc428a885f15e213bc27686f31a52072c68e90b3104a137c0498de315ad0f160bc891686c30d8435d8af086fb0df42494361957e2bc43598af5104e1d1437e90a715c1076e1b08de8835324bc04f8b52834f40841fb84168077196c01d82a3078a1c9205ac2111abd02162ea872a807700ec1cc8233028e3764151865b0a620c744a08e1b03523cb42a38fc6807714c404282a30466069c0ed8269007602d20edc5d50f86076a0d3c2a30cb614c40e78233010a3a0c3288e2117d614cc0d383b90a8e087a392c2330e4a35a2542c7071f4529fe2e8816e85eb19fc17a4a758cf64362237c46f02c917961ec814501ce367c6fe85e494d30d8c14e4a678a8e0ee24b6c96d135d2996352823d0a6929764c7865513b51e263c4864d0d0e342c6844a55811202da177ca3505de2dba354c6a90cfe30da016c55f0059293651a8bb11579280e2858a0293db284432a89ec84cf23041aa8266948329c45488a7715562016274880490430dbc410496d9346269479d896c94672c647c18a26943b0dec59283ab152e42bc3a248d58b7e16f451645ef8bde289a3dac075043d176e065828e89f705143da899c884f3bec28f42cf816217c42f088d483b708cc1cc8dd9055a0a9c11983991bb2262c0ed82cf05ee09a219ac89b00390bd63b884b8851708cc1d08149207a0bd428785c709f617842ed8d7f1a96109c19a828b0da90bd60d28dbf03e60bd250dc1a51b7e174417a491995b242cc48c4a13885214d2125c50f02921214126824b085210ac29a83e7202a3a7c7098579003522be04980ad014e22bc070433d874219fc19e88a68b5b0e5c43986090b59274e2f68d6291d70b344754873846623543e188728e2f1c5c06380c313a50d860dc8360941733a451640df818a037c7d1487990f2260a265c0c718d5037606e84ca93170a9c6ba477b8b561dea4c4c989131611b44c04a038d4a12e23f8c6551aed0d6e28e835a831f14940c7410d8cca04322f3c14b0bcd192607886488d4302a43f8444b852a1a8221fc44b087d201e40381128e2713e438941b986ce06e2308c14b0c211e4615f87911f4518b6169862c8cd3153c33449f986ee06647b34821904238524f0ca2d0b7a28e24eac57d198916ce1b185b28797142c74886051ffa18f42c889d485530aa41e547c18a1e1f02312c6250541277e0ed86d693ab0e84352867713a9176e28c851b0bb506ce28584b9096a222c08c83ef084637ba086c10d036633ca4eec4d31e89046e02b811a93ab0d8c82849138cca0b9c31645a5922616922c7c58f0b2a005a0e9c1d30b1e088a099c367026521062868de70afa21021f3c485029213d4445842907cd274611c88329387051411789c2939b0ef413249c3820a00424d4c06712b9266e11c8da8845f121411749919996192a4c2c0631e5525d62c481f482e714940b946498c920b4a4b1c21d1e2a30c24aec7c91ce64052457c0bd10651f7621487dc87cf0f9c1f287dc90b7335408280ef0e7920ae5dc8dc114a5175e1d1855d114e175c33f81290dae0d046a147f1846a36a23e5c0f50126371a362c50d0292385c1268d890fe11ab607a8fde84930afc1bb87470492) (ReplayFast.packedGroup 6 0x30545404051953e2a5c4c385030d6a0b3c555805102ca2a8c08c881c80a3004c53887030dc6014431789ea80a3261c07680510cfe2a8a028ca9f00a2046455180bf8a163982028c98709922a041de8343219900ae555801314e219541bd8917121e051c41e8a77153e0e3408e84f900a21214272842300561d4425f816710462a5c07687030ce21b3c1e386ae8057047415f838d0f621edc37e87390e6e058c3df83091ece0b7c06080bf0cea072401580f906bd0b4612085bf07ad0b3e2858aa2854b0a941838ea30a8e0d42145c0c3219909fe32a89e484eb1974489427386ea0dfc51a4247969e0dbc56a42458bde2ac20f9c96b214e281a066cc6302d6325a04ac0cd0129077e047836c838b2d640638a80819b1ac40074095803e025400789e517ae004c59b834916de004c579836f029238545e88485038a04646e18a0d030e13e4445808d03be033400e871283bf370c1d1888d0397159c40841c596de1d1439c83851a6a19c43fc86211bd506ee13881df210d050632686e510e103c64c98177122903b606180c5152d02560b08185003f1ae4007c095166a03c44f1811d071a050c00781c5057e0e5c35a8bdb0d1e0dec00f804704e6089c55483bd0885007e0e28095166a003c35a8bdb06f6195400f895f057e0b5439987b105be1d4407681ba803f003c00f81c481e30714007817712be007e07e8095166a0afc35a801f17b5003e0e28b6d012a2cd41c28d810e8a1bf400780f113c5003e5b681c5012a2cd41c28d810e8a0dbc15f82d50292003c535814112be1b040de84ff0692143c5ea8bcf0d8a1214471847b09ca02846078c0d004231340238d31048a33fa007cbd50d82072c554850d14ea2db40e28095166a0e146c087470e6a0dbc15f82d503e60d244af82cf179e11ec00786351a0619dc3438d04801f303460784ff10ca0b5434f86591b2e3bcc13f819b02be003c1518e9d0bf907ce1c2864510e219bc47141cb96da07cc0e589e283e7071404a835d1669072e5b681cb17aa2f0c1d1814904e202540e282d5018e223442387450e52091c80a86c10cf619dc5ee81f3179e41cc27b884e848f09c404a8b35070a071416a85ed00fe09f4169908882672fec09941cb96da025459a81c514d609c416a82b706922fdc21641c580260d820ddc4e911c504ce5fb8274812b04cc5b686b5012904ce1d28185179e0e94092c7cf032903c61c4901b17850256009836107760b5404a80f1179d02565ed828712be195416a81250bd6126c24b817301ea0e945ed814702ee278c1de8095142a0144285867f114e222c42e8fb31b76154430540f1874a0d845ed828712be051c27c80f102be03b4028850b114e12147c94125877a339a076c6c109fa0e5c1d280f501d903c636083bb1b4503b60af8bdb06c203f44af8147179e13e407a80510e26142c2428fad0d5e35ec445409580e607a404a813f0232047402888d11669025600983610caa0dec37586ed0dfa1cd469482df03961d4415e84bf12861c14554400d96da025451a800d01da03c423d812510ca004c5ee8ef3069234143438d02824b2db404a8a3501da08cc1cf8601030e237c1a78b67025216e461a40f18a1e28d443287af051632e46bf82471de503b62878187073e2db404a8a35001a219407685c70bce08cc16880f101d200540a485f109fe147c23d85cf09ca3bb42178523202a1e041a48b431c6e17f420686a6801b2db404a8a3502922dbc1ab850f1b3624b44a18013157a003407480f11fbe057c2728b4f0126108c0e2400d96da025451a8d9b125a0f2428786d516da025451a8b6f1b3624b44a18013157a0f241ab837b0a1e0e7c0a4816b17be1abc30383e3001a049c0928059026619243f782a309ca3bb40dd8347041e10bc2208fd487c717b45b78b6d0d32045c5a743c996ee2d821bbc2a71b290d5e0c384f916c10d461ff87a885c3288c3ba8ad48397072c4ff82e085ff42e40ba42f7873e1a4c1e482f685b33fc450b83af0e961b8c2ff409f813e282c04e8926844b0fa40208dc883cf0884112828103cd093e5a381dd1249092e49a8b75171207745c5419b825221ba0c5cacb0caa2e4a070c0870021027e04f80a102f5029e1b98d571c11025607080bd012a025e2ae8194812b1834360801315fe0d2404b80950142066c5a74097830e1b8416c86cd0bda405433880a7012d02560ca8fa513f62d0c07080bd1b86143c04a8a81073e004c0a48a750242062c2f690150cee30ac200862d04720f8c419418b81c202f46e18121030e183427f809515020e7c0098abd06ee09040a4818b0c261e6c390824f044e2d841b684e10d8a16ec77984a28317038405e8dc30242004c0c38349012a2a041cf81490b6a170469b8b4f1de622bc1b68c49050a313a070c18b01c202845a7860d0d82066e0ca824b16c1062e0c380130c1a1b8436682ff0bda405433886c1014e06544538aff0692025a053c5b50c1e431c69b4097830e004c55e86df0e6a0afc37387a309fe183433886e10d9a0d4439086dd0e7202541bb80970c2e2d0c3458f67014e0b7c09c8195033611ec07c830f193a12cc0c58cfa85ff2d643658b6f05b31b9c3d186130b6a17045a780951502061c69b8013157a143c6bf8b43014e2bfc123cb611b1219643fb40a78dbe1cd41bb82bf16c213ec0ca409596b2)) (q (ReplayFast.packedGroup 6 0x6740b080c104820684348814b01ae3f8437886fd214e063a0a5c0c1033a12bc5bd819d071203040d0801b1f821d1c6948721095e1a4435b824107420dc45c08d850b7e119408e814b021906860ce80c100361acc2578b82833b030400d86b7033a26ec0b389bd0b7e3f7406b83af0e8e34a43ed87ad131a26d43268843136d067600d826901820dc404e83af0e8e1d2c17886f30dc63c6407241898292141c1268121024e08bc26141678d66006a060c0c10036062414e816712dd0626060801b0d6e1acc0ce80d712860af40d08189172a209c3a286fd214e2e020c4c01b0d66072c1d787450dfa06220e5c38906ea060c1d687450e8e1bf439a90a716e6250c0a3801b0742141c11983a51fbe02c40e5903d0e16174453a8194839703d415e81cb0caa2b120e5c22b158906864dd89bd06ea0ebc3a387351a5211b44d88fdf016203d44da90131ebd06760ce80c100361acc4de83a5075e1d1c3798d2901761dfc07a864d136a37240ca419d874a065400d87a70e8a1d1c0ce86fd019e429c114419d8e8a1bf48538b7a8313429c5c140c1803614240a482710312035c14886b70d660b3c060874303962b340ee83af15861d1c56386f31a523c0c05d88250efe024c07a85b50c9a06846bf83e50a41030606b82cf021a0e1432287df0e8e006c1cf86b30d6e14241d2819514ea03042e382d7035a20cc350819c85af035c06082d703390306379801b159a033c06042d784660b5a0cec10d070a035c00d8b79019e067216bc8650596221a167c3a5032a006c1cf86b30a1229d43e3876109d62e2c5bc84850f9e126425b84b5021a046441d429180360a4414ec6b3148d0a4600d86b7148a062406b81dd14760ebc51f84ed0d22006c1b983a50e8e1bcc694883702aa20943bf809301ea09d62da864d0a2a35646eb424986820be20fec2490e8d072e52283610e862a220c4c1790037062413a8723052204341c283a506de38543a28739171a2e1c28588d9039629d414e86710f82405474888b50c0e11f400d81fc853b2e342858a751a6a04646e18de7101d072e3918291021a0e140c4836f1c2a1d1439c8b8d11b20e8c5c384f9028e142c24284e5111a0a743388d350232072c6e1429d890a142c80a8a0d024e233a148cb87074a04940c24275874a061400983a506922e1c3e78b8c84d305e406b4249971e2e240678b94845b288457242298d662e0a0edcf4b150507264de8183136106765c48b8b03062dd20c7c9b317062e043558a3c81af035c49e86b31271035e49c80d70d76249206bc93701ae0e141c4810d0f42239a06bc18f01ae24220c7c939126e1a4469f86b71276060c1d689310e8e24d4694819d031e239a0cec3a5126e24e42828169090a13c435b893b07420524272842b07ce0fa46c9864d1b2e1eb42df8d3b11f105a63d0817e81af24dc49c83871ba61d1449a86fd01ae239c061816302321f8c338867f02d2043206bc937126a121449c84ef0a0a05242728423126601c435b893a80e3031c6e9874b0f3a1b8c3a2876d0e520e1c0c181930bee038c13e85f508d20bc4038822d0db2035a0c7c7450dfa1d1c06790a71265059e1c48375075a1d1437e90a71479052e0a382c7139e404a096cd290b7e20bc4da84c50e420dd41c382291ec60b5c0499013131904360868af70d762c32086cb0d025a2c440b3818f07060e2453989970d6e141c0a48b0f021a246c7ee87c7144a2ab411988650b8e40f450d89f1075e16243a3874b125e1e742da86151a962c242f681ad0296076a086cb0d031e0e24086418f825a2c440ce8997031e209a0cec12d16220dd41d58b090e8e2c2c0a5c12d16222c34067814a82cf04b45888b0502ce2c3c35b8b0c82cf2c340c181dd0712059a0c7c7450dfa406c5834167932e052e0bc891a825b1acc586410d82f2265a060c14f0c3a02ec566402581820c7c032850b021a29d45f28024821b142c03290e7132203bc09640258182059c2858d65063e019453a83a103ca37140fc814b029205ac0c78025083e108425986af0522181c134903d116e0f6c374801302f202e2012cd6501820c7c0b380650a1629d40a5818f024205ac6e282d50e461adc0128677033a08e4148836300220434124419d87421a9414e402585aa1c8c0bc850b14ea07940fc83a10d5e0a44303802504d212d424586e9116e02e443585551c49063e060814b02d6059c2858a751b8a35941d08e59031e153c712418f82920e842858a750a6a005c5cd861b06b619040c7819c8297059c18f80650182142c53a8dc5039235947298d9f025a03bc1d085c7029600540c2850b14ea0e8435b81e503f205fc6ed8dcd08ae32a427280b7052209d42238449084209266768b888393142c18f8397068a40e453a8eee82cf0eec18f834881831e4c6b280c1083e0f3c5c640f987423d72060c31f04021d5204dc0790102017420b405180562a040288987213a129c25f8a1c80a301440158a81190629dc143890f0caa0dec34882d51c2a0c5c5208747098a1cd41248eb10d5a287a028caa30f9e2a7a015c6b905aa014453b8397077a0e9432a8691013605dc4c38aa30a1600ac0f4834b01f1026e04d890e80a3030402840ed9e16338a028c98701da014207cc00f0d220b544f5858905da252a060c177122e243a028c987152e140c0098a7100a2) (ReplayFast.packedGroup 6 0x16d43e5427d93ae1acc4ed819713b20ebc3a38d290b7e1eb43a5879d04eb1a2c30b426983ea275c0cb89d9075e1d2c3ce81570162069428a84591306272c43c8e1d1a31093e26084bf0ad507d605e89d70d66276c283819713b20ebc3a5879d0dc61d143b68157139603541d080e300da006c23881f50d5e093c15189730b7e202430b84c1097e160c23383ef026d093e66f8c9906461c420fac0bd032e27641d7874b139603543ce83a50bda0a3414986130d9616d44b98ffb02fd055e0ab81978d6e275a0abc9d70d66275c283824f134e25a40ab807304d225cc4ec89db06ea0ebc3a3874b0e9234a438d86ef1eee27047ef80b101ea205408c8589003607d447f83cf032e21644258fd482af09a44b989d912d2093c4d389d711d20dcc03986b313b613b41d787470e961bcc694871b02ae209404985b51faa065c4ba4269849e269c4b489d9075e1f143a5424f93ae093c35f89da849f275c0be88e9050e3a244c7424b8e9a0eba0f1c2a303c508ee28582f484570e4c439422990820ff20ffc3790e5506e61b481b883fb18645334085855e02120fcc50b14e907de359801283e31ac42ee41e38742112a0edc08d0475072e119839306d9072646684e48383145409b41b394662cda0d0d041069106762c080690381010e0218bef1b4e100c72181f903ee337a0c9c0591bee3aec7ea418f915a3e7209cc8eb027204ec60d418b831604e409e8c22831731fc09d8c1c82cf108400d402b80562aaa093c013024e2bcc35a8d9a824f366c35c801315ca2bac009800f03ba2b54429801a8003183404a869100010436287801b08e6043422981271d2218ac2c24127821a174c2e4850d11b504360868127021a006c1fa83f70a1a11cc0a48e911ffa0f2c2558e9d0c72114421041278a1e1f24748410d82ce006c23981270c72043420f41278d6e059c093818b003611cc3068149012a004c348834b0f4a143c35c86051d2235fc0c3863d2076390427e8ce70b1a104c6ac8be683170a9c11990f482d30e7c38881e2824f059c0c5801b02d211cc09383dd0831049e00d858d073e063c38881270242070c0f285a5047218920c7c50d0daa123425b418b803605a4239813682d314341cf80311b4a015c0ba4167803611cc7fe414b8c56116a09bc41f003504b63be8b4e821b00c402b8d0c81af0524272808d02e903066f288a680e302342e1401b8036030459e80d7021a01c40b48b4081af030400d807101ae04dc5a2812d168e3f74515824f1676052c03880d70182006c0968b47070213b40aa80f5168613c45a08507167e1214250817f07ce0524350808d0499052e060801b168204b45a38b430a0e01c406b86f10df61bf43de8fa3134205246ae877f167e2acc326824d045e062442d8810826f006c06086b7168504b600d80c10d662d0a060c6bb018103de328869c818301c406b87230d6a0a1c5c94071818205f4060817700e226e4391801301ee003c096810d0d6a2e4c0c5837b16fe1e447d180f50dfe3f7c69487db148504b626e80c100e203dc35a8013026e062c5c983bd001e0b4452180b10b5a3f7c87688a7025a0f4c19d857b109104de1dd80c0825b19fc060812b097601a41dd885681ef1ae4060c01b167a2d0c03884fd028e141c73186b3168e03dc35786b7168a14540608a2b032629e45a08a75114e19dc0868b3f02f2121412689a1085223d429a80931f7210f2060c01b167a2d0c2838e6301ee1adc5a280710a2a1abc06084fd028e05e40588fdf07d610ac09685f714f220b432384dd14ea229c53f412d803631d4068805f167e26145a040f78182006c5a186b3168e141c59e807109fa051c2f686b70d4a2d1428a86cb145605e40588fdf13420fac26f81b309b9030600d8b3d168603140604071825a03dc00d80710d6e2d12096c17d01ef01c4007801b0d722d0a038c07100362d0c306847f114501c60be8070818305e44d040718036183459d86b3168e05e44d0814309d21a3c03884f3028e11e459e80c50a06109428380c101ee36ec2728481099e1c7438387b109ce406a07bc50700c6017c0008503028612ec25b867f0902043454284ce8183006c6398b3f0002029e2428bf080e31acc0be801b167616f45a3401b82ce006c0a5807101ae03045c185f7018e1cc4625813d014d006e0a580c1070e059c0388d3f075a1d2c3ce87471a52035c3b9877f0de63c0c04980bb01ea20942da801b01ee09d43268f21147e2dec6e38e7113f903de06083870296059c0388d3f075a1d1c06b860d00360e9412580cf032901c600d8179029e059c060838702960ebc3a38d2901ee07244da89bd025a3f944c68751098201c44d940f782ce03041d28195075e1d1c69487450e521bf40a38387003620d406184bf01ee058c08681190cfe229c3f185ed04fa089c0f8880121c62e2a096c14b137a04b44b740c18182006c0c7897f04d203040a5818f12fe059c54583af0e8e34a4379860d074a1dcc78180bb03fe1dfc4128a19012603d4537864d0b6a20e46e382b9069a04da0c7c01b0182063c3598a8a831f03040ed414b8182006c0ce801b0d6e063c00d81a102f2052a0c7c01b031e1acc5ca41a18036059c0d086b7172906860d0816701ae006c0c781fd1ba5068600d80c1033b1adc544418f8d6e006a0a5c9bb05562e02060c01b0d6e)))) (q (q (q (ReplayFast.packedGroup 6 0x9c66c385a9110109be7b084350c2d09ae2ce83fb026d08de282878d07e6227a11ac5bf0b7a2922116c8e3178e171452c41df83be1392113c8bf02f6170446941f392ae03f457441c581fa049a00fc1870033060400f814900320ef4009891503e6183435a89610caa089c119882d038a08b432185570eb108b61dd8d0308fa11ec4ce8958844f18340bd80dd87760b4200cc0190d6a258200cc90f0d72003c3fa88ed002624541bd868f072a07cc490838b057e1374446894d0bee031c06e8227003107ce0f98180841b0eec78741f392a61f3c4ac40ed8b7a03b467341d580261a020e2c777038a044e1dd8112838b2d845e8895316562b941c28bf2837714ac77f9072822717ac116811317ce323a00cc1491dc6006416941b593521cfc4ae41b388e20f6418a841702ce017403b881b002237ec046899a82df35fc058816f11fe0eca0d0c42911010576119903d143504ce11983990e861eea066c4f51025025e0168476810b0a9c66f402d8d7211d40168085019a025c31d81330c4e18c41d78d690e8a1d2c04986fd0dc60bc407280bd00e60bd40f9413388ea11cc0168085019a18ec009860d075e1d1c69486b104ba04cc5278a23103229b2099c2d90f2a2b5432a83c4812f11d40c2863b005a11d40098085019a04cc56f8a97140e211c039874b0dc6038c05e8097140e0d1c59181bb185e016c843413388e6021423a8013005a03340ae8a05152204cc03980c720b10576016847500260214066815d00e627bc4f583870d621da450b415d805a11d40d0815d185d06860168475010a03342058c4b02ba3374231862719c90576009834e819b27ec0098abd00e605740e28a8101c61b7437e87390a6626ac17c863b0ce21bdc57f86790cfa0d3c0668803188e30ba0aec0130c7606141a7839f13f601cc0a38c2f02ba180c1198d4906da0134668415d957a27ec51a81b51c3104ce56a8847152103fe5918b19200a289a016c63b0c62189c35c802d0b2e07a423a84730c1a03fc04a869104e60bbc009834919c2339467183af05da06143a3827103660e1c8738d2902660afc17040ff8d72189c4538194805b1ae423a801308ea183404282f301fe180c04a8691046600b404982f90552250c34180bd1ee21c4c20d40ff805a021405280ab05e611cc3e18597056a057428783a305f207540d08ed704222f7c61581c904b2302424380fe83430bcc17c802d010a029415787c30b2e370c069806100ea221410f82591c7606820eac02d010a02ac17982af0f86165c23a86b105f22f9c2f58ce706920c8c0ea8e3a810b11d40c3402d88ea061c016808505e60abc2cb86270c620bdc1358237046a083400e80750f06439c351420d855e17ec08a8e2d0e12370a016c597060a104431382af03d21834318826f041a32246708cdb005a339217bc39f1e3608cc15782f70a250c1617982af060a02f40d5862706220d22182c2f3055e0be401380cd8232302406642f98c4e405217ac39f06ed03fe15787ab01fe1cb2179c475030909764f48a17140a3cec50341d58736097412c82f303aa1ed2179ce23060a22a2028c05114e10bb62af85390bf21e3c2c542df81de37f216bc39904661152167c51502cd0aae27788b11b9108660ac8138840321940bf4071816205fa027c39f0a12317a026c031006a422a025c4ef090a3cac03884e4805700ac53840498036013c612813d027632046498cab009632bc0248cb70d121a1c73a8cb3196a1d8c6b283bb05e61c646528e4b069e0c040f48df08093012c0278c25195604f464080491966107434582008093013c6128cab0276324c09e8c81009232d417987e4809301240258caf009e309409d8c9319563594652856d0f2e1d7c6c18e81195a103c010404b809e309409d8c93027a32040738cab009632dc25983230e81012e3448cb308120082024c04f184a0124025804d192632946578cab1aca32cc3448401196d08066618cb4809f013c010405380ba3a72027ccab0a2a013c15581e904023294772801b081632bc02a841519661044656853b0ac2162c10c8786809f10c400d84151966102c6578561059e1d4c3ae804f0f2e014c02a8c93063e3292027c01b082a32cc2058caf0ac21e5c029804f19261c4462c42cf803610546598411195a14ec1e842c18a0a093215ac15901ed0aae0098d8f19550a760ac854085270c6c6f0429191b22ea43e78ba284fb293c1d78747074a09f44b8829114a2292c0ca8179019e05ea148c6b3149d09f61978a4884d3059c02081388137026c0b341f5824e03c20cbc9d702ae1aec4d34157832e27641d787471a52275c0ab89c108da1acc4ed4157832e27641d787471a521d143b6815713ae1acc4ed81f504d2263c13e87db0ea226644b98531139621e4127898284d3275c35989db03ea0a440cb89d9075e1d1c694872102ae09a41ce8341058e0a4c474829d12e61a8437c80b107aa145410781d500b20cca14ec3750b7e0b0415a4293832e27640ab8fdd049225ca148c3a50fc109f61c289db032e27641d787470e6a263c52e828712ca3ac447486ad12e509a613e8269133109f60fa89d70d66276c0cb89d9075e1d1c69483a50c9a1eb43bf85b50b7e23a44b98fdf02de1454725887918d509a61c289d70d66276c1d787470de6055c13e897304d223a46aa80bb1e06) (ReplayFast.packedGroup 6 0x295c1198eed0e19018601a8045023a01441de83bb02ee0954617891f00b2367c8168bb680570eec009802b0186247c3c28c62806b133435a83bb0026014445385ed006a00ac061806110ae06fc13d872f0da2038a030c38f0186046476d8162806b229c1dd8013077a05dc0a381c71dc612f418e8061065604ac19b8ed71b7621d466f83bd006a3b3402682d909fa0f6c4b1845e80c319fc00983bd1f1600d466f4045899a1ad41dd800f00260ef40bb8ab1166e19541688a27008a046403082331656142c0a38e610d521c4a030c28b14ed01160288b23018a140c0b287030dc60112028c4cd00a20184045817d002605dc60180d51106056476b80dc81171ad40be807300c2004c00d8051011601b40bb8c031bba03c412e84fd01d6045406e8ed702bd03ae24280ea81e3004c01a40eb87b23aa420c809780c636ea030c17d00260ef4028808b00da05dc1a18061012e32c410d8223007e3e2204bc343077a315a030c06d0116014400d817d077a004c03086b502ee00ec06a4061868605dc03080b101aa074c115406189fa05dc1a180970246057c40d80ad00c23e3444240978686025c01f853f1f1230c444282e0812f0d0c658821a80a3022c0be83bd0776014404b815902460374095881b0099037603683bb0271022e0be801300da05dc0a380dd18061c446ee80d507260eec28588890116034403184b70ad204e206ec3bb077a025c0ac8c56812f01b40d5405180da1ba40ac8876809b025c23d40358d6a05dc01a896b027601341de83bb08f602c42d6828b00a1013600786b5142e27bc32a83bd01ba27a201ac3bd03c21ad402683bb21f63aec01a8cd1197e369416b8c63199a0ce402882770d4a3392026c1e10d6a05dc0a783bb009a18dc17581e719ce09fc078404d8776051c26a852700b632fc12b8b77009a134c2688bc9039603aa0f3c2a50b42014420a80c311c2188c63141e183c204ec007858900e614b42d0841510bd078635a8177029e03c44f283a70caa08320e4c69303a200420e2cde9142612c20dbc5a105b235ca0ccca03114d064e22e89dd08b609442148529113d05a61c68ff682771adc0b086b9030904060098127050e040209ac81703cd01460288aaa810f021c3e784dc82270274120820a8203285c00f8073020230ba065ce9910a9021e09a8047010e2504086801302261b0409d86a5019615745e4413b914e1372043c0870bda064a043c13b021a003c09a811302d2021c0c9c8a7179105a638a87a30da60ebc5b04087821a021c09d8013026a1e043f9413b821a044c3604087821a044c3608013026a0e6c0a481990a3e05a41b68087027505a609a81990a3e044c0868013037a0adc02382cd032605a480a860b0cda15bc69b90d71036395a0ccc113026a043400981bd056e011c1cd8461027621ec08a868d02d2064c4649014832719fc5e4416989fe05247738d370b4e16a480a88a71eea04b209dc77b047d04d60c38113802605dc35a8112821b1ae40c286b9002604340c386b117ce2f241e1855d114e16dc05e85ed17a22d8454f8387107e327c52f84e91fbe0a42086c60d012a1a4400986b906922f9c2f58b87005a340a075c81f0c9502160ef81c8808f05e40098177008e05e409d813505761ac415980eb0036021408683c3008e04340568639061606d402b841e826b05dc042843881d7011c27e815f008e006c0b483d907ba38b408a813b010a13f40bb814701d63d3421c82b3073e21ec141817481d70f641ee811501d604d20b4c177008e05a4042845b069e403a0b4c1770276021415d8438827702140bc804702ee02c409d845b0ffe1764360413b808e021400d8fdf0162041c1ee83d91c5a3754075813b0e9e176413c870905fd04ee02380b109fa05dc0a38fd5026b1114096c50f09c9021600d8179005a011c0bb80850fb21b02042c17902ee00b4360802d02ee0aec0bc804709fa06dc0248a4d069e02146e18c97017a03fe09d8c4a810b05ac04281591bee321a042c4270355011e3f48177008e13742ae8129114e19fc1a78f54808f05dc0bc81930c1a025402389fb13de281440289f2808f05e40c98177008e0d1c0398097010a183404a8c3b203e3284028404782ee05e40238b4f068e064c03984dd010a2b541d787470e6a0afc12380ff149e06644fc82db0c9a03d43fd8ba281ff0e7c26e850d00e6064c0bb8347028e0a9c1198c2f02d201bc444404782f205dc1a3819300e61374042860d012a0e7c04b80730d1e337c6068c3b054e09cc0968135070a385462687450e96028439c86e31446038c15f80bd008e30d408c8629067d021604b860d012a2c6466f8c3b01fe0214153876b144e091439381e081ff2c8c53b8c47099502163068095010a03fa0c9c177068e05e40f88073032611ec66f8c3b038a1d54172419382f205dc1a381f100e6051c286847b19be30ec15d81c5057201bc625824b04660e7c05e809306da05d41698efb03261474295851f0bc507c6007817713f628144f983850306285c27f904905760ae41cf850f03e211ec6e88e2f0d4a1a7c71b412d946a293409641c5801a0ae200fc1c5003d081610b820505310bb62788cc882af21443ea815685c3386c6dd845e85b3165400d42b59f7e129c3a284bf1ffd0abe11a8b9f0b82296a138c16704e2116a154c8fb069d)) (q (ReplayFast.packedGroup 6 0x1c002801302f213cc0018dcd0f1632fc01a81d900ca0d1c011403580020d54449848d046d000e0008005006a000c03480650ad2227a01ac001006a14140038005028e0d5401d803d1a8a37a201ec007046600f40848806807708cc2bf832703c900d60748942800f000435b8006804739fc09c4007800200140e78179028e0e844168649064a001c6e68023037200d40208d9c806b00042838eec804700042838eed1bd1001e0008007028e20b41d085070d6600140e882a3039e08cc43d8f7106aa1c946f440078002051c4168507000a073c0f18fdf1ee237a2002c001004600140098349006a08cc0bc8045054e001c729803d190e00040bc80050262394c153874f006a1fb46cf8f1f0ad200ea003c1390032001c73f90b4808b0004011800500260d2401a823302f2051c1d08507105a011409c8019000e21ec7b88eff111237a42928e7f04da1fbc7058269008e09aa022c64902622f7c6028da0804700040028013069200d4119817909e6051c15180231fbe04e409883a10ce6076c14b4023803200040028013069200d401180450b2e0a8c16c869302f239fc6b480478002004c0bc84f3003e39fc0028233028e0e8441681bb10f6365c2f1811507b2204a022c00500260d2401a82a304660cec1d082988083000428284f3028e227c04b84e4807f268c2de89ac807700040bc84f3028e01ac14d81311bca14142724035802606540008005006a05e427981470a0a00ec0198569096e12e402e825705461a942728dbb053500ee0008005006a08cc6e6803b05463a7402e889f0742138201dc0011b9a05e42d7823307420a5a01ac00102f221a409882df1bfa0a8c28280e71bba3734776829a80470a8c111401f8d660002002c0010d6600041cc8013046613cc0028dcd1fbe1e2c052803b069e007c153829700ae02d410c401f800200147ef801300760d3c6e680a509e61e2c00f877110ad007e0008005028e05e400984f30f163f7c01d834f105a08cc1cc801f067204e466886a50541007e00082cd0a0e369409783291bd2145430488a5001e04da00cc5150001002e1678000800b051c11983991bb2001401d865b0b460c72002c001028e08cc1cc8dd90602004c0bc8241069e002c0028003021202ac01f80330082007c13680190bbe034429782a0803317ac1a7887f1d4207bc4f68cd7197a33e461f8d070ac6008a005c14702660004009834f0032051c3a780b1001600f4146804502f2040c02383391df604bc01a40478002051c11983991bb215dc2e8816f003501164338856807b08cc79a8d68801700041a7839904660a84668803d01ce38b40058efd08560b0201ec39906720ccc16681330056275401ac02d0b420704000402d842a0002015c0010a0a012a00cc00100260d3c0a38233073237640bc8e7f003e006419c86a50ca60a84668834f1b96240200fc98b055a175428940198036000471680e71df6004c0bc8e7f073208cc00f8efd00320a8200fc00109e6051c28285690d8e231a00cc00102f204bc28a88a4802705f4000400f8b420b642cc400d82ce3afc1294007820e19840b34001800e1ae40c28007001a021c000400d8026021c1a480070c1a0254348810d090a143400683a3030e13e40078dc3141a035c407871300c60072007c149090a143427c84e5074600b40b587d3011e337c61587f8801b0524003810d090a14340c384f909ca00340ac803c801b0e8c0a48007021a12142868013010e0d240c384f909ca003400781090032083c419842b009900660c3800f000e04340848103001a0e8c0a484850a1a004c043834909f213940238711045206b425d8bdd0cf619dc1b680850b62164c82e400f800e04348168186801b061c003810d09f2435c06540098606312a003c4dd0026002401580070d6a07540a3850b03ea065c27c8243077601441de89e50caa003c168897713ca003c617800d01da2712006cfdf08560cd2004c00702ee006409382d5003e0e54004888d077a021c87386b502ee00641dd8c890202043c0fd803f043500260038009009a228a004c007077a1ad404381770032049c16a801f02920eec0068009105a08cc0808c890d0a383a006c2d5022500265138a6d1b6a3d02003c00f0d82004c2858365030a061c1d18087008e0d240f480070d8a00d400681f90be20ebc0de874b0dc61e74457851f008a0024354836d202a365c2f687148013176c02383a305060a1461a8833202a00243468134808b147c21880131956337c21f8cdb1dba1d6c3648c110ede1a7c2ac82b0806b1b0400980870692011c1d1850b21ce00d40de82b7043a086c45e841519bd00d61d1888d010e439c362804700263f7c65c80b10bc21e0408a8dd50cda36b43468f970c16088480a86770b1d001e0c38185010e0e8c1b28013009a001c4468cdf056e00d402290d70b96193c4609015141a0db403f819a808b01143888900808b30d434b820e806b159c34680ab041d001e026804709fe021c1d1850b002607e466f82a3006a0014003868d008a04b404288b3085d011615181bd091613843168281102e088201ac3a30a1600d424684e1035a274201ac4ff074604b404285bb14aa147a015c1610302061426683bb076a0ef402886b502ee00d4022811d0056018404980df0a16003c0098adf178a19545db82d1090a) (ReplayFast.packedGroup 6 0x9426e806b077a013c0bf83f10062331c03c8da5113612ec44784df0066105c029845d0162010a029cbf50c661a9474282bb02de34e40014033809238e402980dc806300cc1ee803110da36dc3468fdf0342116a027c08100920ef4035804f19a205ac08d886d0c66151c013404f873e013c0ba8da507ba105c22d814b1c220cb40b740538c7201c415d402583d200dc1db80250087018415d402583d2012401b83b701020014153804300a20e7c02d805d02ea013c012805280bb0124040877900ae05ac43680cb09ad016e1cf8049054e0edc037808100b61de402b8efd051221b40658ea50299016e1cf8051054e0edc0408175009e1d5418f805381960c740b7404383d200dc1db8043010201240bf80031fbe02c477d80cb01de124c1a64043806e0edc0ca4037808600dc0f48081197e33441ed87e6808707a402484a9000a105c0248e390085012602280808087010c18e8049053622442ba839914d1012602b80dd09be10a400b8571000e1372021c54708b6015c74e805b053601642a380d702661372013cea50975005625d8194801b0a6c1cc829906ce08e46af8488800b006c01383db03d20014030800d002a011401a8043002e03bc214845d0b5607a402e84d5057601243e1805306261e32029c1e900ba041a021c01b004e07a402e800500c2003400a858103de040c0f4802700ba006c0028061001a00542c081ef0af2148c1ed803d0085009e0f4801b000a01840068015004e15e42be858100a6149c1de80230571014e0f4808709b610a428c83bb008723dc1a6402780360014043808b03d2018400680150ba2150c01380870856011401a81e92042069c73c852707760d341a785d7121a05fa013c08703d21e4c3c68321114e1a943c4400d8ae61014750808a800b07a4029801b008603cc013807d002a01140f4800d0566059c1ec83db088e114c09a84e30afa16041fc806303de199c1a6834f0732053400282a8801b010c013807d003601140f4816707b6114c31e82ad103e0032021c01b008a009c00a807d01e6026c0b38447063207a415d8049006a041c06f879300d2160440f8eef0086213436a8e1b051e05fa083c1e90576094a04dc1e9008a101c018809a81e707a402980f282070edc12940f3804e005426a4027803601144518026815b00d40564027803610142b9807d002a011401a81e9004e02b600b8d170b92166a013c4051d7a01140f485490a8e164406b886b01e60aec47080271f42356c0ac82a8804f01142a38591080a035c43580f31d7a07a415d88e10856009c11d834c804f07a401c80ad05762384013817f02520d32079c42b1d7a07a43c9878d047600e415d819c80fb005400d8045006a07a405780a900fa03cc2b985d110d6345c00b81030f2608ec3c64103808a21ac75e8103020e0eec1de88e0820f02a4057804503d208ec1a681ea8207152408180451d7a02c40f488291f42041c1dd8138820f06d40bf40f383d2014c03e801b008a059a03ec035003602bc054844709ba010e03583f711ad00560f4807d1d7e005412c801b035a010c08384d9008e3f7c0f48165069900560f4807d1d7e006c1ed804501de0fd41fc801481df00d400b85d11c5100560f4807d003606b402183dd00ba36440cf81e909b23afc7ef810705c60f740228035002a27746648011077603cc0bf816d02d63b3c374401583d23afc26c810707ba0f645fa844503ae096c0778015092204b601e812281df3f7c00880ef07220592077c035004e03bc096813080fb07a400d81ad008a01f41fc8ebb02cd01f600d81e9008a06b403e80170aa6022c0d381aa80fb00d403e41ad808a00d42b984050a9a005c03ec4291a2e300406e404383d238cc03e801b008a00d40f4816700860f6c1ee81071d7e2f84132825f17fa27746648f4d0d86005c1fc890d1b3206b410082b8835b011415380d3041d01f600d81e91c6601140b38043139900360f4800c80bb017403e41ab9d3a059a024c04905ba30ba0c0c419003504e614e81388187030c0c041a39886304c04e8226833b009c0128c868337006466f41938922048a033c067026d064629586f481b3147406c4189855e08b20c3c9570caa2442005c00f001504d60c88134830b151476281a2830326fc063898082fb00d422e41798cc603d404741778faa21e20b7c2bb0c3e0ae20b2c60102fd057e1ed808a829b0d3c36b834c81cf00d46c9889d01ce004209dc98912f901ee035806500f504d600b82ad0b6504ce3528250818703140618a8c824f3ecc11e4123806a05346b340a780d6029a007c06b001e06dc45d4115890a03aa089c06b1975029e03280a6821f1a1c63b410d807a1aba000c1930001040e2ad800082030bb400040f984e20002027c04f000103c6706800081db06cc00040eb9cd60002074c2c10001038e155800081c3062400040df833a000206ecd870001035e72d800081a3089400040cf90860002065c8ff000102d64a880008157033c0004097992a000204ac3e90001023e6e480008117393c00040879b160002035c50500010196277800080c71af400040618d6e0002028c509000101360bc800080971afc00040478d760002022c471000100f62888000807713cc000403589e20002011c0f90001001e4628000800b039c149803901c1000e00981950002))) (q (q (ReplayFast.packedGroup 6 0x1d9406b8423001a000c059810b1fca404c0318115012613a421b400d8066012c04d83751f7e1d1437e8195090a05840dd800d02d204640cc81b6800f051c0258013000e08cc059800312860e8481e85c7006a0e240c1819503f229fc031cb971626033c08e864d052900d60a38233000640f4025869102c200d45a4806311ba0a8c0d28ed1014a1c341aa81fd0392115410f4063809613a42de89f50b123cc43268b5500af033c0ca403581ba018a003c0130096058406a807d000e00d44288af9023a05a437f87030e0234a43ce873b0036015c0588fdf008a03d40ad819500da2d540d6820e80af2d242de8f7709d2185c34a8353092900d603e804b02c2209c0c181950e8a1bf401a80c302d22c4a01ac16101aa3f7c350803502ae006c242801d02360fdc447403586ea05a415a8b1f02162aba003c01300fa012c02b86fd0e8a209c009807d00ae1c0c37186ff1a52001c0b080d50096214406c80b10036032c01a84dc81b32d2431785bd09d218fc4fa8695156e069432683411ca101f61c4838f14f5015e003816101aa004c0258195114e17b40e9803500f6058c45381d30d22072c33f80130032035463c8c7300ae16f45cb407b90a2045c06140358cfe229c1ce80130162006407781ab0af204dc01a84bb10620362025c01f00962d741c483af0e8a1bf403d887d01fe058a03dc01f00962d7403e81d5129e0ebc3a5879d0e8a1ce41c4807b14b608cc059894307422c9c15e811d08860c3415186711412274c011407b803e012c0ea816116ba253c03e85010e8e1d2c3b2819517761f1450482410036075c09a801901be0f640a280ed1cfe01ea06fc24101be06745cf8cff0142081a0ebc019033606b406f819d19dd06b6242899d028a04b4084823b1c9501861ec899d028a018473f81ad0115012e0ea804b0026253a0eac0471089049e0988b53145a249c46a87cc82470674091806a815f28e409585c100d5004604b848500ca02bc1fb8017024e004208bc375022d060649585bd03e5059e639816b01fe328a033c3d9011501860a3803b0852053202cc04500b2059c09b83dd095a04b4008405980b2019a029c3f700b20602028c06100a501260308050807b00f4024403180c200c20d1c0610345049e01e8126814f0184053400f80c2003a09dc061027500fe030803e838b00f40e24085807a02120e9c0611d4d073e0308226839b00f41b541cb80c20ee20e3c03d1321001e030800683830184465407f80c201fa0dfc03d10b906f601e86108377018440641b980c23f520dbc061133d06d6030803d17e106ce030829e835b018410441ab807a31020d3c03d1f6506860308f0a833f0184305419d80c217a20c9c0611245062e0308b38831301845b1418580c229820bbc061165905d60308bd282e70184550416f80c225520b6c06113cd059603089ac82bb01841b0414d807a13920a5c061146d04fe030897882730184477413580c20ada098c06111c504ae0308b70824717044f040dd8162047a059c1470e86000a057c3f50035021e00c8cfe804b05140ac802480f7022c0d0808680170184242807b0015013e01e83e5090a093403d812308a210a409b901311fa217402740ad890a405442c80ad132902a605780a90022070c8504091862e35546b087470c9a16d404986f31cda371a01ac03d00c219fc0958035008a007c4538e9f02fe213406e817d01660244718412b8256428208dc045023504a6281846e823f2374001411b8bca04c2073c05901cd000601a8000822301142274107808a0cc2081c065039903ce1d0815c805f00bc0c240df80c2062206cc4170035035e0328242816701146db40ad80ca3ee2051c061141d026e0308bb88103018452c407d80c22f1a03cc06101b101c6032849e80df0184415406b80323142034cfe908d9018e00289f480bb05fc02d810b06920064480405b8032062a004c009027d015e08c8671017e0652029cbff04263a52028c91d165e2c540ee8b2c809f0f6400e8db902e61cf2024c065090a22e201cc34d18d500de1b3806500a2052424281df0385009605c8d5b00d600943d284850246270a018c373006100ce0308b5a804f1b6c051402580720444059400d9f7e0e24733400780fe00f41df400583d20014003804700c200dc022802d030204dc2a583dd114a166c1ff8025004e218c019834d00923afc027800d01aa05dc603404f869a01441cd814d0422047c094819280930d3401a865300920e6c30085370299012606a80710dd100de00c8007000a04dc0308ed4806707a41a782fb11c1009e0f48025069a0d3c40581e91a8100960038073008a30ea003c02703d200946238dc303d2012404080051b4a37dc1ee808b01ba137c01b8007082e15c40198ea0806f07a40248081004e00946d283dd1bee0374214808b000a1d5420b859f0a8e1e0a018c38116e1009e26e81e9009200140188e39010200cc013854702be21ac6fb888e804f009c7528df71d3e0372019c58d0b2202b2018c1e90102011c0f48049004a0014436803300620ae41598da50bb227744474031800a07a4024841707b621b46d284bb10b200140f4804910da32fc0128c47082e0f6475f8030806700140f48049082e0f64436802500ae39fc0bf8cbf1fbe3afc159803182ee07b2012c1e90092001401a80370102) (ReplayFast.packedGroup 6 0xa1c78180bb0d36438c1c28ad1012603d4011813d0d161f5c1d44013832a006c00a83af0e961b8c3a386f306e6003c42c80cb0126004c0a84025800e002c00a819700360ebc3a386f321661d2c3ce8d29001e40542f686130c2a16d42c185890d121a2c0ca877f1c4e00645d38a110152374467a8d1104260164000402381ea005400583af0e8e1bcc859800f029e06045d38a010df213b478181a50092024c1c283a8802b001c00d8015135e0524007800b029e065401184850f9e035c012808d004e02fc5018019005206a4008834901c63a6c62640298f9e05144ce8e4b0159009e0038025002a05ac4d74025800e053c00a89af0036065401187cf1b8600640908025028a2674070889903f6392c1074025800e00544d78195001e006c01187cf160612140a78b53002213ac56081410205008e5b280158036001c0078015001607745a589a3050e2ad400bc19500230e8c0a48065090a1f3c05381cd010a40f4164802107c20f7c00b8010804312140758d970129005e0a480d707c20f7c4088a65038500560ca80070016006c083819702920a1c55c804509da0e040078b550bae005400b80f314fa17dc0638d2d0b0e16d4049815f02fa0404045885904a20f740e1401793ee0d342c480b4802b001c0cb801513ee01e40024015874606ac0a4804501e60b6444688590152405403f80ee801f002c0a7800f002a005c0ee8127020e006a00bc015001e002c0a78a39002e006c02283d9004201b407c8d5b004a3e82010c00b001e28e400b8015003602746908195028a03d41d84017833a053c05c809d1fba02bc0934015801600540078fdd16c90056518800f875e1d1c3a586f30dc6003c04e837d002704f4072400f800e348400783af0e8e1bcc72e8a6312f609f400d819507b201143e78145133a28a47258203002a33dc0178020801f002c1d787470de6397469484ed1fba09f400781110035003e003800b075e1d1c3798e5d1fba09f469488250b6a3c0c04980bb032e003c00d804501160f7408081c30329003e6e180bd027a312a005c00b003e004c00781750fd60612009c00b0311003e00f800b001e05741438174801f001c00f80310016003c0cb817501460ebc3a386f31a52397478188250262024c2da800503720b2c79481af0699003e00f800b006205d4276824902ee0e140488e148017002c0a7812502fd002e005800f1a8e04c2007c00f1016053c0bf84dd090a03a4117812d10c21f72007c01b001605741438013008a0f640078015870a0f34247874701261cd447980cc8027002c0ae8287026242cc37987470fbe003e00f818a8017006c00581070065002e26e8007026205940a48065090a053400586fb0f7a007c09580a707461dd4143877f02960574326808f01a20414408803703863d44044826c8017063461c8153025605e40ae4007808e21140238eab09ba004c0a38007018a140c0a1800f002a035c00584230262005c0c9838d1bf2047438187010dfa1c1c6f786cf0e761d141f7846b012e15943388823061e0c340ae805506a60b1416181f70f2e38543af812b0462133a00bc007018a19fc45380bf012e17b408c83ef025100560078013000e140c00a8189002e20d40598172802b003c00980070a06064c6fc86fd0e8a005200bc007031212bc0c240158312397c01a400f801e006400d801f0096001c0098017002a2d945188f3b1695005601d80070026031412080230d4a009c28d81d3037a000c05982d50362008400a8c790d1200bc638854b18dd00560b08c031afa2f8c00a83f704cd008e0098161114e00a406a8ddd180635f4011804109560fb42d7811f07e100a600380c51c6a29f41d08d9d0071005e01d804b000e004c0a380170162032c42c8027112a008c0b88e3514f9009e00380c502c2009c06a807f18f2199c0874027828e35e400140178096001c06280170bda2d943658a30802f012c5b288a70096001c062850314622bec06485bf1bf2098447a8a7d0e0601b404981f900461e7407c86770c2e0f6c00b8583038a11346bf400f8016006c0a380d7000e004c062800f07c200640148027093a042c63b868718d631e433f8348805305846ee8dbb00be00aa013cc53027a305c635805118c9003e0058485028e035c009816100e2045473f810b0096001c00980c5003e00640d081910e3e10bc6228c7318de020c01484330a7a0f445a987570b7e009a005c14701ae004c0b0842b00160f644ce81451cfe0074085808b1caa06fa005c01f090a051c005800f009d012e1978006806b007c0ba4033803e04aa003c0471d56001c0258161006a020401985011fe21d1c098809b001b34a4006404f8032013a01aceab028e001c0258035046a01841c4818309061ecc5cc8b97151a2b3c06b83a12026033c33280631bca333c08640619d5600d4003804b0d2228bc5a4877501421e7c09187b10f720d640ac86fd0dc61d9c072843b00da131c86f805a806b3aac003804b0d22058401a84dd090a018400d403596aa3aac0a38007009605841c483751f7e1d1c694800d14a601bc0ca8d8512ca12fc41a8119023a2b6c5498b1f058e0cf2006c01b0d2201141ec800d1cfe042c06681b3011500361ec804501f61294435864d0b6a1eb2003c00702c21c3a003c013000e051c025803306ea3efc0ca809b0e8e)) (q (ReplayFast.packedGroup 5 0x41a483c1120232340b580f7041d000600f8007001200044728147000a000c00d804507b2137406b8485022a10ac084801d0476014c450805c8007006c003800500020024472896d134a001c4d789a309d200fc0b282e912fa000c1d085c72026024c1aa826f0b0616244b380750546074481f400182fe001400090130126042c1d7874b0dc6006c072806d00b6002c18a8145025e00b2005c0050002404c0058147032a030406b400b800a000480980930216002c00d801f028e0ebc3a586e300ca0394178806d027a017426e8e530236035c24280cf011202dc00682e700323232006c1471286021438b80c30706060a000c195000e002c002801b003e051c1d7874b0f3a019424280010cfe229c04b85ed0af2069c0cf80030c26185444b8583008a06b46e84001800a002c00d801f000200640038003069212140a380650336010c00681b5112e33fa006c11b133a03b46b880be80030d2400284850016006c00f83af0e8e34a40e38019001a046c07d899d022605643348000801b001c09d80d518d6334c38b827700f5002e00f8007001204e4002816d001604c40078fe50019003e003800b026205b40048139000a0574007800d875e00343a3400f81623f7c07a87f1003616d4033400b800e05b400481391fe213a409f800b02ba000c32a81c1193d002e0038009027205b427480050016064c18b864d00ad002e0038005001204e4809810b02da3fc409f84e9028e0b1c1d787471a52438c32682fd1e9e0e743fe4005800e065c0268005001205ec005800f075e1d1c3a58d290f3a004c2df82750f59004e004801f12ad003e0048928801700240b7400580360024026816f001e0114005801f001201340a483af0e8a1d1c3a5876d1a521e740ca89571292098c00280130bae00541a680f31215005668c80c7049e1a2c8714013830e17ac1a4867f1a2100160228d050cf619dc35285d1000a3bdc71b858f11e1003e00f8009009a002c4ab893f00d205ba005c009009a24a2004c01f0016053c007801506e60ebc3a386f30036004c00b8151012606542428009008a0f640a2899d025a05fc01487cf1406392c0b580e7041d00260038195002a0dcc00583af0e8e1bcc00b8155097e13040a880990176004c00d90b30e921bbc39a87450eda003c12089c911561f3c0088b9f163a2b64004882103fe195c03980db1c0e11ac3648516802f006c00980f5002e05140ca4017800e03f4009801b002a0ebc3a386f32166003c0a780231392005c48c4023802600541d7874701560652009c025002a0ebc3a386f321661d2c38d8d2906e6003c0a781950cfe004c5d3804909da) (ReplayFast.packedGroup 3 0x47000201340008005024a0004002801b000606541ec80450746052424280d7133a0514010812d0852392c003816b017e03c4089818f0a6a0fdc2a188610aae034c04587a51cde3c8a003c485025a370c07080e71132083a001c195003e001400d800107460524032848501ae029c00383490012073400c8003007a01dc00581fb0cd622340de8133040a0644717400b822a038c3e880968013007c00481cf010d001e0008149000a007c053801b001200440e78087000a006c000801f002202e400481cf02f60524053834d003201ac04f816719de036c10981a28007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29527 : (runProg 6 (evenMask 217) (s29527,get4 s29527 0) p29527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h40 h44 h60 h64 h72 h76 h80 h94 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u42 := (R u60 (R u44 (R u12 Z2258 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s29527 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4236 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5383 u42 42),Z1023,Z1023⟩,⟨(R Z1817 u103 103),(R (R Z6462 u24 24) u40 40),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u127 Z2818 127)⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4536 u48 48),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1175,(R Z5537 u48 48),Z1175,Z1175⟩,⟨Z2083,(R Z7203 u24 24),Z2083,Z2083⟩,Z3045⟩,⟨⟨Z491,(R Z5096 u43 43),Z491,Z491⟩,⟨Z1360,Z5659,Z1360,Z1360⟩,⟨Z2382,(R (R Z7708 u28 28) u40 40),Z2382,Z2382⟩,Z3463⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5226,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1510 29),(R (R Z5764 u36 36) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2617 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4335,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1039,Z5434,Z1039,Z1039⟩,⟨(R Z1870 u108 108),(R Z6768 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u128 Z2871 128)⟩,⟨⟨(R u8 Z263 8),(R Z4597 u43 43),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1200,(R Z5568 u42 42),Z1200,Z1200⟩,⟨(R Z2184 u108 108),(R Z7349 u28 28),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u128 Z3198 128)⟩,⟨⟨Z551,(R Z5133 u48 48),Z551,Z551⟩,⟨Z1395,(R (R Z5681 u43 43) u103 103),Z1395,Z1395⟩,(R u113 Z2510 113),Z3528⟩,⟨⟨Z907,(R Z5258 u36 36),Z907,Z907⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5796 u42 42) u43 43),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R Z2679 u124 124),Z3831⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4404 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,(R (R Z5467 u36 36) u43 43),Z1095,Z1095⟩,⟨Z1953,(R Z6837 u28 28),Z1953,Z1953⟩,(R u113 Z2927 113)⟩,⟨⟨(R u8 Z305 8),(R (R Z4656 u42 42) u48 48),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u29 Z1261 29),Z5606,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2299 45),(R Z7531 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5159 u43 43),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,(R (R Z5711 u36 36) u43 43),Z1441,Z1441⟩,(R u49 Z2530 49),Z3594⟩,⟨⟨Z941,(R Z5278 u42 42),Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5826 u43 43) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2750,Z4123⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4483 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,(R Z5490 u42 42),Z1134,Z1134⟩,⟨Z1976,(R Z7099 u40 40),Z1976,Z1976⟩,Z2990⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4714,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1333 u28 28),(R Z5628 u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2324 109),(R (R Z7637 u24 24) u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3394⟩,⟨⟨Z724,(R Z5185 u48 48),Z724,Z724⟩,⟨(R u93 Z1489 93),(R (R Z5733 u42 42) u48 48),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2578 49),Z3649⟩,⟨⟨Z984,(R Z5301 u43 43),Z984,Z984⟩,⟨Z1753,(R Z5986 u28 28),Z1753,Z1753⟩,Z2780,Z4175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4247,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,(R Z5395 u103 103),Z1027,Z1027⟩,⟨Z1850,(R Z6482 u24 24),Z1850,Z1850⟩,(R u127 Z2831 127)⟩,⟨⟨(R u65 Z227 65),Z4547,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1180,(R Z5547 u36 36),Z1180,Z1180⟩,⟨(R u109 Z2116 109),(R (R Z7227 u24 24) u28 28),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z503,(R Z5105 u36 36),Z503,Z503⟩,⟨(R Z1381 u28 28),(R (R Z5665 u36 36) u42 42),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2412 109),(R Z7721 u28 28),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5231,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5770 u36 36) u42 42),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u60 Z2646 60),Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4343 u42 42),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z5452,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),(R Z6798 u40 40),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u128 Z2875 128)⟩,⟨⟨Z283,Z4607,Z283,Z283⟩,⟨Z1234,(R Z5577 u48 48),Z1234,Z1234⟩,⟨(R Z2188 u108 108),(R Z7493 u40 40),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z557,(R Z5141 u42 42),Z557,Z557⟩,⟨Z1402,(R (R Z5687 u42 42) u43 43),Z1402,Z1402⟩,(R u113 Z2514 113),Z3536⟩,⟨⟨Z922,(R Z5262 u43 43),Z922,Z922⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z5802 u43 43) u48 48),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,(R u113 Z2713 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4434,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1116 u24 24),(R Z5473 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1960,(R (R Z6971 u24 24) u28 28),Z1960,Z1960⟩,(R u113 Z2939 113)⟩,⟨⟨Z320,(R Z4667 u42 42),Z320,Z320⟩,⟨(R u93 Z1286 93),(R (R Z5611 u36 36) u43 43),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2304 45),(R Z7543 u40 40),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3328⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5165 u42 42) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5717 u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u113 Z2550 113),Z3616⟩,⟨⟨Z959,Z5283,Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5838 u42 42) u43 43) u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2763,(R Z4151 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4496 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1143 u94 94),(R Z5497 u43 43),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2000 u40 40),(R Z7113 u24 24),(R Z2000 u40 40),(R Z2000 u40 40)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z440 65),(R Z5066 u42 42),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R Z5636 u42 42),Z1341,Z1341⟩,⟨(R u45 Z2337 45),(R (R Z7641 u24 24) u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3417⟩,⟨⟨(R Z748 u16 16),(R Z5201 u42 42),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5739 u43 43),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2589 49),Z3677⟩,⟨⟨Z989,(R Z5322 u48 48),Z989,Z989⟩,⟨Z1761,(R Z6185 u24 24),Z1761,Z1761⟩,Z2784,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4287 u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,(R Z5401 u42 42),Z1031,Z1031⟩,⟨Z1857,(R Z6510 u28 28),Z1857,Z1857⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z244,(R (R Z4564 u36 36) u42 42),Z244,Z244⟩,⟨Z1187,(R Z5554 u48 48),Z1187,Z1187⟩,⟨Z2133,Z7254,Z2133,Z2133⟩,Z3158⟩,⟨⟨(R Z507 u76 76),(R Z5120 u42 42),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1385 u28 28),(R Z5670 u36 36),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z7815 u40 40),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5241 u43 43),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5777 u36 36) u43 43),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2666,Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4352 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1065,(R Z5457 u42 42),Z1065,Z1065⟩,⟨Z1924,(R Z6820 u24 24),Z1924,Z1924⟩,(R u128 Z2880 128)⟩,⟨⟨Z293,(R (R Z4627 u43 43) u103 103),Z293,Z293⟩,⟨Z1242,(R Z5593 u48 48),Z1242,Z1242⟩,⟨Z2232,(R (R Z7504 u24 24) u40 40),Z2232,Z2232⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R Z561 u76 76),(R Z5148 u36 36),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1406,(R (R Z5693 u43 43) u48 48),Z1406,Z1406⟩,(R u113 Z2518 113),Z3543⟩,⟨⟨Z927,(R Z5268 u36 36),Z927,Z927⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5809 u48 48),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,(R u113 Z2726 113),Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4450 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1121 u24 24),Z5479,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1968,(R Z7011 u40 40),Z1968,Z1968⟩,(R u60 Z2950 60)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4687 u43 43),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),(R Z5618 u42 42),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2313 109),(R Z7572 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3337⟩,⟨⟨(R Z692 u16 16),(R (R Z5172 u42 42) u43 43),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1468 29),Z5721,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2554 113),Z3620⟩,⟨⟨Z968,(R Z5288 u103 103),Z968,Z968⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5845 u42 42) u48 48),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,Z2770,(R Z4162 u42 42)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4519,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1148,(R Z5516 u48 48),Z1148,Z1148⟩,⟨Z2067,(R Z7146 u40 40),Z2067,Z2067⟩,Z2999⟩,⟨⟨(R u65 Z452 65),(R Z5081 u42 42),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1348,(R Z5643 u48 48),Z1348,Z1348⟩,⟨(R u109 Z2357 109),(R (R Z7663 u24 24) u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3451⟩,⟨⟨(R u80 Z758 80),Z5213,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1502 29),Z5748,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2603 113),Z3688⟩,⟨⟨Z1005,(R Z5353 u36 36),Z1005,Z1005⟩,⟨(R Z1788 u36 36),(R Z6370 u40 40),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2791,(R Z4215 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4314,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1035,(R Z5421 u36 36),Z1035,Z1035⟩,⟨(R Z1866 u108 108),(R Z6752 u24 24),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2867⟩,⟨⟨(R u8 Z258 8),(R (R Z4572 u36 36) u48 48),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1196,(R Z5562 u103 103),Z1196,Z1196⟩,⟨Z2180,(R (R Z7335 u24 24) u40 40),Z2180,Z2180⟩,(R Z3181 u64 64)⟩,⟨⟨Z512,Z5125,Z512,Z512⟩,⟨Z1391,(R Z5675 u48 48),Z1391,Z1391⟩,(R u113 Z2506 113),Z3506⟩,⟨⟨Z894,(R Z5251 u42 42),Z894,Z894⟩,⟨(R u93 Z1590 93),(R (R Z5790 u43 43) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2675 u124 124),Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4394 u42 42),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z5462,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1947 u40 40),(R Z6827 u24 24),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u128 Z2884 128)⟩,⟨⟨(R Z297 u72 72),(R Z4635 u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1252 u72 72),(R Z5601 u42 42),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2238 u108 108),(R (R Z7514 u28 28) u40 40),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z5152 u36 36) u48 48),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1410,Z5703,Z1410,Z1410⟩,(R u49 Z2523 49),Z3572⟩,⟨⟨Z932,(R (R Z5272 u36 36) u48 48),Z932,Z932⟩,⟨(R u128 Z1650 128),(R (R Z5819 u42 42) u103 103),(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2743,Z3877⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4470,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,(R Z5484 u103 103),Z1127,Z1127⟩,⟨Z1972,(R Z7083 u24 24),Z1972,Z1972⟩,Z2978⟩,⟨⟨(R Z352 u103 103),(R Z4696 u48 48),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1327,Z5623,Z1327,Z1327⟩,⟨(R u109 Z2318 109),(R Z7609 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3373⟩,⟨⟨(R u80 Z708 80),(R (R Z5178 u43 43) u48 48),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1474 29),(R (R Z5727 u48 48) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2558 113),Z3639⟩,⟨⟨Z979,(R Z5294 u42 42),Z979,Z979⟩,⟨Z1749,(R Z5858 u43 43),Z1749,Z1749⟩,Z2776,(R Z4169 u48 48)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4529 u43 43),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1169 u24 24),(R Z5532 u36 36),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z7150 u40 40),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u127 Z3038 127)⟩,⟨⟨(R u12 Z462 12),(R Z5092 u36 36),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R Z1355 u94 94),(R Z5655 u103 103),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2362 109),(R Z7694 u28 28),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3456⟩,⟨⟨(R u80 Z807 80),Z5218,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1506 29),(R Z5759 u36 36),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2613 113),Z3741⟩,⟨⟨Z1017,(R Z5367 u43 43),Z1017,Z1017⟩,⟨Z1801,(R (R Z6450 u24 24) u28 28),Z1801,Z1801⟩,(R Z2809 u63 63),(R Z4227 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4238,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1024,(R Z5384 u43 43),Z1024,Z1024⟩,⟨Z1845,(R Z6470 u24 24),Z1845,Z1845⟩,Z2820⟩,⟨⟨Z194,Z4538,Z194,Z194⟩,⟨Z1177,(R (R Z5543 u36 36) u103 103),Z1177,Z1177⟩,⟨(R (R Z2107 u42 42) u43 43),(R Z7207 u40 40),(R (R Z2107 u42 42) u43 43),(R (R Z2107 u42 42) u43 43)⟩,(R Z3049 u124 124)⟩,⟨⟨Z492,(R Z5097 u48 48),Z492,Z492⟩,⟨Z1374,Z5661,Z1374,Z1374⟩,⟨(R u45 Z2397 45),(R (R Z7709 u28 28) u40 40),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3464⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z5228 u42 42),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1553,(R (R Z5766 u36 36) u103 103),Z1553,Z1553⟩,Z2628,Z3773⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4336,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1040,(R Z5438 u48 48),Z1040,Z1040⟩,⟨Z1871,(R Z6771 u40 40),Z1871,Z1871⟩,Z2872⟩,⟨⟨Z272,(R Z4599 u43 43),Z272,Z272⟩,⟨Z1228,(R (R Z5572 u43 43) u48 48),Z1228,Z1228⟩,⟨(R Z2185 u108 108),(R Z7372 u40 40),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨Z554,Z5134,Z554,Z554⟩,⟨Z1396,(R (R Z5682 u48 48) u103 103),Z1396,Z1396⟩,(R u113 Z2511 113),Z3531⟩,⟨⟨Z908,Z5259,Z908,Z908⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5797 u42 42) u48 48),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R Z2680 u124 124),Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4414,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,(R (R Z5468 u36 36) u48 48),Z1101,Z1101⟩,⟨Z1954,(R Z6858 u40 40),Z1954,Z1954⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z308 8),(R Z4659 u42 42),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u29 Z1266 29),(R Z5608 u36 36),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2300 45),(R Z7540 u40 40),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3318⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5160 u48 48),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1444,(R (R Z5712 u36 36) u48 48),Z1444,Z1444⟩,(R u49 Z2531 49),Z3613⟩,⟨⟨Z944,(R Z5279 u43 43),Z944,Z944⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5828 u48 48) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2752,Z4126⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4487 u42 42),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,(R Z5492 u42 42),Z1137,Z1137⟩,⟨Z1996,(R (R Z7107 u24 24) u28 28),Z1996,Z1996⟩,Z2991⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z5058,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1335,(R (R Z5632 u42 42) u43 43),Z1335,Z1335⟩,⟨(R u109 Z2326 109),(R (R Z7638 u24 24) u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3395⟩,⟨⟨(R Z745 u16 16),Z5188,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5734 u42 42),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2579 49),Z3651⟩,⟨⟨Z985,(R Z5303 u48 48),Z985,Z985⟩,⟨Z1754,(R Z6054 u24 24),Z1754,Z1754⟩,Z2781,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4254,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1028,(R (R Z5397 u42 42) u43 43),Z1028,Z1028⟩,⟨Z1851,(R Z6486 u24 24),Z1851,Z1851⟩,(R Z2836 u103 103)⟩,⟨⟨(R u65 Z232 65),(R Z4556 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,(R Z5549 u36 36),Z1181,Z1181⟩,⟨(R u109 Z2121 109),(R (R Z7230 u24 24) u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z504,(R Z5108 u42 42),Z504,Z504⟩,⟨(R Z1382 u28 28),(R (R Z5666 u36 36) u43 43),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7730 u28 28),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5233,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z5772 u36 36) u42 42),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2651 u36 36),Z3795⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4349 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1050 29),(R Z5454 u36 36),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1906 109),(R Z6806 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u128 Z2877 128)⟩,⟨⟨Z290,Z4613,Z290,Z290⟩,⟨Z1236,(R Z5579 u48 48),Z1236,Z1236⟩,⟨Z2229,(R (R Z7501 u24 24) u28 28),Z2229,Z2229⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨Z558,(R Z5142 u43 43),Z558,Z558⟩,⟨Z1403,(R (R Z5688 u42 42) u48 48),Z1403,Z1403⟩,(R u113 Z2515 113),Z3538⟩,⟨⟨Z923,(R Z5263 u48 48),Z923,Z923⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5803 u43 43),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u113 Z2714 113),Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4435,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1117 u24 24),(R Z5474 u42 42),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1961,(R (R Z6974 u24 24) u40 40),Z1961,Z1961⟩,(R Z2942 u125 125)⟩,⟨⟨Z340,(R (R Z4675 u43 43) u48 48),Z340,Z340⟩,⟨(R u93 Z1287 93),(R (R Z5612 u36 36) u48 48),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2305 45),(R Z7544 u40 40),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3331⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5166 u43 43) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5718 u42 42),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R u113 Z2551 113),Z3617⟩,⟨⟨Z960,(R (R Z5285 u42 42) u103 103),Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5839 u42 42) u43 43),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2764,Z4155⟩⟩,⟨⟨⟨Z139,Z4506,Z139,Z139⟩,⟨(R Z1145 u94 94),(R Z5499 u48 48),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z2001 u40 40),(R (R Z7120 u28 28) u40 40),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z441 65),(R Z5067 u43 43),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,(R (R Z5638 u43 43) u48 48),Z1342,Z1342⟩,⟨(R u45 Z2338 45),(R (R Z7644 u24 24) u40 40),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3432⟩,⟨⟨(R u80 Z755 80),(R Z5203 u48 48),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1496 93),(R Z5741 u43 43),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2590 49),Z3679⟩,⟨⟨Z992,(R Z5335 u48 48),Z992,Z992⟩,⟨Z1762,(R Z6186 u24 24),Z1762,Z1762⟩,Z2786,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4294 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R (R Z5403 u43 43) u48 48),Z1032,Z1032⟩,⟨Z1860,(R Z6723 u40 40),Z1860,Z1860⟩,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨Z247,(R (R Z4567 u36 36) u43 43),Z247,Z247⟩,⟨Z1190,(R (R Z5559 u42 42) u103 103),Z1190,Z1190⟩,⟨Z2170,(R Z7308 u24 24),Z2170,Z2170⟩,Z3175⟩,⟨⟨(R Z508 u76 76),(R Z5121 u43 43),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1388,(R Z5672 u103 103),Z1388,Z1388⟩,(R u128 (R u80 Z2477 80) 128),Z3498⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5242 u48 48),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z5781 u36 36) u48 48),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2667,Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4378,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),(R Z5458 u43 43),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R (R Z6821 u24 24) u40 40),Z1943,Z1943⟩,(R u128 Z2881 128)⟩,⟨⟨(R Z294 u72 72),(R (R Z4630 u48 48) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1248 u72 72),(R Z5598 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2235,(R Z7506 u24 24),Z2235,Z2235⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R Z562 u76 76),(R (R Z5149 u36 36) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1407,(R Z5696 u43 43),Z1407,Z1407⟩,(R u113 Z2519 113),Z3563⟩,⟨⟨Z929,(R (R Z5269 u36 36) u103 103),Z929,Z929⟩,⟨(R u80 Z1638 80),Z5812,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R Z2731 u125 125),Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4451 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1122,(R (R Z5481 u42 42) u103 103),Z1122,Z1122⟩,⟨Z1969,(R Z7045 u40 40),Z1969,Z1969⟩,(R u60 Z2957 60)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4693 u48 48),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1304,(R Z5619 u43 43),Z1304,Z1304⟩,⟨(R u109 Z2314 109),(R (R Z7580 u28 28) u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3339⟩,⟨⟨(R Z693 u16 16),(R (R Z5173 u42 42) u48 48),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1469 29),Z5723,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2555 113),Z3632⟩,⟨⟨Z969,(R Z5290 u103 103),Z969,Z969⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5848 u42 42),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,Z2772,(R Z4163 u42 42)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4522 u103 103),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1160,(R Z5522 u36 36),Z1160,Z1160⟩,⟨Z2068,(R Z7147 u40 40),Z2068,Z2068⟩,(R u60 Z3003 60)⟩,⟨⟨Z455,(R Z5082 u43 43),Z455,Z455⟩,⟨Z1349,(R Z5645 u48 48),Z1349,Z1349⟩,⟨(R u109 Z2359 109),(R (R Z7664 u24 24) u40 40),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3452⟩,⟨⟨(R u80 Z759 80),(R Z5215 u42 42),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1503 29),(R (R Z5753 u36 36) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2604 113),Z3699⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z5358 u48 48),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6402 u24 24),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,Z2793,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4316,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1036,(R Z5424 u42 42),Z1036,Z1036⟩,⟨Z1867,(R Z6753 u28 28),Z1867,Z1867⟩,(R u128 Z2868 128)⟩,⟨⟨(R u8 Z259 8),(R Z4583 u36 36),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1197,(R Z5564 u103 103),Z1197,Z1197⟩,⟨Z2181,(R Z7343 u28 28),Z2181,Z2181⟩,(R Z3182 u64 64)⟩,⟨⟨(R u12 Z515 12),(R Z5128 u36 36),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1392,Z5676,Z1392,Z1392⟩,(R u113 Z2507 113),Z3512⟩,⟨⟨Z900,(R Z5252 u43 43),Z900,Z900⟩,⟨(R u93 Z1591 93),(R (R Z5791 u48 48) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2676 u124 124),Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4395 u42 42),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R Z5464 u36 36),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1948 u40 40),(R (R Z6831 u28 28) u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u128 Z2886 128)⟩,⟨⟨(R Z299 u72 72),(R Z4643 u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1253 u72 72),(R Z5602 u43 43),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2239 u108 108),(R Z7516 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z5153 u36 36),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1411,(R Z5708 u36 36),Z1411,Z1411⟩,(R u49 Z2525 49),Z3575⟩,⟨⟨Z933,(R Z5273 u36 36),Z933,Z933⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5821 u42 42) u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,Z2745,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4471,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,(R Z5486 u103 103),Z1128,Z1128⟩,⟨Z1973,(R Z7087 u40 40),Z1973,Z1973⟩,Z2979⟩,⟨⟨(R u8 Z354 8),(R Z4702 u48 48),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1328 u28 28),(R (R Z5625 u42 42) u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2319 109),(R (R Z7633 u24 24) u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3375⟩,⟨⟨(R u80 Z710 80),(R Z5179 u43 43),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1476 29),(R Z5728 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,Z2574,Z3641⟩,⟨⟨Z980,(R Z5296 u42 42),Z980,Z980⟩,⟨Z1750,(R Z5864 u48 48),Z1750,Z1750⟩,Z2777,(R Z4170 u48 48)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4531 u43 43),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1171 u24 24),(R Z5534 u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7176 u24 24),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u127 Z3042 127)⟩,⟨⟨(R u12 Z470 12),Z5093,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R Z1356 u94 94),(R Z5656 u42 42),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2363 109),(R (R Z7697 u28 28) u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3458⟩,⟨⟨(R u80 Z813 80),Z5220,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z5761 u36 36) u42 42) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2614 113),Z3756⟩,⟨⟨Z1020,(R Z5368 u48 48),Z1020,Z1020⟩,⟨(R Z1812 u103 103),(R (R Z6451 u24 24) u28 28),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2813 u63 63),(R Z4231 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4239,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R Z5385 u48 48),Z1025,Z1025⟩,⟨Z1847,(R Z6474 u24 24),Z1847,Z1847⟩,(R u127 Z2822 127)⟩,⟨⟨(R u65 Z221 65),Z4539,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1178,(R (R Z5545 u36 36) u43 43),Z1178,Z1178⟩,⟨(R u109 Z2110 109),Z7212,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u60 Z3054 60)⟩,⟨⟨Z495,Z5098,Z495,Z495⟩,⟨Z1375,(R Z5663 u36 36),Z1375,Z1375⟩,⟨(R u109 Z2409 109),(R (R Z7710 u28 28) u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3465⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z5229 u43 43),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),(R (R (R Z5768 u36 36) u42 42) u43 43),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u60 Z2633 60),Z3774⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4338 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,(R Z5444 u36 36),Z1041,Z1041⟩,⟨(R u45 Z1873 45),(R Z6794 u24 24),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2873⟩,⟨⟨Z281,(R Z4603 u48 48),Z281,Z281⟩,⟨Z1229,(R Z5573 u43 43),Z1229,Z1229⟩,⟨(R Z2186 u108 108),(R Z7489 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z555,(R Z5138 u36 36),Z555,Z555⟩,⟨Z1400,(R Z5683 u103 103),Z1400,Z1400⟩,(R u113 Z2512 113),Z3533⟩,⟨⟨Z920,(R Z5260 u103 103),Z920,Z920⟩,⟨Z1606,(R Z5798 u42 42),Z1606,Z1606⟩,(R u49 Z2682 49),Z3854⟩⟩,⟨⟨⟨Z87,Z4422,Z87,Z87⟩,⟨Z1102,(R Z5469 u36 36),Z1102,Z1102⟩,⟨Z1956,(R Z6893 u40 40),Z1956,Z1956⟩,(R u113 Z2933 113)⟩,⟨⟨(R u8 Z309 8),(R Z4660 u42 42),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u29 Z1267 29),(R (R Z5609 u36 36) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2301 45),(R Z7541 u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3321⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5161,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1450,(R Z5713 u36 36),Z1450,Z1450⟩,(R u49 Z2532 49),Z3614⟩,⟨⟨Z953,(R Z5280 u48 48),Z953,Z953⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5830 u48 48) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2754,Z4146⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4494 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,(R (R Z5494 u43 43) u48 48),Z1140,Z1140⟩,⟨(R Z1998 u40 40),(R (R Z7110 u24 24) u40 40),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z2992⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z5062,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1336,(R (R Z5633 u42 42) u48 48),Z1336,Z1336⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7639 u24 24) u28 28),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3397⟩,⟨⟨(R Z746 u16 16),Z5194,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5736 u42 42),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2587 49),Z3672⟩,⟨⟨Z986,(R Z5305 u48 48),Z986,Z986⟩,⟨Z1755,(R Z6070 u40 40),Z1755,Z1755⟩,Z2782,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4270,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1029,(R (R Z5398 u42 42) u48 48),Z1029,Z1029⟩,⟨Z1854,(R (R Z6501 u28 28) u40 40),Z1854,Z1854⟩,Z2840⟩,⟨⟨(R u65 Z233 65),(R (R Z4559 u36 36) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1184,(R Z5551 u103 103),Z1184,Z1184⟩,⟨(R u109 Z2122 109),(R (R Z7240 u28 28) u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z505,(R Z5109 u43 43),Z505,Z505⟩,⟨(R Z1383 u28 28),(R (R Z5667 u36 36) u48 48),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2421 109),(R Z7805 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5237 u36 36),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),(R (R (R Z5774 u36 36) u43 43) u48 48),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2660,Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4350 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1056 29),Z5455,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1917 109),(R Z6807 u28 28),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2878⟩,⟨⟨Z291,Z4615,Z291,Z291⟩,⟨Z1238,(R Z5588 u36 36),Z1238,Z1238⟩,⟨Z2230,(R Z7502 u24 24),Z2230,Z2230⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R Z559 u76 76),(R Z5143 u48 48),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1404,(R Z5689 u42 42),Z1404,Z1404⟩,(R u113 Z2516 113),Z3540⟩,⟨⟨Z924,Z5264,Z924,Z924⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5805 u43 43),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2719 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4442 u42 42),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1118 u24 24),(R Z5475 u43 43),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1962,(R (R Z6984 u28 28) u40 40),Z1962,Z1962⟩,Z2946⟩,⟨⟨Z343,(R (R Z4676 u43 43) u48 48),Z343,Z343⟩,⟨(R u93 Z1292 93),(R Z5615 u36 36),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2310 45),(R (R Z7567 u24 24) u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3333⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5167 u48 48) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5719 u43 43),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,(R u113 Z2552 113),Z3618⟩,⟨⟨Z962,(R (R Z5286 u43 43) u103 103),Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5841 u42 42) u43 43),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2768,Z4156⟩⟩,⟨⟨⟨Z141,(R Z4515 u36 36),Z141,Z141⟩,⟨(R Z1146 u94 94),(R Z5501 u48 48),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2002 u40 40),(R Z7125 u28 28),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z446 65),(R Z5068 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R Z5639 u43 43),Z1343,Z1343⟩,⟨(R u45 Z2339 45),(R (R Z7661 u24 24) u40 40),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3433⟩,⟨⟨(R u80 Z756 80),Z5211,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R Z5743 u48 48),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,(R u49 Z2591 49),Z3680⟩,⟨⟨Z993,(R Z5345 u42 42),Z993,Z993⟩,⟨Z1763,(R Z6246 u24 24),Z1763,Z1763⟩,Z2787,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4296 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1033,(R Z5408 u48 48),Z1033,Z1033⟩,⟨Z1863,(R Z6736 u24 24),Z1863,Z1863⟩,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨(R u8 Z249 8),(R (R Z4569 u36 36) u48 48),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1193,(R (R Z5560 u43 43) u103 103),Z1193,Z1193⟩,⟨Z2171,(R Z7312 u40 40),Z2171,Z2171⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z509 u76 76),(R Z5122 u48 48),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1389,(R Z5673 u42 42),Z1389,Z1389⟩,(R u128 (R u80 Z2481 80) 128),Z3500⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5243,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5784 u36 36),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2670,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4386,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),(R Z5459 u48 48),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1945 u40 40),(R Z6823 u24 24),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2882⟩,⟨⟨(R Z295 u72 72),(R (R Z4631 u48 48) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1250 u72 72),Z5599,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2236 u108 108),(R Z7509 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R Z563 u76 76),(R (R Z5150 u36 36) u42 42),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1408,(R Z5698 u48 48),Z1408,Z1408⟩,(R u113 Z2521 113),Z3564⟩,⟨⟨Z930,(R (R Z5270 u36 36) u42 42),Z930,Z930⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R (R Z5817 u42 42) u43 43) u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,Z2734,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4452 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1124,(R (R Z5482 u43 43) u103 103),Z1124,Z1124⟩,⟨Z1970,(R Z7056 u24 24),Z1970,Z1970⟩,(R u60 Z2959 60)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4694 u48 48),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1307,(R Z5620 u48 48),Z1307,Z1307⟩,⟨(R u109 Z2315 109),(R Z7582 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3341⟩,⟨⟨(R Z694 u16 16),(R Z5174 u42 42),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5725 u42 42) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2556 113),Z3633⟩,⟨⟨Z970,(R (R Z5292 u42 42) u43 43),Z970,Z970⟩,⟨(R Z1735 u36 36),(R (R Z5853 u43 43) u48 48),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2773,(R Z4165 u43 43)⟩⟩,⟨⟨⟨Z177,(R Z4523 u103 103),Z177,Z177⟩,⟨Z1161,(R Z5526 u43 43),Z1161,Z1161⟩,⟨Z2073,(R Z7148 u40 40),Z2073,Z2073⟩,(R u60 Z3008 60)⟩,⟨⟨Z459,(R Z5083 u48 48),Z459,Z459⟩,⟨Z1353,Z5648,Z1353,Z1353⟩,⟨(R u109 Z2360 109),(R (R Z7665 u24 24) u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3454⟩,⟨⟨Z776,(R Z5216 u43 43),Z776,Z776⟩,⟨(R u29 Z1504 29),(R (R Z5754 u36 36) u42 42),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2605 113),Z3733⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z5365 u103 103),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1799,(R Z6406 u28 28),Z1799,Z1799⟩,Z2794,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4326,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1037,(R Z5425 u43 43),Z1037,Z1037⟩,⟨(R Z1868 u108 108),(R Z6756 u40 40),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2869⟩,⟨⟨(R u8 Z261 8),(R Z4595 u42 42),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1198,(R (R Z5566 u42 42) u43 43),Z1198,Z1198⟩,⟨Z2182,(R (R Z7345 u28 28) u40 40),Z2182,Z2182⟩,Z3183⟩,⟨⟨(R u12 Z518 12),(R Z5131 u42 42),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1393,Z5678,Z1393,Z1393⟩,(R u113 Z2508 113),Z3521⟩,⟨⟨Z905,(R Z5253 u48 48),Z905,Z905⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5792 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,Z2677,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4401 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),(R (R Z5465 u36 36) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1950 u40 40),(R Z6833 u28 28),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2889⟩,⟨⟨Z300,(R (R Z4651 u42 42) u43 43),Z300,Z300⟩,⟨Z1254,(R Z5603 u48 48),Z1254,Z1254⟩,⟨(R Z2240 u108 108),(R Z7519 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z5155 u36 36),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1412,(R (R Z5709 u36 36) u103 103),Z1412,Z1412⟩,(R u49 Z2528 49),Z3589⟩,⟨⟨Z934,(R Z5275 u36 36),Z934,Z934⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R (R Z5823 u43 43) u48 48) u103 103),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,Z2748,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4479,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1131,(R (R Z5488 u42 42) u43 43),Z1131,Z1131⟩,⟨Z1974,(R Z7095 u24 24),Z1974,Z1974⟩,Z2982⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z4703 u48 48),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R Z1329 u28 28),(R (R Z5626 u43 43) u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2321 109),(R (R Z7634 u24 24) u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3392⟩,⟨⟨(R u80 Z712 80),(R Z5181 u43 43),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1477 29),(R Z5730 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2575,Z3642⟩,⟨⟨Z981,(R (R Z5298 u43 43) u48 48),Z981,Z981⟩,⟨Z1751,(R Z5981 u24 24),Z1751,Z1751⟩,Z2778,(R Z4171 u48 48)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4534 u48 48),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1172 u24 24),(R Z5535 u42 42),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z7177 u28 28),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u127 Z3043 127)⟩,⟨⟨(R u12 Z471 12),(R Z5094 u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1358 u94 94),(R Z5657 u43 43),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2364 109),(R (R Z7706 u28 28) u40 40),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3460⟩,⟨⟨(R u80 Z819 80),Z5224,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1508 29),(R (R (R Z5762 u36 36) u43 43) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2615 113),Z3763⟩,⟨⟨Z1021,(R (R Z5375 u36 36) u42 42),Z1021,Z1021⟩,⟨(R Z1813 u103 103),(R Z6454 u24 24),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u127 Z2815 127),(R Z4234 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4246,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1026,(R (R Z5392 u48 48) u103 103),Z1026,Z1026⟩,⟨Z1848,(R Z6478 u24 24),Z1848,Z1848⟩,(R u127 Z2828 127)⟩,⟨⟨(R u65 Z226 65),Z4546,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1179,(R (R Z5546 u36 36) u48 48),Z1179,Z1179⟩,⟨(R u109 Z2115 109),(R Z7215 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z502,Z5100,Z502,Z502⟩,⟨Z1380,(R (R Z5664 u36 36) u103 103),Z1380,Z1380⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7720 u28 28),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3467⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z5230 u48 48),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),(R (R (R Z5769 u36 36) u42 42) u48 48),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u60 Z2639 60),Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4342 u42 42),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,(R Z5449 u48 48),Z1042,Z1042⟩,⟨(R u45 Z1885 45),(R Z6795 u28 28),(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u128 Z2874 128)⟩,⟨⟨Z282,(R Z4604 u48 48),Z282,Z282⟩,⟨Z1231,(R Z5575 u43 43),Z1231,Z1231⟩,⟨Z2187,(R Z7490 u28 28),Z2187,Z2187⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨Z556,Z5139,Z556,Z556⟩,⟨Z1401,(R Z5685 u103 103),Z1401,Z1401⟩,(R u113 Z2513 113),Z3534⟩,⟨⟨Z921,(R Z5261 u42 42),Z921,Z921⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5800 u42 42),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,(R u113 Z2708 113),Z3860⟩⟩,⟨⟨⟨Z88,Z4426,Z88,Z88⟩,⟨Z1114,(R Z5471 u36 36),Z1114,Z1114⟩,⟨Z1957,(R Z6951 u40 40),Z1957,Z1957⟩,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z310 8),(R Z4666 u42 42),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u93 Z1281 93),(R (R Z5610 u36 36) u42 42),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2303 45),(R Z7542 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3325⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5163,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1460 u76 76),(R Z5715 u36 36),(R Z1460 u76 76),(R Z1460 u76 76)⟩,(R u113 Z2549 113),Z3615⟩,⟨⟨Z954,Z5281,Z954,Z954⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5833 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2757,Z4147⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4495 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1142 u94 94),(R Z5495 u43 43),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1999 u40 40),(R Z7112 u24 24),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z5063 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1337,(R Z5634 u42 42),Z1337,Z1337⟩,⟨Z2329,(R (R Z7640 u24 24) u28 28),Z2329,Z2329⟩,Z3399⟩,⟨⟨(R Z747 u16 16),Z5197,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5738 u43 43) u48 48),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2588 49),Z3675⟩,⟨⟨Z988,Z5308,Z988,Z988⟩,⟨Z1756,(R Z6122 u24 24),Z1756,Z1756⟩,Z2783,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4282 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1030,(R Z5399 u42 42),Z1030,Z1030⟩,⟨Z1856,(R (R Z6503 u28 28) u40 40),Z1856,Z1856⟩,Z2841⟩,⟨⟨(R u65 Z239 65),(R (R Z4563 u36 36) u42 42),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1186,(R Z5553 u43 43),Z1186,Z1186⟩,⟨(R u109 Z2128 109),(R Z7245 u28 28),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z506 u76 76),(R Z5110 u48 48),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1384 u28 28),(R Z5668 u36 36),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7809 u40 40),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5240 u42 42),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5775 u36 36) u43 43),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2664,Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4351 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1057 29),(R Z5456 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1920 u103 103),(R (R Z6818 u24 24) u28 28),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2879⟩,⟨⟨Z292,(R (R Z4623 u42 42) u103 103),Z292,Z292⟩,⟨Z1240,(R Z5590 u103 103),Z1240,Z1240⟩,⟨Z2231,(R Z7503 u24 24),Z2231,Z2231⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R Z560 u76 76),Z5146,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1405,(R Z5691 u42 42),Z1405,Z1405⟩,(R u113 Z2517 113),Z3542⟩,⟨⟨Z926,Z5266,Z926,Z926⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5807 u48 48),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R u113 Z2720 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4443 u42 42),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1119 u24 24),(R Z5476 u48 48),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1966,(R Z6988 u28 28),Z1966,Z1966⟩,(R u60 Z2947 60)⟩,⟨⟨(R Z347 u72 72),(R Z4679 u43 43),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1293 93),(R Z5617 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2312 45),(R (R Z7570 u24 24) u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3335⟩,⟨⟨Z671,(R Z5170 u103 103),Z671,Z671⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5720 u48 48),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R u113 Z2553 113),Z3619⟩,⟨⟨Z967,(R (R Z5287 u48 48) u103 103),Z967,Z967⟩,⟨Z1712,(R (R Z5843 u42 42) u48 48),Z1712,Z1712⟩,Z2769,(R Z4159 u103 103)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4518,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R Z1147 u94 94),(R Z5511 u36 36),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2003,(R Z7129 u40 40),Z2003,Z2003⟩,(R Z2998 u124 124)⟩,⟨⟨(R u65 Z447 65),Z5069,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,(R Z5641 u43 43),Z1347,Z1347⟩,⟨(R u109 Z2356 109),(R (R Z7662 u24 24) u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3434⟩,⟨⟨(R u80 Z757 80),(R Z5212 u36 36),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1501 29),(R Z5745 u48 48),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2602 113),Z3684⟩,⟨⟨Z999,(R Z5347 u48 48),Z999,Z999⟩,⟨Z1765,(R Z6354 u24 24),Z1765,Z1765⟩,Z2790,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4306,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1034,(R Z5410 u48 48),Z1034,Z1034⟩,⟨(R Z1865 u108 108),(R Z6740 u40 40),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨(R u8 Z250 8),(R (R Z4571 u36 36) u48 48),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1195,(R (R Z5561 u48 48) u103 103),Z1195,Z1195⟩,⟨Z2172,(R (R Z7332 u24 24) u28 28),Z2172,Z2172⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z511 u76 76),Z5123,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1390,(R Z5674 u43 43),Z1390,Z1390⟩,(R u49 Z2505 49),Z3505⟩,⟨⟨Z883,(R Z5248 u36 36),Z883,Z883⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5789 u42 42) u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,Z2673,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4387,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z5460,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1946 u40 40),(R Z6825 u24 24),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u128 Z2883 128)⟩,⟨⟨(R Z296 u72 72),(R (R Z4632 u48 48) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1251 u72 72),(R Z5600 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2237 u108 108),(R Z7510 u24 24),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u12 Z567 12),(R (R Z5151 u36 36) u43 43),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1409,(R Z5700 u48 48),Z1409,Z1409⟩,Z2522,Z3566⟩,⟨⟨Z931,(R (R Z5271 u36 36) u43 43),Z931,Z931⟩,⟨(R u80 Z1649 80),(R (R (R Z5818 u42 42) u48 48) u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2736,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4454,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1125,(R (R Z5483 u48 48) u103 103),Z1125,Z1125⟩,⟨Z1971,(R Z7057 u28 28),Z1971,Z1971⟩,(R u60 Z2961 60)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4695 u48 48),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1316,Z5621,Z1316,Z1316⟩,⟨(R u109 Z2317 109),(R Z7585 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3372⟩,⟨⟨(R Z695 u16 16),(R Z5176 u42 42),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5726 u43 43) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2557 113),Z3635⟩,⟨⟨Z971,(R (R Z5293 u42 42) u48 48),Z971,Z971⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5855 u43 43) u48 48),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,Z2775,(R Z4167 u43 43)⟩⟩,⟨⟨⟨Z183,(R Z4527 u42 42),Z183,Z183⟩,⟨Z1167,(R Z5527 u48 48),Z1167,Z1167⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7149 u40 40),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u127 Z3037 127)⟩,⟨⟨(R u12 Z460 12),Z5091,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1354 u94 94),(R Z5653 u36 36),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2361 109),(R (R Z7689 u28 28) u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3455⟩,⟨⟨(R u80 Z806 80),(R Z5217 u48 48),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1505 29),(R (R Z5756 u36 36) u48 48),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2612 113),Z3738⟩,⟨⟨Z1016,(R Z5366 u42 42),Z1016,Z1016⟩,⟨Z1800,(R (R Z6449 u24 24) u28 28),Z1800,Z1800⟩,Z2797,(R Z4226 u42 42)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4334,Z35,Z35⟩,⟨Z1038,(R Z5426 u48 48),Z1038,Z1038⟩,⟨(R Z1869 u108 108),(R Z6767 u24 24),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2870⟩,⟨⟨(R u8 Z262 8),(R Z4596 u42 42),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1199,(R (R Z5567 u42 42) u48 48),Z1199,Z1199⟩,⟨(R Z2183 u108 108),(R Z7348 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u128 Z3195 128)⟩,⟨⟨Z550,(R Z5132 u43 43),Z550,Z550⟩,⟨Z1394,(R (R Z5680 u42 42) u103 103),Z1394,Z1394⟩,(R u113 Z2509 113),Z3527⟩,⟨⟨Z906,Z5254,Z906,Z906⟩,⟨(R u93 Z1593 93),(R Z5794 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2678 u124 124),Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4402 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1091,(R (R Z5466 u36 36) u42 42),Z1091,Z1091⟩,⟨Z1951,(R Z6836 u28 28),Z1951,Z1951⟩,(R u113 Z2921 113)⟩,⟨⟨(R u8 Z302 8),(R (R Z4655 u42 42) u48 48),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u29 Z1255 29),Z5604,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2297 45),(R Z7523 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u128 Z3306 128)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5158 u42 42),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1440,(R (R Z5710 u36 36) u42 42),Z1440,Z1440⟩,(R u49 Z2529 49),Z3591⟩,⟨⟨Z936,(R Z5277 u103 103),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5824 u43 43) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2749,Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4482 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1133,(R (R Z5489 u42 42) u48 48),Z1133,Z1133⟩,⟨Z1975,(R Z7096 u28 28),Z1975,Z1975⟩,Z2989⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4704 u48 48),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R Z1330 u28 28),(R (R Z5627 u48 48) u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2322 109),(R (R (R Z7635 u24 24) u28 28) u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3393⟩,⟨⟨(R Z722 u94 94),(R Z5183 u48 48),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1483 29),(R (R Z5732 u42 42) u43 43),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2576 49),Z3644⟩,⟨⟨Z983,(R Z5299 u43 43),Z983,Z983⟩,⟨Z1752,(R Z5982 u24 24),Z1752,Z1752⟩,Z2779,(R Z4172 u48 48)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z4535 u48 48),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1173 u24 24),(R Z5536 u43 43),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2082 u72 72),(R Z7180 u40 40),(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z484 u42 42),(R Z5095 u42 42),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1359 u94 94),(R Z5658 u48 48),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2365 109),(R (R Z7707 u28 28) u40 40),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3462⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z5225 u36 36),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1509 29),(R (R (R Z5763 u36 36) u48 48) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2616 113),Z3765⟩,⟨⟨Z1022,(R (R Z5377 u36 36) u48 48),Z1022,Z1022⟩,⟨(R Z1814 u103 103),(R Z6458 u24 24),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2817,(R Z4235 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29527 ok29527)
