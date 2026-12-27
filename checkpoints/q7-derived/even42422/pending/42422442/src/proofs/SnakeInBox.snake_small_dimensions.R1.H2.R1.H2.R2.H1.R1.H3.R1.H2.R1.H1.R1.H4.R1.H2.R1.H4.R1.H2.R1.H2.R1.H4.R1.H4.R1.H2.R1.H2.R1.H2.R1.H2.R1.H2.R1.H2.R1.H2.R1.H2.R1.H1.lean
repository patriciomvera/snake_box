import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s34770 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17181884606) (lf 129754721550444) (lf 57349)) (node (lf 156136825651212) (lf 1008913529518686238) (lf 156136825651212) (lf 156136825651212)) (node (lf 864792845495992488) (lf 8855220868584682405918) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 5973401673) (lf 8559919828922833928200) (lf 5973401673) (lf 5973401673))) (node (node (lf 7305658333200028598407) (lf 3490079) (lf 8707836094666878156880) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 1008913530995081268) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197744817) (lf 8264961094718503436332) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 90169349013516) (lf 1925351) (lf 1925351))) (node (node (lf 9961448974183116652550) (lf 3178833) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707655931444491223180) (lf 6346391609265000529936) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99135754527527676485877828) (lf 900819986133090358) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110232232) (lf 792723704303091732) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 47830433718291) (lf 864780748316999696) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388627) (lf 8264852997332330070040) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418129) (lf 1507451) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419314385) (lf 118760409858116) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1335435) (lf 3227907) (lf 972891880533196880) (lf 1335435)) (node (lf 352291) (lf 1080956280485314600) (lf 352291) (lf 352291)) (node (lf 1548467) (lf 8265006123018195828766) (lf 1548467) (lf 1548467)) (node (lf 123709622395033) (lf 129751499767816) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 110512261111941) (lf 3440941) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104984289445) (lf 105558217089088) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630403) (lf 6715425586424339398702) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 7969732107153134878732) (lf 7852564549) (lf 7852564549))) (node (node (lf 6420178585566483398790) (lf 3514795) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 7379472327789397770256) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455598217) (lf 8265105220901695832128) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016382146554406048989228) (lf 135249997512726) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118207768879251) (lf 1080971122617221136) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859493557) (lf 783709903146827800) (lf 134702859493557) (lf 134702859493557)) (node (lf 1080987069898621072) (lf 16509788278) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007157) (lf 127557845188696) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 1108004267937939544) (lf 9463472261)) (node (lf 99517145063557) (lf 1080958476085461027) (lf 99517145063557) (lf 99517145063557)) (node (lf 499757) (lf 8264925063722461151272) (lf 499757) (lf 499757)) (node (lf 6510321741) (lf 1071953477465128968) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476787339) (lf 3506487) (lf 11476787339) (lf 11476787339)) (node (lf 3020251147) (lf 963880277192015939) (lf 3020251147) (lf 3020251147)) (node (lf 12027664485213765386246) (lf 900815588086579246) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 82472901722126) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316510998665) (lf 3285391) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524526737) (lf 7896017190651223769104) (lf 97318524526737) (lf 97318524526737)) (node (lf 1925323) (lf 96766151057416) (lf 1925323) (lf 1925323)) (node (lf 16175194343) (lf 12349390886) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026205551489900678) (lf 963853888912908312) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437512784544503578646) (lf 7896071238244798824472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16443285653) (lf 118759605100632) (lf 16443285653) (lf 16443285653)) (node (lf 16577880279) (lf 792724804888477732) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1543626759) (lf 3277079) (lf 8707836088069808390212) (lf 1543626759)) (node (lf 88859811084653856798556166) (lf 963865983540813870) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575583) (lf 8265105207707556298792) (lf 12953575583) (lf 12953575583)) (node (lf 140752589619408) (lf 7969930263337716285448) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 95117487743115) (lf 3227973) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532865973856010252) (lf 1008923970718318659) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933703852103) (lf 8265006135112823734324) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 8707800029585975410702) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 132503030800529) (lf 8265042144118633463824) (lf 132503030800529) (lf 132503030800529)) (node (lf 16040730767) (lf 9530466318) (lf 16040730767) (lf 16040730767)) (node (lf 62129722695761) (lf 15973351534) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715094446217) (lf 878301993499017246) (lf 101715094446217) (lf 101715094446217)) (node (lf 7010591510958326464662) (lf 8855193846986918133790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 1098987168984891462) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007723) (lf 936845490657034278) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 548883) (lf 2105569) (lf 936856486444400708) (lf 548883)) (node (lf 1288081172555022350) (lf 774711505823563816) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 864792845361676440) (lf 7896017198347805163550) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510288921) (lf 1153002877594271752) (lf 6510288921) (lf 6510288921))) (node (node (lf 40134926016521) (lf 3227941) (lf 8707908156658962727000) (lf 40134926016521)) (node (lf 1333122667058069512) (lf 864791188510081078) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 141300197695665) (lf 7896071249239915102252) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925315) (lf 107761535320076) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387271) (lf 3424599) (lf 96216999387271) (lf 96216999387271)) (node (lf 1433647) (lf 711647911062257680) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 1008906378532192310) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 8707800032884510294036) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447000599) (lf 79169937760272) (lf 47832447000599) (lf 47832447000599)) (node (lf 29140480991253) (lf 8264898033328603856920) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192721) (lf 13288562758) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818464107210014896) (lf 17181474884) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 1062968271127281752) (lf 7158066364012550996100)) (node (lf 1400995) (lf 819749701120606252) (lf 1400995) (lf 1400995)) (node (lf 1564843) (lf 8265042151815214858270) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 8707601867903835865096) (lf 761931) (lf 761931))) (node (node (lf 110512261243017) (lf 3359023) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222793) (lf 963875879145463872) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953940561512800755778) (lf 8264952088618760306734) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443580645) (lf 936845488912203788) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898505) (lf 3342691) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403519221903) (lf 8855211853688846254096) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668971721) (lf 1008916274136842312) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175177957) (lf 1153040261929697302) (lf 16175177957) (lf 16175177957))) (node (node (lf 100615582834823) (lf 774708756306296856) (lf 100615582834823) (lf 100615582834823)) (node (lf 6936804533563976614036) (lf 6715425574329711493144) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761491) (lf 101166076878884) (lf 1761491) (lf 1761491)) (node (lf 2007283) (lf 129757942218856) (lf 2007283) (lf 2007283)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 140753461772398) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 810743601377476654) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685058221) (lf 8855247895680004816936) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 140749837500424) (lf 6510338079) (lf 6510338079))) (node (node (lf 1155085) (lf 3473723) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 1080973869248479299) (lf 15772000427) (lf 15772000427)) (node (lf 14430052551) (lf 1008901980485681198) (lf 14430052551) (lf 14430052551)) (node (lf 6912794663) (lf 12349194254) (lf 6912794663) (lf 6912794663))) (node (node (lf 792713258540826760) (lf 3195253) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132503030849705) (lf 7379517363785671557136) (lf 132503030849705) (lf 132503030849705)) (node (lf 59928820162573) (lf 1044920334828765192) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194287) (lf 127554489745446) (lf 16175194287) (lf 16175194287))) (node (node (lf 48929945346069) (lf 1080947480969371672) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957927) (lf 7896107267041817853976) (lf 101717107957927) (lf 101717107957927)) (node (lf 134154513055892) (lf 936856485035114564) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577650871) (lf 972874287541846052) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764917767) (lf 3424537) (lf 1153051260133146692) (lf 4764917767)) (node (lf 127005338443943) (lf 1008901980485607470) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564855) (lf 7084333445201925619756) (lf 1564855) (lf 1564855)) (node (lf 140752589619408) (lf 8707836055084459556872) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 774698310208405636) (lf 3162439) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 1080987063388209219) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964745) (lf 8855337974269622157364) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161865) (lf 1153003977911222292) (lf 7584161865) (lf 7584161865))) (node (node (lf 3556974613) (lf 684626312694005776) (lf 3556974613) (lf 3556974613)) (node (lf 8855234388183685070992) (lf 1080943082922934288) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16040648847) (lf 10403086356) (lf 16040648847) (lf 16040648847)) (node (lf 1657386792527921232) (lf 13154844740) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 828746454143238280) (lf 878307491057238046) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 7084324430306089467934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1044953871208480856) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443613373) (lf 936849888703545382) (lf 16443613373) (lf 16443613373))))) (node (node (node (node (lf 1204357) (lf 17248821441) (lf 140750643134532) (lf 1204357)) (node (lf 855771350710796430) (lf 864783498371137576) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1007677) (lf 7379517371482252951582) (lf 1007677) (lf 1007677)) (node (lf 14564384969) (lf 91268592222216) (lf 14564384969) (lf 14564384969))) (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 1153055659521900632) (lf 79791760605864921497911300)) (node (lf 101716705222823) (lf 1008906378532118582) (lf 101716705222823) (lf 101716705222823)) (node (lf 1153027620231151792) (lf 8265042159511796252716) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8929278100447367282850) (lf 127552744914956) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745239183) (lf 3359067) (lf 11745239183) (lf 11745239183)) (node (lf 61026049777679) (lf 6641584550441164013584) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013063) (lf 8855446061760190873654) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943787) (lf 11812388886) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650327047) (lf 963859940119330832) (lf 30238650327047) (lf 30238650327047)) (node (lf 11363716799950764785700) (lf 7084324427007554584600) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16174948553) (lf 15570526312) (lf 16174948553) (lf 16174948553)) (node (lf 9445818463007429755056) (lf 135253218738246) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 140753059053672) (lf 2483101701)) (node (lf 29140078338053) (lf 878307491996762156) (lf 29140078338053) (lf 29140078338053)) (node (lf 1400987) (lf 1080950779504328734) (lf 1400987) (lf 1400987)) (node (lf 680011) (lf 1153012773199069192) (lf 680011) (lf 680011))) (node (node (lf 7379454317793297612932) (lf 3375413) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6789194545579406164104) (lf 1008913531800387648) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11953940561512599404548) (lf 819750794793762862) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676933) (lf 140749300662284) (lf 15906676933) (lf 15906676933))) (node (node (lf 1225023080250851336) (lf 3342697) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 7010555477762724118670) (lf 7379481334988652527632) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262142083443769540) (lf 1008923970718318668) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080994218402152620) (lf 114360215797796) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118208171532435) (lf 864774695634100248) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 8264952076524132401176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 96768164323366) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 130857722298476) (lf 2007221) (lf 2007221)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 7969885260326791331908) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 864786796906020910) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 864783492532666408) (lf 4362592311) (lf 4362592311)) (node (lf 53332555800657) (lf 8560172030501967134728) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1140957189) (lf 3408193) (lf 1140957189) (lf 1140957189)) (node (lf 1417261) (lf 123151745384483) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 8855446057362144362542) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 127552879132686) (lf 15638257831) (lf 15638257831))) (node (node (lf 936845489248256136) (lf 3277175) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751766697) (lf 8855256889685120040976) (lf 106114751766697) (lf 106114751766697)) (node (lf 100344827885064449117683724) (lf 9396248588) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958119) (lf 17181229094) (lf 1958119) (lf 1958119))) (node (node (lf 1261056275853262868) (lf 774706001822973982) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015777091735) (lf 1008889885857775640) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 1098986069473263684) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986815065) (lf 140749837729828) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 11208302727) (lf 3440925) (lf 1153035867104346182) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 864790095440904244) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581121) (lf 7084360466799689891884) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 8781713103371979554824) (lf 843843) (lf 843843))) (node (node (lf 1171471) (lf 3293511) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 6641512492847125954576) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 8265105214304626065460) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 12349243412) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268876947) (lf 878288798419763216) (lf 10268876947) (lf 10268876947)) (node (lf 1466419) (lf 6346391613663047041048) (lf 1466419) (lf 1466419)) (node (lf 130855843971214) (lf 10403102742) (lf 130855843971214) (lf 130855843971214)) (node (lf 132507192074449) (lf 15570763880) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972878684850667656) (lf 86866519416862) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107974297) (lf 8264916051025648255006) (lf 101717107974297) (lf 101717107974297)) (node (lf 972895731106496662) (lf 1108004263844298840) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17181802684) (lf 8707800042780114944038) (lf 17181802684) (lf 17181802684))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1071965574777389126) (lf 1204359)) (node (lf 855771350710796430) (lf 92369916100648) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 417835) (lf 8855256897381701435422) (lf 417835) (lf 417835)) (node (lf 119311441666201) (lf 108860778528776) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 92918464454791) (lf 3326247) (lf 1153051262549065832) (lf 92918464454791)) (node (lf 128105521160359) (lf 900825483422752832) (lf 128105521160359) (lf 128105521160359)) (node (lf 581699) (lf 1080958476085723180) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 135249326424076) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911367) (lf 3408225) (lf 96217938911367) (lf 96217938911367)) (node (lf 11142328850567594852366) (lf 8264898028930557345808) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119310502125705) (lf 8855337980866691924032) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722662989) (lf 114359276273686) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 84023517438318590189256710) (lf 1008885487811190800) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 8855211858086892765208) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948497) (lf 15972917358) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 129756331606096) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 1098986073566904388) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 963864884029186092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575917) (lf 7084324435803647606824) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 936845488643768328) (lf 1728715) (lf 1728715))) (node (node (lf 1006739467) (lf 3359031) (lf 1006739467) (lf 1006739467)) (node (lf 8560118009301034123400) (lf 109956263641123) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1026930679425286276) (lf 864786791067549742) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 1153040261258608652) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697059469) (lf 3244397) (lf 114908697059469) (lf 114908697059469)) (node (lf 8781505959783715618958) (lf 8855220860888101011472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262142083443769480) (lf 10402988040) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1648379043718709350) (lf 130852890460196) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 6715326495144419672198) (lf 900803493190197272) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633258023) (lf 8264961083723387158552) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443400389) (lf 107763951951940) (lf 16443400389) (lf 16443400389)) (node (lf 7986896951) (lf 17181818990) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1006706695) (lf 3195157) (lf 7969930296323065118788) (lf 1006706695)) (node (lf 30239724199943) (lf 900827139535339566) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228309023) (lf 7896107275837910876200) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 7969885227341442498568) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 3020005381) (lf 3522881) (lf 3020005381) (lf 3020005381)) (node (lf 11068532865973856059428) (lf 131952334995532) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120453701) (lf 8855256909476329340980) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 936845489046421518) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 3506553) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 8265006115321614434320) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040730827) (lf 936833944040112140) (lf 16040730827) (lf 16040730827)) (node (lf 1974385) (lf 13960085584) (lf 1974385) (lf 1974385))) (node (node (lf 101715094462613) (lf 878297595452440606) (lf 101715094462613) (lf 101715094462613)) (node (lf 135801968418983) (lf 8855446045267516456984) (lf 135801968418983) (lf 135801968418983)) (node (lf 103366625961301253300994070) (lf 972886379418288198) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 206716105818200) (lf 1153049058962374692) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 13355835527) (lf 3359007) (lf 8707908146763358076998) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 98966985867316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 175926223028284) (lf 7084369473998944649260) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 78074720927756) (lf 1925349) (lf 1925349))) (node (node (lf 25840603766799) (lf 3539273) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304812884133) (lf 7895891089861657165840) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333810761) (lf 864791189114060854) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080992019110461640) (lf 129752305074196) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12147957909) (lf 783715955024183312) (lf 12147957909) (lf 12147957909)) (node (lf 7717969971) (lf 7084261376612771282968) (lf 7717969971) (lf 7717969971)) (node (lf 62127843418185) (lf 11141341222) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057856721) (lf 16510287990) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269899) (lf 963877533244899358) (lf 1269899) (lf 1269899)) (node (lf 106115288703145) (lf 7084333437505344225310) (lf 106115288703145) (lf 106115288703145)) (node (lf 1777753) (lf 140753058881640) (lf 1777753) (lf 1777753)) (node (lf 17248936127) (lf 1153049059096592422) (lf 17248936127) (lf 17248936127)))))) (node (node (node (node (node (lf 548869) (lf 17181819070) (lf 130854233178222) (lf 548869)) (node (lf 1279072875734794252) (lf 1080953531370700830) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 864792845495992472) (lf 7084360459103108497438) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106505241) (lf 792711608869699592) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 1122313) (lf 3522847) (lf 8707908152260916215888) (lf 1122313)) (node (lf 57727112224777) (lf 1080962874132160564) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115557171377) (lf 8855256905078282829868) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892547) (lf 91268860657676) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365067) (lf 3211601) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488486540) (lf 6420178585559972954128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99135164195684672269221896) (lf 8265042165009354391606) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080992018976014504) (lf 828753600833699860) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 30238650343447) (lf 864770297789153296) (lf 30238650343447) (lf 30238650343447)) (node (lf 16308953267) (lf 8855148807692109463576) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192777) (lf 13154607172) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419314353) (lf 127556503011396) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1597579) (lf 3260675) (lf 1062963873080770640) (lf 1597579)) (node (lf 417827) (lf 783720904101576748) (lf 417827) (lf 417827)) (node (lf 1548459) (lf 8855301933377975222302) (lf 1548459) (lf 1548459)) (node (lf 1008925627905540248) (lf 135249057988616) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 92919001391241) (lf 3457325) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168319113) (lf 107215269232704) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663171) (lf 7084360467899201519662) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 8560027917512914272268) (lf 7852564517) (lf 7852564517))) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 774698305845559312) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906181) (lf 8855401031261475225664) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175177963) (lf 17181098006) (lf 16175177963) (lf 16175177963))) (node (node (lf 87421443301511) (lf 734173610880778264) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973625493) (lf 7895990173451506008088) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 2097307) (lf 1728595) (lf 1728595)) (node (lf 7852679221) (lf 129756868477016) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 10000343173) (lf 3293453) (lf 140751985377368) (lf 10000343173)) (node (lf 125906229469349) (lf 1080958479508570156) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559221) (lf 7084360464600666636328) (lf 12953559221) (lf 12953559221)) (node (lf 794717) (lf 1098975075229401096) (lf 794717) (lf 794717))) (node (node (lf 13624270987) (lf 3522871) (lf 13624270987) (lf 13624270987)) (node (lf 7181033515) (lf 963880284506996808) (lf 7181033515) (lf 7181033515)) (node (lf 12027736542807803314182) (lf 8265042160611307880494) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 90169483231246) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697043081) (lf 3408241) (lf 114908697043081) (lf 114908697043081)) (node (lf 132503030849709) (lf 8264952072126085890064) (lf 132503030849709) (lf 132503030849709)) (node (lf 1663115) (lf 101165472743432) (lf 1663115) (lf 1663115)) (node (lf 16175194343) (lf 108862791794726) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026205551422750854) (lf 963877532842246168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512780695877238806) (lf 8265006119719660945432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134154915823812) (lf 127555698122856) (lf 134154915823812) (lf 134154915823812)) (node (lf 16577880247) (lf 8707610890496253411364) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617368583) (lf 3293463) (lf 1153040265016705092) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 963877534318641198) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581247) (lf 8855401018067335692328) (lf 1581247) (lf 1581247)) (node (lf 15101264080) (lf 8560226073697495678984) (lf 15101264080) (lf 15101264080))) (node (node (lf 95117487743109) (lf 3260741) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292645) (lf 1008923977362178134) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 8855301945472603127860) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161895) (lf 8707836058382994440206) (lf 7584161895) (lf 7584161895))) (node (node (lf 1677893651) (lf 3383707) (lf 1677893651) (lf 1677893651)) (node (lf 132504104607889) (lf 8855337954478412857360) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040681671) (lf 738675560569667598) (lf 16040681671) (lf 16040681671)) (node (lf 1657386792662171752) (lf 16376004724) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 119307280490633) (lf 864777994168983582) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925158) (lf 6420241643651337650206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 1107994368239648838) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248985325) (lf 972874287676063782) (lf 17248985325) (lf 17248985325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105537) (lf 972885283463430212) (lf 77978150488493595035746308)) (node (lf 1288081174635470870) (lf 783718705078321192) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 516157) (lf 8264952079822667284510) (lf 516157) (lf 516157)) (node (lf 5973286937) (lf 82472499068936) (lf 5973286937) (lf 5973286937))) (node (node (lf 40134926082057) (lf 3260709) (lf 1153049062452035672) (lf 40134926082057)) (node (lf 97318121824421) (lf 878307492667850806) (lf 97318121824421) (lf 97318121824421)) (node (lf 869299194305118384) (lf 8265006130714777223212) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 108861046964236) (lf 1925283) (lf 1925283))) (node (node (lf 9731956871) (lf 3490135) (lf 9731956871) (lf 9731956871)) (node (lf 25841409253391) (lf 7895918111459421437968) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502125765) (lf 1080963973643862070) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726091) (lf 1153040261795479572) (lf 15906726091) (lf 15906726091))) (node (node (lf 30238650327059) (lf 89619861962768) (lf 30238650327059) (lf 30238650327059)) (node (lf 64324987412517) (lf 6420241640352802766872) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396716465226405969936) (lf 13959913552) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8892402629997261095088) (lf 114362497499206) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1071975470382039128) (lf 1089541)) (node (lf 1466531) (lf 819749694678155308) (lf 1466531) (lf 1466531)) (node (lf 1564827) (lf 8855337962174994251806) (lf 1564827) (lf 1564827)) (node (lf 1007709) (lf 1153011673687425032) (lf 1007709) (lf 1007709))) (node (node (lf 6198790635083801870468) (lf 3408175) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521225897) (lf 963877535526600768) (lf 128105521225897) (lf 128105521225897)) (node (lf 11953832472922519257092) (lf 8855247898978539700270) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241477) (lf 972874285931233292) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361882121) (lf 3178857) (lf 44531361882121) (lf 44531361882121)) (node (lf 96218744414351) (lf 6641611572038928285712) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013001) (lf 1080973869248512072) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507057823917) (lf 91270471270436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118207768879239) (lf 783715955561054232) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424759972) (lf 7084360455804573614104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1990867) (lf 101166076616740) (lf 1990867) (lf 1990867)) (node (lf 16443662517) (lf 130857453863016) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074117765) (lf 3293455) (lf 1108019661100728436) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 819750800632234030) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548469) (lf 7084369471799921393704) (lf 1548469) (lf 1548469)) (node (lf 6376054815) (lf 7305793433487435923464) (lf 6376054815) (lf 6376054815))) (node (node (lf 1140957195) (lf 3506491) (lf 1140957195) (lf 1140957195)) (node (lf 11745452171) (lf 1080973874818842696) (lf 11745452171) (lf 11745452171)) (node (lf 15503794375) (lf 1080959575597350958) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 108861181181966) (lf 16040927463) (lf 16040927463))) (node (node (lf 936828446616682632) (lf 3277173) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106114751783057) (lf 819734302119346192) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928551661581) (lf 1071931486360158216) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958123) (lf 129753513033766) (lf 1958123) (lf 1958123))) (node (node (lf 48929945346057) (lf 756694358199435294) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107957911) (lf 8265042148516679974936) (lf 101717107957911) (lf 101717107957911)) (node (lf 134154915709076) (lf 972885282054144068) (lf 134154915709076) (lf 134154915709076)) (node (lf 1112522164304265398) (lf 1044931881579905060) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4765048839) (lf 3490073) (lf 7969930297422576746566) (lf 4765048839)) (node (lf 127005875314855) (lf 1008913530592428078) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819226783) (lf 783720898263105580) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 1153040260990173192) (lf 843877) (lf 843877))) (node (node (lf 94567664820362) (lf 3211591) (lf 94567664820362) (lf 94567664820362)) (node (lf 130303739125925) (lf 5829855753602429288464) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 963869282075770932) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161833) (lf 90169885884436) (lf 7584161833) (lf 7584161833))) (node (node (lf 3556941829) (lf 878285499884830736) (lf 3556941829) (lf 3556941829)) (node (lf 8855301943827497320592) (lf 8265105194513416765456) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 130855844004038) (lf 96766956363796) (lf 130855844004038) (lf 130855844004038)) (node (lf 132507192107241) (lf 13289062470) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972861642219094152) (lf 900806791725080606) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653868811560468630) (lf 7379472335485979164702) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 1044953869060997208) (lf 135804116164759) (lf 135804116164759)) (node (lf 17181868268) (lf 1044936279760633894) (lf 17181868268) (lf 17181868268))))) (node (node (node (node (lf 1335429) (lf 17248952545) (lf 936857585956028486) (lf 1335429)) (node (lf 87421510402190) (lf 864783491928686632) (lf 87421510402190) (lf 87421510402190)) (node (lf 516147) (lf 819741998700740638) (lf 516147) (lf 516147)) (node (lf 14564384921) (lf 11812274184) (lf 14564384921) (lf 14564384921))) (node (node (lf 79791760605869319544422404) (lf 3211559) (lf 1153056759033544792) (lf 79791760605869319544422404)) (node (lf 97318121824393) (lf 1008913531129298998) (lf 97318121824393) (lf 97318121824393)) (node (lf 1153027620231119024) (lf 8855337969871575646252) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911371) (lf 3391835) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142112669538808283150) (lf 7084306408210998558736) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107132035271) (lf 900825483691229248) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071986469458493610) (lf 12349259798) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47830836371463) (lf 963849490866397200) (lf 47830836371463) (lf 47830836371463)) (node (lf 11363716799950764785684) (lf 774702703892070424) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14027399313) (lf 15570264168) (lf 14027399313) (lf 14027399313)) (node (lf 1990771) (lf 17181491270) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 1071986465498316908) (lf 4630585349)) (node (lf 55528894341157) (lf 900814488306475052) (lf 55528894341157) (lf 55528894341157)) (node (lf 855787295240175770) (lf 8265105202209998159902) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007699) (lf 101166882029576) (lf 1007699) (lf 1007699))) (node (node (lf 7379454317793767399558) (lf 3391797) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8560118009301034123428) (lf 1080969474624847936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15369576645) (lf 7896026214343152943150) (lf 15369576645) (lf 15369576645)) (node (lf 15906676901) (lf 7969930265536739541004) (lf 15906676901) (lf 15906676901))) (node (node (lf 1225023080250834952) (lf 3359083) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8781505959783715651750) (lf 783705505100316688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7969930299079227113608) (lf 1080981565829988428) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1957999) (lf 118758262374436) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488007) (lf 864780748853870616) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857885867424645268) (lf 8855247886883911794712) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564352197) (lf 101166211096614) (lf 14564352197) (lf 14564352197)) (node (lf 16443547829) (lf 135255768875116) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221798021) (lf 3490065) (lf 8560181070686570725444) (lf 13221798021)) (node (lf 1368103) (lf 864786790463569966) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 7896071247040891846696) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 8707745983091911983112) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 3020038157) (lf 3440961) (lf 3020038157) (lf 3020038157)) (node (lf 24741897609229) (lf 123156241842252) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430036103) (lf 7084369478396991160372) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 129751902421006) (lf 16577847527) (lf 16577847527))) (node (node (lf 936845489248239752) (lf 3375481) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318390276241) (lf 7379562399781945344016) (lf 97318390276241) (lf 97318390276241)) (node (lf 100344827939109294114947084) (lf 96766419492876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 1507504) (lf 16040911023) (lf 16040911023))) (node (node (lf 1261056275853262856) (lf 878296495940796446) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 101717107859607) (lf 1080947480969445400) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 1107993268728021060) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852597337) (lf 8707836070477622345764) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 13355786375) (lf 3473693) (lf 8560262136579375169606) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 864790088998453300) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 175926223028284) (lf 810742496027377708) (lf 175926223028284) (lf 175926223028284)) (node (lf 942187) (lf 9003074032256896827400) (lf 942187) (lf 942187))) (node (node (lf 17043571204107) (lf 3342663) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304007577765) (lf 6715299469142098378768) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745221) (lf 8855401024664405458996) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789388457) (lf 107762072190996) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12147925139) (lf 756694357259911184) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 6420178589958019465240) (lf 3691421747) (lf 3691421747)) (node (lf 130855441318030) (lf 738675561106538518) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507192074417) (lf 15839199340) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 972878684850651272) (lf 107212987531294) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719529) (lf 8855211861385427648542) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108004270019068054) (lf 140751985139800) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16376496316) (lf 8707836071577133973542) (lf 16376496316) (lf 16376496316))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1098987172541661254) (lf 1335431)) (node (lf 1335331) (lf 1008898686447255592) (lf 1335331) (lf 1335331)) (node (lf 1007667) (lf 7379562407478526738462) (lf 1007667) (lf 1007667)) (node (lf 15101272265) (lf 114358336749576) (lf 15101272265) (lf 15101272265))) (node (node (lf 110510650499207) (lf 3457321) (lf 1153055660595642472) (lf 110510650499207)) (node (lf 128104447402121) (lf 900827140743299136) (lf 128104447402121) (lf 128104447402121)) (node (lf 614467) (lf 8265105209906579554348) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 17181016076) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480967) (lf 3440993) (lf 10671480967) (lf 10671480967)) (node (lf 11142328850567594819598) (lf 6641602564839673528336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595147913) (lf 963875879145537600) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722662957) (lf 118757322850326) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 84023517546404981246148614) (lf 1008913528579162128) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 6641611576436974796824) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085524113) (lf 16375832692) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880275) (lf 130855843250256) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 140750643200068) (lf 2483200005)) (node (lf 99517413531813) (lf 1008900885470511148) (lf 99517413531813) (lf 99517413531813)) (node (lf 532541) (lf 8264916056523206393896) (lf 532541) (lf 532541)) (node (lf 1728667) (lf 972874285662797832) (lf 1728667) (lf 1728667))) (node (node (lf 9814001136676590682123) (lf 3408183) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 8560118009301034107016) (lf 109962102145096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630279) (lf 7896071250339426730030) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 8707908114877520871436) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316511015049) (lf 3309933) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959233624260750) (lf 6715425569931664982032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443753096) (lf 9127813128) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13503521126143666995246) (lf 135250937036836) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7895918115861830975622) (lf 900827138058944536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 8855256894083166552088) (lf 65424633159703) (lf 65424633159703)) (node (lf 14161584277) (lf 17181311099) (lf 14161584277) (lf 14161584277)) (node (lf 7986798679) (lf 135256305746036) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1543577607) (lf 3277077) (lf 8560226106682844512324) (lf 1543577607)) (node (lf 56628540203047) (lf 95668450983982) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228243487) (lf 8265042157312772997160) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457315920) (lf 8560181037701221892104) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5167489029) (lf 3547567) (lf 5167489029) (lf 5167489029)) (node (lf 11068532857727317475340) (lf 131948912148547) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933166964805) (lf 7379562419573154644020) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 972874286065451022) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3539321) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 8855301925681393827856) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027415695) (lf 1044920335097200652) (lf 14027415695) (lf 14027415695)) (node (lf 62129856946281) (lf 14496956504) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094462601) (lf 810737553727979550) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968418967) (lf 7084306415907579953182) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 1044943975603830854) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 206716105719896) (lf 101166882275366) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 11208417415) (lf 3408159) (lf 1153049061244076102) (lf 11208417415)) (node (lf 1384489) (lf 963869282075697204) (lf 1384489) (lf 1384489)) (node (lf 21475369022) (lf 7379517379178834346028) (lf 21475369022) (lf 21475369022)) (node (lf 1990885) (lf 792711609138135052) (lf 1990885) (lf 1990885))) (node (node (lf 25840603750411) (lf 3391821) (lf 25840603750411) (lf 25840603750411)) (node (lf 130303739076749) (lf 8264825971336519286800) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852041) (lf 7896071254737473241142) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110461608) (lf 130851816718356) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12147925125) (lf 878297594512916496) (lf 12147925125) (lf 12147925125)) (node (lf 12282405043) (lf 7379409281792660979736) (lf 12282405043) (lf 12282405043)) (node (lf 44535388905489) (lf 1441947) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057856689) (lf 2097336) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 156134677839884) (lf 1008893184392323102) (lf 156134677839884) (lf 156134677839884)) (node (lf 106115288703129) (lf 783713201681711134) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348809) (lf 140753863925876) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577847487) (lf 114361558761552) (lf 16577847487) (lf 16577847487)))))) (node (node (node (node (node (lf 548871) (lf 16510730430) (lf 17181376688) (lf 548871)) (node (lf 1302559) (lf 1080950779504255006) (lf 1302559) (lf 1302559)) (node (lf 833265998702641304) (lf 7379508364282998194206) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 5973401625) (lf 8707502788712033533960) (lf 5973401625) (lf 5973401625))) (node (node (lf 22541666230281) (lf 3178789) (lf 8781713142954398154832) (lf 22541666230281)) (node (lf 1333122667058085924) (lf 864791188308672547) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 141300197728441) (lf 7379562415175108132908) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 11812306956) (lf 1892515) (lf 1892515))) (node (node (lf 96216999387275) (lf 3244369) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 6715326490739862650896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99135754527527676485877768) (lf 8855337975369133785142) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976939) (lf 101166882127892) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830836387863) (lf 878307490117713936) (lf 47830836387863) (lf 47830836387863)) (node (lf 8929043885775664726162) (lf 7084306412609045069848) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 13154345028) (lf 53331750363153) (lf 53331750363153)) (node (lf 132506789224625) (lf 129755526299716) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1335443) (lf 3293443) (lf 1071971072335528016) (lf 1335443)) (node (lf 1351843) (lf 810742494416699427) (lf 1351843) (lf 1351843)) (node (lf 1548443) (lf 900806791993557022) (lf 1548443) (lf 1548443)) (node (lf 778333) (lf 17180983304) (lf 778333) (lf 778333))) (node (node (lf 110511187435657) (lf 3506477) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521160357) (lf 963875879145439267) (lf 128105521160357) (lf 128105521160357)) (node (lf 1728707) (lf 810743595539005486) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 792724803277864972) (lf 6778560549) (lf 6778560549))) (node (node (lf 9346855575561) (lf 3162467) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403519221927) (lf 7895981161854204739600) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502109321) (lf 8855446067257749012544) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873069) (lf 1153030366324899862) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985504407) (lf 711652308504789016) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025317) (lf 8264925054926368129048) (lf 134702591025317) (lf 134702591025317)) (node (lf 7718232147) (lf 2097275) (lf 7718232147) (lf 7718232147)) (node (lf 7852564533) (lf 135254426697816) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 1108013064030961768) (lf 11074084997)) (node (lf 99517413499013) (lf 1080958476085649452) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 810740297004122152) (lf 12953559213) (lf 12953559213)) (node (lf 761933) (lf 1107982274484158472) (lf 761933) (lf 761933))) (node (node (lf 13624500363) (lf 3359035) (lf 13624500363) (lf 13624500363)) (node (lf 11745468587) (lf 1008916274136809539) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 8855337970971087274030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 91268994875406) (lf 7986798663) (lf 7986798663))) (node (node (lf 114910844559501) (lf 3457393) (lf 114910844559501) (lf 114910844559501)) (node (lf 106114751783081) (lf 8855247882485865283600) (lf 106114751783081) (lf 106114751783081)) (node (lf 59928820162629) (lf 891787501265010696) (lf 59928820162629) (lf 59928820162629)) (node (lf 1974511) (lf 114360350015526) (lf 1974511) (lf 1974511))) (node (node (lf 1253401) (lf 1008889885857701912) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503480342) (lf 8855301930079440338968) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 118761350267028) (lf 134152767889524) (lf 118761350267028) (lf 118761350267028)) (node (lf 16577781975) (lf 1153012775078117412) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4764852231) (lf 3375385) (lf 8707908145663846449220) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 1008901980485435427) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 8855446054063609479208) (lf 12819292335) (lf 12819292335)) (node (lf 17181712600) (lf 8707800026287440527368) (lf 17181712600) (lf 17181712600))) (node (node (lf 774698310208405636) (lf 3293509) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 1080981565829988419) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453641) (lf 900818886621462580) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274537) (lf 1153040261392826382) (lf 7047274537) (lf 7047274537))) (node (node (lf 3556941843) (lf 94568939282476) (lf 3556941843) (lf 3556941843)) (node (lf 7084346957107568115856) (lf 963849490866470928) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 13624729743) (lf 101165472792590) (lf 13624729743) (lf 13624729743)) (node (lf 1657386792662171728) (lf 16510222454) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 119309428007061) (lf 864780749256523806) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925142) (lf 6641602572536254922782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 140750776918086) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248985277) (lf 1044931881714122790) (lf 17248985277) (lf 17248985277))))) (node (node (node (node (lf 1106053) (lf 17248952545) (lf 1098986073030033476) (lf 1106053)) (node (lf 1288081174635470862) (lf 878297596123529256) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 499763) (lf 8855247890182446678046) (lf 499763) (lf 499763)) (node (lf 12691792317210438467608) (lf 1153003977105915912) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 79790579942186610048679940) (lf 3309861) (lf 8781713147352444665944) (lf 79790579942186610048679940)) (node (lf 101716168335525) (lf 1008906378532012067) (lf 101716168335525) (lf 101716168335525)) (node (lf 9445602264933595545776) (lf 8855301941074556616748) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990851) (lf 114358605185036) (lf 1990851) (lf 1990851))) (node (node (lf 96217938927759) (lf 3539287) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049810471) (lf 8264852992934283558928) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147973) (lf 8265105215404137693238) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 8707908119275567382548) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830836371475) (lf 79169938022416) (lf 47830836371475) (lf 47830836371475)) (node (lf 64324987297813) (lf 6641602569237720039448) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078722576) (lf 14496784472) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9445818464107209818288) (lf 118760544075846) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 872488965) (lf 3482023) (lf 1098997068146311256) (lf 872488965)) (node (lf 1351717) (lf 864785690750451747) (lf 1351717) (lf 1351717)) (node (lf 1466539) (lf 963857187447865374) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 792724803009429512) (lf 778315) (lf 778315))) (node (node (lf 7379382255801213173892) (lf 3440943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289417) (lf 1008911880586788928) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681079912863791333380) (lf 7084369475098456277038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1044931879969292300) (lf 15638241445) (lf 15638241445))) (node (node (lf 1224988445433233416) (lf 3211625) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131403384971407) (lf 6715398548333900709904) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035209) (lf 8855401035659521736776) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175177901) (lf 11812503588) (lf 16175177901) (lf 16175177901))) (node (node (lf 118209782161559) (lf 878297595049787416) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759956) (lf 810731500911099928) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728659) (lf 1044925283906158628) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 135255500439656) (lf 2007269) (lf 2007269)))) (node (node (node (lf 13221601413) (lf 3375377) (lf 140753864425588) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 878301994572759086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548461) (lf 8264961092519480180776) (lf 1548461) (lf 1548461)) (node (lf 1843297) (lf 7674728314962298044424) (lf 1843297) (lf 1843297))) (node (node (lf 3020005387) (lf 3350935) (lf 3020005387) (lf 3020005387)) (node (lf 15772016811) (lf 117653516156963) (lf 15772016811) (lf 15772016811)) (node (lf 13490512007) (lf 8265105211006091182126) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 114358739402766) (lf 16577798375) (lf 16577798375))) (node (node (lf 7674638247921714299016) (lf 3162487) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 132504104607919) (lf 7896026197850478526480) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939109294114947140) (lf 140747891343368) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943791) (lf 130853024677926) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945329673) (lf 878294296917508126) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669491) (lf 8855337958876459368472) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 972885279906660420) (lf 1761367) (lf 1761367)) (node (lf 7986913385) (lf 1062946280089419812) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 9597689991) (lf 3375389) (lf 8560226107782356140102) (lf 9597689991)) (node (lf 127004935774343) (lf 1080959579020197934) (lf 127004935774343) (lf 127004935774343)) (node (lf 1564847) (lf 8264925065921484406828) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 8707908112678497615880) (lf 942181) (lf 942181))) (node (node (lf 94567463469188) (lf 3227975) (lf 94567463469188) (lf 94567463469188)) (node (lf 130303739125901) (lf 6346364587667236257808) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933703852101) (lf 1008905279020564532) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129453998121) (lf 91269397528596) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10182836929063844724740) (lf 734173610343907344) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8855301943827497287824) (lf 8855401004873196158992) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 114362766901390) (lf 101165472841748) (lf 114362766901390) (lf 114362766901390)) (node (lf 132507192107185) (lf 13960151120) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 972878684850667668) (lf 900827138461597726) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719541) (lf 774706002426953758) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 1071975466825269336) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753864851644) (lf 1107986674543935526) (lf 140753864851644) (lf 140753864851644))))) (node (node (node (node (lf 1597573) (lf 17248952513) (lf 972886382975057990) (lf 1597573)) (node (lf 104464276209814) (lf 900812295390167080) (lf 104464276209814) (lf 104464276209814)) (node (lf 516139) (lf 7896026205547059920926) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 12349145096) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 79791760605869320014209030) (lf 3227943) (lf 8781713156148537688168) (lf 79791760605869320014209030)) (node (lf 128104984289447) (lf 1080963973643788342) (lf 128104984289447) (lf 128104984289447)) (node (lf 1153027620096901296) (lf 963864884029259820) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315726437) (lf 130851279847436) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671480971) (lf 3318163) (lf 10671480971) (lf 10671480971)) (node (lf 11142328850567594852390) (lf 7379454313390888255504) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912455614601) (lf 7896107289032050409536) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 107762206408726) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 963877532305375248) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363716799950764670996) (lf 7895981166252251250712) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16175079633) (lf 15838961772) (lf 16175079633) (lf 16175079633)) (node (lf 7986913395) (lf 118761215164496) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 1062957276547874884) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 94568939356204) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 8855401012569777553438) (lf 1548349) (lf 1548349)) (node (lf 1007691) (lf 882802293115224072) (lf 1007691) (lf 1007691))) (node (node (lf 7379454317793767399556) (lf 3424565) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8560081976655523119240) (lf 1080969471201927232) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13490495621) (lf 8264961095818015064110) (lf 13490495621) (lf 13490495621)) (node (lf 16443547845) (lf 1153035863212032012) (lf 16443547845) (lf 16443547845))) (node (node (lf 79724190736521) (lf 3539307) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781442908838841073806) (lf 7895990169053459496976) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560226109437932765320) (lf 1080987063388209228) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856929839) (lf 127554355527716) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118208171532423) (lf 864774695835664408) (lf 118208171532423) (lf 118208171532423)) (node (lf 1499191) (lf 7084369463003828371480) (lf 1499191) (lf 1499191)) (node (lf 16443449555) (lf 972868787232243750) (lf 16443449555) (lf 16443449555)) (node (lf 2023543) (lf 17181802604) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7231862348606289805445) (lf 3522833) (lf 8707755023276515573828) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 878307492130979886) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592287) (lf 8265006128515753967656) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 1153029265873731592) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5167521805) (lf 3473729) (lf 5167521805) (lf 5167521805)) (node (lf 59926403915789) (lf 123151745384515) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 819754093328646196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 135249460641806) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833321) (lf 864770298393133072) (lf 132503030833321) (lf 132503030833321)) (node (lf 100344827939109294114897932) (lf 101165472776204) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 13154779204) (lf 16040911023) (lf 16040911023))) (node (node (lf 1261056275853246472) (lf 783715955963707422) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 135802102669479) (lf 8265105198911463276568) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 140750642700356) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338862825560) (lf 1153040262869221412) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 10134610055) (lf 3490077) (lf 8707836089169320017990) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 878307492533633076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 175926223028284) (lf 8264952087519248678956) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 1153051256106614792) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25839664226315) (lf 3424585) (lf 25839664226315) (lf 25839664226315)) (node (lf 103915728511117) (lf 7084234350616960499728) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166948361) (lf 8855446060660679245876) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 114359142055956) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516071190661) (lf 878294295977984016) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187603) (lf 6641539518842936737816) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 1044920335768289302) (lf 1712209) (lf 1712209)) (node (lf 141303419363505) (lf 15973417070) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1302683) (lf 963859941058854942) (lf 1302683) (lf 1302683)) (node (lf 106115288719513) (lf 6641611579735509680158) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108004270018969750) (lf 140751984877656) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249001711) (lf 1153040263003439142) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 1107994371796418630) (lf 1597575)) (node (lf 303139) (lf 1008898681950724136) (lf 303139) (lf 303139)) (node (lf 11585104751533025017898) (lf 864777994974527518) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101272217) (lf 118756383326216) (lf 15101272217) (lf 15101272217))) (node (node (lf 92919001325701) (lf 3375405) (lf 1153056760107286632) (lf 92919001325701)) (node (lf 101716705222821) (lf 105558217064483) (lf 101716705222821) (lf 101716705222821)) (node (lf 680003) (lf 8855401020266358947884) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 6125057699778824273932) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745222791) (lf 3473761) (lf 11745222791) (lf 11745222791)) (node (lf 97318524510375) (lf 6715389541134645952528) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013061) (lf 1008911876090331200) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129722466349) (lf 127553416003606) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87421443301523) (lf 1080953530431176720) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702322573477) (lf 6715398552731947221016) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178546321) (lf 16375570548) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577880243) (lf 135253889826896) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 140750777417798) (lf 4630683653)) (node (lf 95119098552453) (lf 1008900880973979692) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074925) (lf 6641611585233067819048) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 1044931879700856840) (lf 1663131) (lf 1663131))) (node (node (lf 9597722763) (lf 3424567) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 109956263641155) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 8265006131814288850990) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274567) (lf 1153049057351761932) (lf 7047274567) (lf 7047274567))) (node (node (lf 114908697059465) (lf 3162479) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318524526761) (lf 7084360451406527102992) (lf 97318524526761) (lf 97318524526761)) (node (lf 1663051) (lf 738675560167014408) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 17181212708) (lf 16175194347) (lf 16175194347))) (node (node (lf 7896026205551489900690) (lf 89620398833688) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 11437260579116744491030) (lf 7379562404179991855128) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16443449541) (lf 107764488822852) (lf 16443449541) (lf 16443449541)) (node (lf 7986667575) (lf 17181868148) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617319431) (lf 3162391) (lf 8707800059272789360708) (lf 2617319431)) (node (lf 88858040197222780681601030) (lf 107214061273134) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 8855337967672552390696) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401323098192) (lf 8707754990291166740488) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 5167751181) (lf 3178821) (lf 5167751181) (lf 5167751181)) (node (lf 11068532865973856059404) (lf 131954482479180) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259987013) (lf 864790089602433076) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 140749300678670) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 106114751733905) (lf 900799095412162576) (lf 106114751733905) (lf 106114751733905)) (node (lf 16040730823) (lf 140746884603916) (lf 16040730823) (lf 16040730823)) (node (lf 62129856946257) (lf 15570698344) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119307280507017) (lf 819744752982736926) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802505322663) (lf 7895963155152276619294) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 1044943973456347206) (lf 119311441748167) (lf 119311441748167)) (node (lf 206715971502168) (lf 882802295128490022) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 13355901063) (lf 3440927) (lf 1153051260267364422) (lf 13355901063)) (node (lf 22542605918217) (lf 1008905283517022260) (lf 22542605918217) (lf 22542605918217)) (node (lf 21475369020) (lf 819749695282135084) (lf 21475369020) (lf 21475369020)) (node (lf 1876163) (lf 81373255860236) (lf 1876163) (lf 1876163))) (node (node (lf 25840603750407) (lf 3457357) (lf 25840603750407) (lf 25840603750407)) (node (lf 6936768500368374268044) (lf 8855121781696298680336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 8265006136212335362102) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855486620552901755048) (lf 135249863294996) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 810731505810817156) (lf 810737552788455440) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170899) (lf 711652309108768792) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 1441915) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347121) (lf 108864805060676) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 156136825323532) (lf 1008895937332641822) (lf 156136825323532) (lf 156136825323532)) (node (lf 101716973658265) (lf 7895990176750040891422) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510288983) (lf 76974940848136) (lf 6510288983) (lf 6510288983)) (node (lf 17181884654) (lf 118759605272664) (lf 17181884654) (lf 17181884654)))))) (node (node (node (node (node (lf 155659) (lf 2105585) (lf 891820490170613828) (lf 155659)) (node (lf 1288063580368977934) (lf 1080971123556745246) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 864792845495894168) (lf 810734799445983262) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288969) (lf 8707529810309797806088) (lf 6510288969) (lf 6510288969))) (node (node (lf 40133852274697) (lf 3195173) (lf 9003074071839315427408) (lf 40133852274697)) (node (lf 1333122667058085896) (lf 864791194952532022) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 141300197728433) (lf 864785691555921964) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990891) (lf 12349177868) (lf 1990891) (lf 1990891))) (node (node (lf 9731956875) (lf 3359063) (lf 9731956875) (lf 9731956875)) (node (lf 8707709976289488437388) (lf 7084261372214724771856) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99135754527527676485861384) (lf 963870381587398710) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 109412288176133265261412394) (lf 1044936278552674324) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 47830433718279) (lf 900799095143686160) (lf 47830433718279) (lf 47830433718279)) (node (lf 1482805) (lf 7379454317788934766616) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 13288824902) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419117745) (lf 135253084520516) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1597587) (lf 3326211) (lf 140751448440912) (lf 1597587)) (node (lf 1368227) (lf 810742501865848876) (lf 1368227) (lf 1368227)) (node (lf 1564851) (lf 7896107270340352737310) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 792723703497785352) (lf 761939) (lf 761939))) (node (node (lf 110512261177481) (lf 3522861) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447385737) (lf 963875884313002048) (lf 128104447385737) (lf 128104447385737)) (node (lf 1613893) (lf 7896017207143898185774) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 891809492638416908) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898509) (lf 3309923) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015240155279) (lf 8264916043329066860560) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595131529) (lf 963880277192048712) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726061) (lf 8707800033984021921814) (lf 15906726061) (lf 15906726061))) (node (node (lf 118208171548823) (lf 756694357796782104) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025301) (lf 8855220865286147522584) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151123) (lf 747687708499165220) (lf 5839151123) (lf 5839151123)) (node (lf 1675403390463279156) (lf 17181638744) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 13221568645) (lf 3211535) (lf 140753327554668) (lf 13221568645)) (node (lf 125906229502117) (lf 810743593928343587) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581245) (lf 8264952085320225423400) (lf 1581245) (lf 1581245)) (node (lf 6510338135) (lf 140749300629512) (lf 6510338135) (lf 6510338135))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 1008916280780783688) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504384708614) (lf 963865983540887598) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 11812323342) (lf 7986798631) (lf 7986798631))) (node (node (lf 114910844559497) (lf 3482023) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318524493969) (lf 7084369458605781860368) (lf 97318524493969) (lf 97318524493969)) (node (lf 44535388872717) (lf 972852294557827080) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 118758396592166) (lf 16175194287) (lf 16175194287))) (node (node (lf 13745439023113) (lf 1008913529116033048) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730988573316399126) (lf 900803493458673688) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134154915823764) (lf 891820486613844036) (lf 134154915823764) (lf 134154915823764)) (node (lf 16577781943) (lf 891809494249029668) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617434119) (lf 3408153) (lf 1153049061109858372) (lf 2617434119)) (node (lf 100617059377319) (lf 1008901984982138926) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 6641611587432091074604) (lf 12819292319) (lf 12819292319)) (node (lf 17181712592) (lf 8560262102494514708488) (lf 17181712592) (lf 17181712592))) (node (node (lf 79174300680324) (lf 3342661) (lf 79174300680324) (lf 79174300680324)) (node (lf 130304007577771) (lf 1080987063388209187) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745223) (lf 8265042163909842763828) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161893) (lf 8707908115977032499214) (lf 7584161893) (lf 7584161893))) (node (node (lf 1677893637) (lf 734170311808974864) (lf 1677893637) (lf 1677893637)) (node (lf 8855301943827497320616) (lf 1008885487811264528) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16040681615) (lf 1044920335231418382) (lf 16040681615) (lf 16040681615)) (node (lf 1657386792662138960) (lf 2097328) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 119309428007049) (lf 864777994370547742) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076626847213796245654) (lf 6715389548831227346974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 972891876976427088) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248919741) (lf 140749300875302) (lf 17248919741) (lf 17248919741))))) (node (node (node (node (lf 1138821) (lf 17248952513) (lf 1107993272284790852) (lf 1138821)) (node (lf 10551960982613777367054) (lf 810740302842593320) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 499755) (lf 7084369466302363254814) (lf 499755) (lf 499755)) (node (lf 15101272279) (lf 90169080578056) (lf 15101272279) (lf 15101272279))) (node (node (lf 79791760533807327459983364) (lf 3326245) (lf 1153052360986968152) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 1008906383028650038) (lf 128104447402149) (lf 128104447402149)) (node (lf 1153027620231151800) (lf 900814488574951468) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 118756651761676) (lf 1990819) (lf 1990819))) (node (node (lf 10671497359) (lf 3211609) (lf 10671497359) (lf 10671497359)) (node (lf 61027123585063) (lf 8855148803294062952464) (lf 61027123585063) (lf 61027123585063)) (node (lf 110514274869385) (lf 8855401025763917086774) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 1153049057888632852) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832446984211) (lf 107212048007184) (lf 47832446984211) (lf 47832446984211)) (node (lf 11363464594523139899412) (lf 6715389545532692463640) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 15101206729) (lf 14496522328) (lf 15101206729) (lf 15101206729)) (node (lf 9445818464106941382832) (lf 127556637229126) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 140751985311832) (lf 1409359877)) (node (lf 29140078370853) (lf 864785697394393132) (lf 29140078370853) (lf 29140078370853)) (node (lf 1466523) (lf 1008893184392658974) (lf 1466523) (lf 1466523)) (node (lf 1007711) (lf 8707610875103090622472) (lf 1007711) (lf 1007711))) (node (node (lf 7379454313395251101828) (lf 3457327) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160329) (lf 1008911876090257472) (lf 128105521160329) (lf 128105521160329)) (node (lf 11953940559313576148996) (lf 7379517380278345973806) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 1062946278478807052) (lf 16443613413) (lf 16443613413))) (node (node (lf 1225023080250851340) (lf 3309929) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 131403384938639) (lf 7084333429808762830864) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906121) (lf 8855446071655795523656) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676909) (lf 12349374500) (lf 15906676909) (lf 15906676909))) (node (node (lf 100615985488019) (lf 819738699561877528) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 7896017195049270280216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 1044925281758674980) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 17181769832) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11074183301) (lf 3408145) (lf 7674737355146901635140) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 864786790262095907) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 7379562412976084877352) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 7969876220142187741192) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5167489035) (lf 3375425) (lf 5167489035) (lf 5167489035)) (node (lf 8633859947400709554314) (lf 117653516156995) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023060679) (lf 8855401021365870575662) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 118756785979406) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845489248256140) (lf 3252619) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 132503030849681) (lf 8264961079325340647440) (lf 132503030849681) (lf 132503030849681)) (node (lf 100344237589254090412032012) (lf 10403020812) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943791) (lf 135251071254566) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261021641035644936) (lf 774708756708950046) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015777091751) (lf 963853888912982040) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254343) (lf 1044942873944719428) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913369) (lf 1044936279626416164) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 10134560903) (lf 3391773) (lf 8707800060372300988486) (lf 10134560903)) (node (lf 100617059360903) (lf 1080971124630487086) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564831) (lf 8855220876281263800364) (lf 1564831) (lf 1564831)) (node (lf 827459) (lf 1153049057083326472) (lf 827459) (lf 827459))) (node (node (lf 94567664820356) (lf 3260743) (lf 94567664820356) (lf 94567664820356)) (node (lf 103915728511141) (lf 6420151563962208682000) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874309) (lf 1080962874132234292) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 11812372500) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516071190675) (lf 711647910458277904) (lf 99516071190675) (lf 99516071190675)) (node (lf 8855301943827363070096) (lf 8855446040869469945872) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 130855844003982) (lf 101165002874900) (lf 130855844003982) (lf 130855844003982)) (node (lf 141303419363561) (lf 14497022040) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7969822186296669536392) (lf 89620801486878) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107974313) (lf 7895981169550786134046) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108004270019068102) (lf 1098997064589541464) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17181868220) (lf 140749837746214) (lf 17181868220) (lf 17181868220))))) (node (node (node (node (lf 1138823) (lf 17248821441) (lf 1062958375522631750) (lf 1138823)) (node (lf 104464276209806) (lf 900812289283219496) (lf 104464276209806) (lf 104464276209806)) (node (lf 1007679) (lf 8264961087021922041886) (lf 1007679) (lf 1007679)) (node (lf 123709622509721) (lf 107761266884616) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 79791760605869320014209028) (lf 3309863) (lf 9003074085033454960744) (lf 79791760605869320014209028)) (node (lf 101716168335497) (lf 900825489529700416) (lf 101716168335497) (lf 101716168335497)) (node (lf 565315) (lf 1008900880974053420) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 134149814779916) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745222795) (lf 3375457) (lf 11745222795) (lf 11745222795)) (node (lf 11142328842320922066958) (lf 7895963147455695224848) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107668906183) (lf 8265042170506912530496) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722712141) (lf 108861718052886) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 84022336846697872777953286) (lf 1008895936393117712) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740197) (lf 8264916047727113371672) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206673) (lf 15973179502) (lf 15101206673) (lf 15101206673)) (node (lf 7852679219) (lf 127557308317776) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2483134469) (lf 3211529) (lf 1071964475802632260) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 963864889196724268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575925) (lf 8855446048566051340318) (lf 4362575925) (lf 4362575925)) (node (lf 12765696389844770111562) (lf 891809492369981448) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 1138699) (lf 3506485) (lf 1138699) (lf 1138699)) (node (lf 8560118005452542083208) (lf 1080971125838446656) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125907571875973) (lf 7379562416274619760686) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 8707836057283482812428) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316511015053) (lf 3195245) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715651726) (lf 8264925050528321617936) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262138234951729288) (lf 8855446079352376918102) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856897071) (lf 129753378816036) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118209782210711) (lf 878307490654584856) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 819738700165857304) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564352149) (lf 1044926383417786406) (lf 14564352149) (lf 14564352149)) (node (lf 7986896983) (lf 135255903092846) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1105927) (lf 3178773) (lf 1153030369411907652) (lf 1105927)) (node (lf 30239321546759) (lf 900815587817930787) (lf 30239321546759) (lf 30239321546759)) (node (lf 4228309039) (lf 8855301938875533361192) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 7674737322161552801800) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217707533) (lf 3506497) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068316684945203691532) (lf 123158389325900) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1646665) (lf 8264961099116549947444) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 17181032462) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 7896071233846752313360) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027415751) (lf 882790748511567884) (lf 14027415751) (lf 14027415751)) (node (lf 1958063) (lf 13288996934) (lf 1958063) (lf 1958063))) (node (node (lf 84122774184073) (lf 783713201077731358) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669463) (lf 8855401009271242670104) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 936857582399258694) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716105818216) (lf 8707908128071660404772) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 11208351879) (lf 3522845) (lf 1153040265150922822) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 900827139937992756) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 175926223028284) (lf 8855247897879028072492) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 1153055654153191432) (lf 1892581) (lf 1892581))) (node (node (lf 25839664226311) (lf 3457353) (lf 25839664226311) (lf 25839664226311)) (node (lf 130304007577741) (lf 684626313297985552) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 7379562420672666271798) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 127553281785876) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10268876933) (lf 774708755769425936) (lf 10268876933) (lf 10268876933)) (node (lf 7717953587) (lf 6715326495137909162008) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395977) (lf 11007123492) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419347177) (lf 16376070260) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269907) (lf 963857187447791646) (lf 1269907) (lf 1269907)) (node (lf 101717107875993) (lf 6715398556030482104350) (lf 101717107875993) (lf 101717107875993)) (node (lf 1108003719927611542) (lf 1108013062084804712) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249001663) (lf 8707908129171172032550) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 140750777352262) (lf 1204363)) (node (lf 319523) (lf 1008913530189774888) (lf 319523) (lf 319523)) (node (lf 1564861) (lf 7896071241543333707806) (lf 1564861) (lf 1564861)) (node (lf 14564270233) (lf 127552476479496) (lf 14564270233) (lf 14564270233))) (node (node (lf 110511187370117) (lf 3391789) (lf 1153056760912593012) (lf 110511187370117)) (node (lf 97318121808009) (lf 105564055633984) (lf 97318121808009) (lf 97318121808009)) (node (lf 1614019) (lf 8855446056262632734764) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 792723703766220812) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745353871) (lf 3490145) (lf 11745353871) (lf 11745353871)) (node (lf 97318524510351) (lf 7084324422609508073488) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035269) (lf 1080969471202000960) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429734148749317144652) (lf 129752439291926) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 100615582834835) (lf 1080943082922860560) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447589) (lf 7084333434206809341976) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353681) (lf 16510050422) (lf 132506252353681) (lf 132506252353681)) (node (lf 1108019665060905138) (lf 17181573200) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4630814725) (lf 3391755) (lf 1098997068683182168) (lf 4630814725)) (node (lf 125905692598437) (lf 1008913530458210348) (lf 125905692598437) (lf 125905692598437)) (node (lf 499765) (lf 7084333443002902364200) (lf 499765) (lf 499765)) (node (lf 14094516378) (lf 1062946278210371592) (lf 14094516378) (lf 14094516378))) (node (node (lf 13624254603) (lf 3473719) (lf 13624254603) (lf 13624254603)) (node (lf 3154485291) (lf 109964249628744) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504451858498) (lf 8855301942174068244526) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 828743704826249230) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559503) (lf 3211631) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751783085) (lf 810727102864588816) (lf 106114751783085) (lf 106114751783085)) (node (lf 7181279307) (lf 747682759421771784) (lf 7181279307) (lf 7181279307)) (node (lf 16175194347) (lf 11812519974) (lf 16175194347) (lf 16175194347))) (node (node (lf 7896026202252887867526) (lf 83567984533528) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503578662) (lf 864774696439644184) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564237461) (lf 108864000188486) (lf 14564237461) (lf 14564237461)) (node (lf 13798700558169410289718) (lf 17181884534) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764803079) (lf 3211543) (lf 8560262135479863541828) (lf 4764803079)) (node (lf 88859811120685952419553314) (lf 963865983540641827) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575599) (lf 1008898681950797864) (lf 12953575599) (lf 12953575599)) (node (lf 141302345441489) (lf 1153030365385375752) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 1008923970718318627) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 40136939708425) (lf 7896071253637961613364) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 140749837549582) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607913) (lf 7896107262643771342864) (lf 132504104607913) (lf 132504104607913)) (node (lf 14027382927) (lf 10403037198) (lf 14027382927) (lf 14027382927)) (node (lf 62129856913489) (lf 15839133804) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119309428007063) (lf 819741998096760862) (lf 119309428007063) (lf 119309428007063)) (node (lf 135801968320663) (lf 8264898036627138740254) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 1071965571220619334) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007731) (lf 891809494383247398) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 1153056757825585222) (lf 13356032135)) (node (lf 57727112241189) (lf 1008905279020490804) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691389105) (lf 7896026213243641315372) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876131) (lf 6051198665889813790732) (lf 1876131) (lf 1876131))) (node (node (lf 9961376916589078724614) (lf 3539277) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8707709976289488486564) (lf 6198817656675055681552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745161) (lf 8855301946572114755638) (lf 57730333745161) (lf 57730333745161)) (node (lf 1049465172316979368) (lf 17181081620) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1237015) (lf 819744752043212816) (lf 1237015) (lf 1237015)) (node (lf 16308936883) (lf 7895918115857467949080) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 1507483) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057660081) (lf 114362363281476) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 156136825651220) (lf 1008893184392585246) (lf 156136825651220) (lf 156136825651220)) (node (lf 106115288604825) (lf 8264925058224903012382) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332287348761) (lf 792710509358055432) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753999085758) (lf 127555698294888) (lf 140753999085758) (lf 140753999085758)))))))
set_option maxRecDepth 524288 in
private def p34770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9da4a6c95d129947e6367850d0d561bfa8fbd17b011d025e475904a812b478c0474001812a000404b51f58a1a1be28f9c3d504ed47c63649176a3d3125c8f451ef90a621ea8f6c2cd086545ee8bd88dea3d700cc8e751e9806612ba8f3c21f0d8e0eec13151e58da20a543c186fa9d97087c3648262907f1b4476540bb907e02ea8f1c83d23c32334479904aa3bf126436285cf098947761929136a3b7079c15480b2a3b311bc10a42f58b5217da172c2f505ca10ca8ebd10311d5475617b80e88bbf177c31f51d3a2d224aa8e8c2f5232d473e24b86a1095d47363a68690a397184c89d51c98f321ad434851c7925e024c41dc915107547160ee806f01610fa636c807309a90f9e1f3842707d1470e35486fe912b2254424c94f10914706008800d037146fe00681baa37b45fc0494861928221828ddc2af0a5e02ca8dcc5970cc50ece120817b075f0ecc21083aea36f13242f7510180fe44028dac5950ccd46ce3a287fca21b11b488651b18a3e1aac37c51af88d220020e0cef1039a3dba0dec1c1003206f28d6c225009609228d5c4550c92454a8d4c15702f9469e30d8662a34b204c33351a3883e202440148a3928e228a453c8db114d16ee2dd863ea3430454014519f835e056c1d88402a33b11941f0519b82ae06ea498c8cd1261206e40d892a846b087401b82d50469466605e8120a32f02f407450df83ea437c31f5195844e09e636d8278a327108c214919186a2124245ec9571179085e2358216a31f02f4073494992be25228c6c229058e00a28bbc05f22ed462e2b3815091d3117c245481b903623a426151898b561e7a825c6c9098712642615041a0961f4c820518783c210228c2c49900d613124a5c6a304721e9c44589411295460e1bd8432a303089c36b8690a2ff224441a517d8b5a18fa8acc06d22b1221e443917b92be20da8bcc5b30c7d45de24c84c3012245d6474895d106945ce3ab81210ad91e6e348879b0c7d45c636586faa2df002c442895d103145b62298474a2d710ec23b49558fb220ae4158954895b125c25644bf893212fa8b4c95d11d1459e7968f5d04fe3cfa8b2c21d0469458e03780ac8b6b16d431f516180fe15b28afcd9f1b1a1f446c8515d892e1a6427784aca2b70b9c2195159858a030409051578f621fba10cc1a7043103be237880281d703ac00780eea2ab15fc09750cd88ce43328a9d1470cad45463e48800a29f11640c1820aa29b1eb43d48690a297191c8a4c659228f11e48a2c91f1242235a10ac1f50429450e231881110021b4c22385558fe21c2424945518aa218a42aa5141902244fe2318802a27b176c897c90910f912562a0874b100610a438944938fde1fc43cc86af0d210a8e11280450d6e0e94151824e816b125420f8492816702d400680b2903f20dc40ec00b103e207205fc0bf01d143ce19f90f290d3255c4344f4388da2012765c22707a60a6413b4ec180b6017402f805900ae3b047658f171eae3d0c19182271ed60a441e982709e331a6c11a4ec18256016c02c912f1e32157c760512f8256017402b912f1eb23d1436e913d1ed944be095805d00be016402b910f225e1b7489e855f1d9144f6113913c90531284414513d85220f4c13b513b8b5217ca89cc5b90c7d44de11386d1052a09d289ac79907ae1f2a899c383086544c61bd83e2a25f157c762512d8b5218fa42cc95f10b124f64ae893c8bd3155c2f4863ea2571ae402984b8a1971e14865511992be221a447c7990f9520a62f1851109a90c86414888e818f07e4063431d86420c74219483191061964418892290f3446443c51298d661cc2893c2790dae1b6c40251258db609da891c22704f144860ad81b8a23f055c0dc511d858a0cf419b511b8eae047c19b511992c6245a88bc17102ee00a288ac23d05f9444e1628336a22315842b48f8aa21f3d64763855f1ead085e0fa811f042d44363ab8802a217089c36e8278a21316a42e44841929e2102883c4470921441640488071a69216e4a0885a9273253c49c510392be237a880c6dd04ed241e4b18906a1ff214c48c489f92c2227a485c921121524264158908a1fb242c49088c091cb239448a888c921f237c4af890ea1f722d44ab8870a1f3237c4af892ca1ef20ac45e83c0a1eb0b1419949458d9a1be2381cf710fa63dba380c7010cee1c0a416c82d128943ce222848aa1e30ffc24550b387f642ca877c229045610ca876c2c5060543ae12980f1067543a63758766a1cf07ac1cc81f0a1cb114486750e3905a2144097486f91a2214e4b0886e905f20bc42950e18476112417e50df82ba085286ec8d11167258445950db8946129431f50d986f6435e1628449086520ce41989070bb543562298451195d434e18c84190781434612a8f3ea19f0dcc1e050cd83ea069410a50cb85560db2864c8851123257444850c781f23b1a862c8cf08e9236641888d8924b206c4928674915f251c45748a992c622a2861c157005143060fa8216a17f16a42e350bd88aa42ee23c90b9841a42de46790b592c621e2440c921110142ce221848aa163112417f50af88a642b621d847901a6235c1008875905e21d2855c0d3040242a6097847d90de2584427447b88fa102c23d50a78c8610ec0ff465d8c921154105465b8cba189432d50a588a211ea851c713086218fa850c5410ad5) (ReplayFast.packedGroup 6 0x93296bc6b9049d4b563c286fca5a71ae412652d185e20932967c06f03b602aa921c4992486240a966d26511d5487602282489e3300f424b81551e324872965c8f3098d4b2688c8236a58f01cc28d80aea58b011c29380aea58700fc25752c18d7e0a0413052bf906e20d488c8891046e45941308263087a0e2415f845710464af645d83c0a5770174140922e895700f4255432f865e4ae636b91228207055c081919aa2870cbc8a152b7805206bc090522da4d24972481c069245919ae01c85470cd50b7e16f88a3118d240632b88c9123119ae2c589031202440c8b4866aa56b0dec1d452b387064622958c2cd0d214abe19b842d059600a40af92ad8c7215ba955c63d0ad94aa68eb920287430e842428408a54f18242fe8bd6a54b1184860476b8d961a9c3b586faa2bb15148ae5279a4f2162a951c77322e14a862348432a53f4364203529d89121dd41b6529b89120dba94cc89704c94a5e1e581bea52b0e9c2e140f381e6065a8e9c4c30ebe474a949c92b252345a4825528f82e6057a92ec03924b943e687c84a890432084080528d808e12e2945c6cd0dfd4a262308210a50f00f48e7528588ce0842941c7490e014a063b786f8a4ff0a6c03880ae90432124410527da3ae131293dc29300e2467a93cc90511c149de25c86b50b8d49d63c18700a4e701cc4af52718d9615c2937c04724db1aac25c4929925215c2935c547095919ae33584aca4d343e49315267a4c61a6401e892d24cb440c2574bc98bfa18245e452638d321bc292ec54722b949662a384aaa393472482552578d6212e2928c15712c5483e31c856ca3a31dd41b348958202225413051cd8a8615b28e4c8f3113209828cfc32522871b5c13a5127807a12ba855c46f21813c6642d800a92c706ec0df84672181258636e84d492bf1b3c26a495d8392483a4abc157233d254636991cc929f143c92c4277852209da4a5c21d1295251e22090aa9283089c89347038e063dda49ac04124b924ce036925692531b2c4af43dd8d4e0f72493c13723a1248624f91c8923f087478c4915a286450211cc21d047108de10e82368953125c25444ab892e12aa258c4970961099610f826484bb087c12e44c589321312130c21f04c1097e10f825e898f126426348db89e64942461c8db1185220e46d888290ef236c43b485591b62152466c921123d21ae490886a904f2334413483d919a20f2412c915104923c648a88f090c72454431484b922a212a421c915108523f64a388fc91ef251c47b489b928e226a428c94710a123d64ab88f4916b255c45a48c992c22322411c961104502ee4b080ba91f7258447d491192c6244231bc9630c6d22e64b188b8922725044a84905929e241240cc95d10311c1e49a8706922324cc3834675925219d2465c9270ce918de48886369193244c31b441d91961072463c8c90839208e463841c8017208c00548219042002a40cc81900152096412800a904f209c005520380ca480a930c60f0cc546ee0f391ba9d9701ac76543e989420fa28ffc4e923fd08d634f8234a09701ac825421983ea0862879c45f21e520a603e882882bf07dc0af42cf84520b3a13ac22704e909ce113827284a30894128424f844a093a125c22504950936112824c84e3089c13844d5894213521c2c22b070909261128248842707d4109421183ea084225cc49f0971449603d9124a4471b64911483f80f620fa900c229240144de03b9136a2a311a48a8510b80fe442a895c49f2255497e2d485eea4bb0aa40a080aa8207040c014525b852e4402183c071044e0a4c191827486030c042118306a4b3011c25086b50971495e154813b0155495609d8120a45713cc91552538276476a928c03d2455493e0be801f01c9493628c84a10bc20fa2925c6b1241549261b690d706dd436623290d8a48f056c0df4899919a2262922c3c90865471602385252389206e35e881aa24b089c1ef9124a3a7474c3785243903a23aa920c6390bed48fe11383d50db609ca13bc22704ee09d41e4831ca3e7089c8f9523d8522440291dc86f08e548b624c922ca4731b6c1ea888ea46f087c1888260895f125c2574263843e098a900c70d240148d614883d3080d48ce092809084f301ec11383df04f148c635e84c2a203089c880522f805e07340494117822e00a2916c5d1098948ae24b8699095d44061e99100a3e71b6c8f94931907a24c437852298eae3d0a913d17b012548960aa81c9033548860f092208b6f16dc31f5223894201f42f684d492bf0ab44af4007800e04024afc7730df924de4af8936908b257442241e383c6488602180b0918b258c462841ca3eb1b3c8fa521f88c6203c248521d82aa072401e816ca4371a0437d42e585ca052a908d2112405485e90b808ea4331a9c384876b0e6119ae33584c2a42f20f446688f30983126426051e180d647847655215844e44028f0d1e11131484e354876f22e14846080884911d9237e36686fa812f237c4af806b012d122e22e83e10842122a907c03d02aa12bc0cd88dd10bb257442e520d8c7217ba905c49f009a12e28f1c05f23c6024a904c79d0865481e0aa819aa26f0c8c89b52058d061a1401451f58d5647d22f3c5e70c7d480e36084c2a4030c7c17380c1059d47fe02f91de87bb0a543bd86fa87b30f641ee8432a3fb143437e51fb844e)) (q (ReplayFast.packedGroup 6 0x51ae1918077233e51aaa38c27d012148b6361875f09de09fc916545380e6011ca29850f0cfe12e244ac3110d862252a37c749066d46f68de92c0a4ab07e40fa806d24aa35eaa36c69505021bc2a35c63d25fa15aaa34cd7b0efa368aa33c43b0c8646aaa32d0b708ed372e27b84ff1b954bf603f92fca8c713f434d82832661518645188d4a8bf1de42b546fd8d4e1bf2a2ec1cb0ba24d5aa2dc67d0cfe00a2a2cc6b1008e148425c543ba876360aa2bc4a10ad551563bb86faa8a707dc0fc849f008e00a2a28c3fd0561513e31e944d8ed615aaa25c6d10df54a2e94585f2a88f1b44a2354499b06137c6c3544785321beaa22c8370119510e02891a8898b017c26251818e124602a20c59302a54a562e281f70c764a540be520583ee07e4902543f80b6071c046543d808e010c2e2543b9b0e13746c8533d8d964cf2a1cc6492819481e2e683b500b6071c90354378da209d26e4c4a10ae5356622a84769aaf35642a485451aad35666ac854b1b9150d6287850d056908260c28208a2af112c8ab52d98dba01fc96c5433874a092aa18c0dd040150be35886af0b8550b623b942b917a234a387c70f0c7d50a611482270661509e321937ea84b06c40da8028a84716a430885c4a8430b2c19b541f8e521c8c348541d8f561ebc348541b88ce06dc10a541988ce06941085417834e0852a0ac6432811504e321940921fe195aa08c643281243fc32c540f8cb604bc42ac8551245503610682e190f2195a16dc2e1081e0b6aa05c0f10ae549069208572a813110406982009cc7416c73184df20d9501e303860117a950161a38150a80710e49e64fc39c523f5c1408fc2a803028c1b0815286731d5c19ac33908520cd29ffc26707cd4ff6406874727f711b440153f99012199a9fbc33705220cea9fac8b911614fce36d8272a7e30dc421953ef888e1fc29f6c44307f6123a9f5c07704e14fa623193e79016123a1cac43d045e0e529f2c543018d4f8e359824ca79f117c9e753e1902e1fc29a1c2bf26854f7e4088666a7bb1acc12553db84aa0c4a9ecc7d527af1ed440253d5914a21d410153d3868a12429e8c45f069a12429e7c34b21654f3615f82dca797204c8da53c98e2a1fca9e3c7bd07814f16137919c8e57209446547258e561c9434853c38b2a19a24acc653119a25629d1c44d101211a43f8880110061c9c9d153c188d24efe3a28802a73b11349ce53bb81c64eea9dec2c5068204443ab846d066d4eee0708028a7730d4c11d82b0a76f1ef487253b58dd61f6a9d9c8090cc94ec60bf81eaa75f094c1df420f88b2192c0ca87bd041e0f049d6c8bd10f94eae139910b0ea215c29d4c6d704e54e9e40487f0a74b165433153a38da6124a9d0c74906653f9613e8fe4a73f23644ad539d90264e0a9cdc6eb0ed14e663f182fea72f08ec1d55373888a0cfc9b953958b5217c29c9c4d10d214e4612a83bea71f1874331538d8c2e198a9c5c17907594e2630e91b8a70f01dc01453858b2e199a9c1c72d0fe14db6235936ca70317f432d537f82d207fa9bec3b126f710b417f53798e2a15329bbc81109214dd63168552a6e7117c248537183120f029b7c37311894d969b2854ea6db0434860536b8c3a19929b4c60f0cc94d9e3688272a6cb23f443953638d6e092a9b0c4a70a994d7e0289256a6bb013c124535b8d5a092a9acc45d07ea123a8aac0d701f208348aa885110fd4d5e02e84e90d92024c8ba84c4a6ab075c8cd5353808a09329a8d2730a3606b405852738a3649ca8fec6ab23f9430e03a90c2a69f1b24130432f80ee0cba463c69b006220dc41a91191122247c11b92c1087a0afc463534d81263b0400048c78d7e017496088c704c54d2e4558318918f0dcc22b8319115e231a9a0c58126814d263b886fca44f489c8e7522b805e48bc8bd922aa68f048c8bb534580664c128a1c07722854d0e462889d05b94cee017933aa683025c256533f8a3a168287ed0fd0bb54cf63b891b0a64b013c99252c38d4a4b0a99dc4f5095d4b6635c805325b14ce6127827521b247ea99bc711059d4cd60198092a62f0c8c98b5233805a01649195333853a0e941275331805a1aec09589318ebe24c4048532f8aae17762ee863e9117222c11b532b89124caa996c31125814cae148836ea65316cc2ad863ea3a71aec8e952db8d56147c905428f80a60a3c96d52ff8d564bfa993c5650c7d4c9615286ad0746093a991c6a90df14c8635284aca2ff1b0c016812522fd49ae352926aa63f1e1428f86fca63b1e14380531b8d9e1bf298cc37b07c94c5e09f8368a62b135c3805313a52220d2988c6ab0a461bfa987c07f04ed4c36361805d025245fe188809122fe0982982d30501254c2e0a2878506dd4c262948700a60f1b3c28b86fea60b499441b5303a60209dc33b824f049a0e5c171831d08660f3c138530185de0e7c12452ff8a1a12e297ec6dd04e94bee1718432a5f30c9c23f90caa5ef00b409292f580b2480c8ba808ea5e701c405841dd83ba458a978c6b7049d4bbe22490eca5db1ab428d86cf0dfd4bae0bc90bea5d301bc0ed80b0a5cf0a9c022807125b54b96356824ca5c7239c1908236a5c300fc3529264a5bf4a444425293a5261bc20afc5ad02bd4a0636592809117222c42d816ca5bb1a948b288e5095d4b6e36886ad25b347ec13a824f21b2) (ReplayFast.packedGroup 6 0xb141b65485845a0b6a3a1c37107591cfe39f87430d21520611d82baa8db0b1417f515588b645529a0c5872681206e26c881aa66313f4998466b89b219aa981c28d260551aea34946a878b13741e24dc38076370a44ac063112950fe35f946ca45713cc915530f8dba4c3a908c0652421474e27191d2a2ff018c8bf4dad8d4636b2261c05f0985501e30594068413192c1045397805e50fa9bfc43f26fd4d36016934ca65b11249cb52bb89fe4aea98fc6ab263d4b7602e932ca4d700dc9355297807e4b728eac15b252d2f2602691d49223181c5e447e18fc22442383c7e10e0d517e19e945ea8e71104a184dbd80e636f2990c03f26411bf614a86fca69f01ac9a753e9888e4fa28fec6cf23f947ae27a91eaa6ab01bc9aa5301853a4c02493c049124d410682087cd0fa240fa969c05325a54f8622393e0a4df149c937496180fe2582a35c0ef24fa433436987caa8d31184a0b545f88da1d4c13490f4a8b719042be8658a8631914a1854558c8a11dc4379430a89f190c21f86090cae43fca13544d889605e43d883aca33b099c8ce5433887211ca6f4c6451bd14e1e235811f04214dee32386430cad4a160db9284a27b44f410553178852107c1a982fea60b192c0c2820aa5c70d5c24852c1902a441a94dc10f218149f62378800a4cb451432c5205834a119c1f051ff8e8a03ba8fbc42d084247ce11d82fea39f0ccc19b80bd270d4726224937b075546562c0812ea2c3185c9d9510180ee46526fbc831041937a606a82009bb711442394dcb80e20a4c0574413808a0a7ca3f43c580661a6498286bd00661a64302927d095d0f0e1e284130785370e1c6816c9b8301749604dbd8a2a51d26dbc51b24dd36ce6a781251abd36b61c682369b530a741d64da7807e49926cdcd831b1a136c6c348e58d4a23926bac6a5007e35d26b6c06b1ad9239601f88e49aeb473c1c692e29ae707dc0fc8a0b141a00a2472c4ad11ca45926b6c6c92391359e215842f0c761e7c3f188009acb1a642564d638f9217da6adc50924ad001e0038d7a9aab012c9024d3f8d4e5152003cd95000e1dec353827b0856237c3b58804800f365400386b304f60bcc69f94331a9251fc0298d43809e172a003d48b22be34f46a18007001a01dc6b18d55024604946cd8d5a9aab09ec6a48d3f22be34f46aa8d731a8637a4003807f1bb617442748dad0062072c02d9216800f09ec6a48d3f22be34f46aa8d731a8636b40188de90396016c31d91f31bee17cc6b28007106a023c26b84e912c2376a003c5d30396016c13d9169108a21748ff8ddb25fa48541848323076a358c003819a9acb457c69e8d430246516c6b181251ab60bdc0754d5583ee18ec0fa807b224a0f4c88085ef0385350e1418d769a7f457c69f8db71a8534fe8af8d3f1a9209eca3f82f3009e012c01580531ace1dfc98b8d391aca370c02c8dcb1ada35546de8dc1039a236c09291f69acf34fc13d800d233e35d26a4d15f04f6359c6a48da70d660bcc6d98d3f28d636a269fcd3f1a8536a631e8d671b4e09eca3f800d28e5369e6a4915f1a86359c13d915f1a92369ca35863d1b6e1bf428b856c9b4f36a46a14d499ace457c13d863d1a924a6c8b086a71b4d4a6e13d84250d660bcca1987ef24371df494d516184f618f469e946b28e618f48b08d3c9b3707e48ea4d4984f6359ca26921b05ee09ec6a4800d28fe359c8af8d9b1a7951363539307289d486e13d8d49001a51fc6b3915f03f203b46cd8d3d0d4e36ca6cdc077029535266b3915f04f610946a48d9b28fe0bcc025943328d21fbc24483670222052a6d9c77b243652026cdcd491ace09ec31e8d9b1b4f4c1ca264d9b84f6457c69e919f1ace35d631e946b0add35268af86a70d6635d269ecda71a7a35226bad45f1a71359ea4485931aea522c3bf827b1ace1acc179930904f636441408d791afe47cca198d9f0f9a366a6b3d48b28be522c13d8d669aeb522c13d800d28fe52126b3d4771b65358e6b382831ac535ce6ba82831ae5522e8af8d38a913457c69c877f04f65224179836f1afe12246d1548984f65216a2f94770a5236ce37e8da99b6609f46d4545f9aee0a0c6c84db79b860a0c6d44da79b4e36dc13e8dac9b4f0a041418da69a7f370c1408db29a7b34fc13f8d3c8dfb1dec36886fca8b707e40fa832302414a2e0eb80aaa40b1acc17d824c87bb1b441ee4f1981963c628afcd7f04f648140f39489251647cc8af81e703b618ec8f985f30c7a1a9c93986d10df61daca2f528ba40a076c0f3827b0c76516ca4286a70a364a2c939545ba90a09eca45945b1af5522e13d852d289d522613d806d00e201cca44948584f635eca4194851aed522631e876b0ae55216022947ea40b481402180470c76368c3f185c8a9031dec3538730a8b71dec380531b8ef61a9c98d52958f620ec2902c27b290235ec94a80ab240a5214a34945b0e620d0437d827b240a09d4a418d76a8b707dc0fc945aa90f109439886af0fdd52160fb81f90d121a2c014529580e635ec49992952555520e6bc827f1b21520613d947f1af54a5694a81471af54a56a2c827b0c7602cc2959294a8ff0bcc9f1547da2f648ba999c6b7266551ee46e830928f5222e351838d111551ee4488260a8f343248b244c389be130aa3bc78505564c22a3ac143008202baa39d19f0add))) (q (q (ReplayFast.packedGroup 6 0x2012adbc4c90ad556d621682fcab1301040564e31ab1238c2ad9c06d0242003c49955b1810a38523ffc6fb22e21b343ff53d78e664f5aad7c6e90ecd56b63008fa0ab570df421955a9917221b2ad3c2c929bd561e224806f2b0e02aaad2c16103dd55d610a95752181561e1229586ab471ccc40155a1800e10caacfc463091d472612391c8ab3b4ea49f987feab370cdc19886d72b3301c48fd48e581aa021c47252b980e24ae2acbc3712b2b05841d8475388da1d4aac9c17f042556460db83e4ab1f060c1e0549988d21f24a4c558d80f64902ac5d20f0be15626715827f1cdd561e02183a8a9f311bca7c50d381de49f410a90c10e661ed40bf80f121a556163e48804ab070cec1458336ab03233c23d552b884e54aaabfd23b03f555f621d950aaaf732d46849579887637a4abbc86f22d91d4e3a9874d29b555d60ce91a0aae71acc1d85571859a537aa6cd4d90be155be3ae812eaadb10a440254618a821d2c3895403a8665184a01556b899214caab4d0b501f20ede1db862f041955360038d4f2a33035462f42578736095a818c64b21790e6e1f8954c84af552481882570735535686d8492a7931fcc3d087d684af048c1fe825706de11ec4688853087637a40758c971e33034c742425788da04641fe847b11a620ac4688853119e22e4225843b1bd2559410b94d3296e542c5698ad115ae30bc3ab92290dd61ed43eb87db0f42095c86b93c9000d095e2fc843b07fa0e1c1b8839929aa0efc1e080f1022e095c0bf90bd03d6189404f8047040207fc3808f191f050e6eaa490312a320e6c8ab548584820eba8decf731e5e0b54743439b9ea611ec4688179290a112c091836f2ace0e6c3f183ac873705e40e295670fc60ebc13d83090736104c14582a11de23d0470a8f7100ba00bc37491bcaacf112caa25485913e112c64f80d30f6205e4a425519aa3240c2ab2c43b1a2234d4ab1c4512ac348ec6f4555f8f6a48a2a8ccf5308920cf43d881792a320ebca3f87f2aab31f8c1825031aa9240c4aae94c122d62344429843b2a1253048b588d10876227c091836b2ac210eca60916b11a2227c1fe844b2ac65564aaf8c80aac7112caaf8c3aaac3112c64f955f81a64f3438a9544aabb048caadc36b1ea552163f983af0e2a5212aa9c371289940c6aa481232aa60ff41b6955b298210ec23988d110a637a48188d34aab7048caa983fd06da11ec468885307fa10ec6f48c5f2a12542c88295598dd643449b38f5caaa7554c7bd555781aa42a2aaad497025d554e22494c1024610ec23c88cf11a2214c6f495552aa608eca84950b185e03e485e8d81076e189415e820103fe03240b083050fc60ebaaaad4c1087611e44688853089207d423790ef2aaa08ecaab81fb02c21ec41d75557887611e446888531bd22b5c11d80c92ab21f8caab555988de5464996952b86fa54aaaabc449060a11bc21683a902de05d4a9555558246554e1b68f52aaa3201c2249382aa9f24f4442554d86f65132aa5c807221955264039156aa8f10ec6f455458f621fcaaa1c7b5294955068968d30aa7f44341b6553d809a1712a9dccc301f230a2a9ccc4101f22f7aa9bc1df042954d62648570aa4b05e41be9524aa6708aca6e55318e8e03baa70c75729c154be1648432876f42d445483b7118920be4178130aa5b01b4057552ba3424302a7dd4fb19a154a62379496aa4f234423c50e3a1c621faa92c19d02bd468608d91a0aa470654a90c64b2a3f11cc85b820aaa3b22e445482552a19546e20c830d077d047622d820c822f047408b411983ee0df486b41138232044aa8cc24502ea0ebaa8bc0f908b6526a9d5d3eb2755545612a8f40aa27500ca88c8a310e5543e0788212aa1b4e4420c8312aa1737a468455099bd23322a83d0b7040d54163d087d8aa071154a329304aa03114c22a8bfea9ff05e41d754fd8e120bfaa7dc0f9186d53e64a08077218153de0c481d0a9eb0af421954f3885a108c21892b0a9e32f540ca8b80a9df10b421183aa8227044c01454ed82de00a26e4c4a31b91437e10a90df037d53ae5dc8d0d030a305aa74c37f0f3d539e1d583ad009e0932a72ca3b147e1a42a71c1d110d721ac46b54e188da5294162811f270e4474892833aa9bf150438954dd86fa00a2a6dc44921ae43bc1bf8690876f0c4c1db8206a9431f1ca50482f905e235aa6cc6390ad5533e19994cf066d535e165833a9da33e5c798827f1e893b0e7628ec304fe3b42958d0ef256210caa6ac371085a0efc129833aa9a711542288c16a9a3012c97254c188a65302a67c07723f55336437847aa9973b1ca64cc55197a33f49f590d0a98f0af418254c584760ad2a61c179080d53062288cb4a97f04ac742511388da444aa5ec37f086552ee0ca8206a97319ec33b87ca911324e444454578946515aa53c449294d52de6f48c5ea96b51948a7493d927a1ce297dc449072e4beaa59c01f037d52c68648236a95f01c4138431588320c52a56c17f078152ae1b58f66a9530304167503198be342466486eb04aa40c49b38fe6a94f0bfc1cb8432a94b11bc40254a38ea61a42a50c7c30d21527e3998766a93b08dc8648262a937192c10654998e8a2012a4bc0f12181525607c8183040d524e2338432a5a3012c9685491832a523e325820aa91b1ccc18a548b899a15c2a44c301060a) (ReplayFast.packedGroup 6 0x3ac74d4dc1900e54c212bc39d2bca095cafd8e1106120e1c99b96091d0a101c14e829105560aa413d8e811d063a446e08dfcac3f30845e1818319f9587622587eeac37202c88652c188be0d349604257873a57ecb0d82571916034cb0e83fd1d0d58761ce8c8b01a638440918e852a960dbab0dc3fb2c330e74b04561788720b626d4cda90761446e235911aac2b15cc26485a0ac2710e416e561181a63ac2b07c44b29ce1fcab06c3ad009e0eaab05c017001a03a2adfc023002a03926e5c0411b9552c609180eb266e56fa35bc6b7008a0ea26e0cdc10d3600c4a585609824603ac99b8e86a993532419d56078d5a1aa41d756058992562a4adc189030630ca343c6870d021f2a461c8c312b5580e36d87caac0308a41138332a947150489646b787521adc12641b38e9e528a0d7c1b3035e00a2affc11f270e1d563aa95fd80f60cc23aac755066d57de3e68f5c9c230e740918e112ab60dacafb95fb82460e74075555b873a048c40380eb2bf53846225955b073a048c1fc880b08c657f42484e0f9c3e384413f8e0eabfb4efc1b455fb873a4cdc74d55f981d657de742933781a6035464b40c181824cdaadfce8509123a6a73dd5bf1cf604940948ea8abeb2e943028cccabe72f0c3028d20a6e31ef49b855f1a16a22a4103831302fe57be12983e0a91b094ca4655ed90fa57a643481d0abcf035c8ca53938ade15c42a09392abc72b4c56b80288d6f0ea435b83aca9270deca4955dd8f9a1d8aa73c3ab0d66539aadcc40d21ed556eaf29157100e556aad1d51105b952160ba9484ab23096c12c872aab0f01d40dc557d82e60eb2909c4632425559606982bf05ad556e091839d2ab546668cc800d232d55461bd9590a643151499055458b0e04caa6dc6e90ed1532e38a87f0a95b116c45495a30631207e40f8092a92b544416b5213901e4efa8c7ce151e820a047b850d782fe07424abc6cb2b710e7690987270e5e1ec41ce812312ae0cf46bd918f08da517c86b94db0732129424f85c8a31f1124162823b067a0bf499683b3084e0dfc8c780e72bd244724abd55108761ec4af29545073a08ec22494ad07de11eca6088cf11a255ec85a88531bd254245698bd115ae525461781f508de4304ae0821512ae06fc2d4863f018600a40bd85670b8e179440254adaaa210ec3d89545073a08ec1688387265a0ebc1b8842706f60584a608479119e234485a88b910a655f40fd94cb01a23ddc797894b0f2a52b410a5551a4261c9c396872f0e2a1ec4af29545073a08ec2248ab117863474692864501aa1604aa88cbd067a35ec86c8cfd2aca57640b083b1084e517ca6d556590da21cc85a88fd0aa618b410b914f18415546af287b11a3a484c3968d250b020354322954517862ab455887270e5e1c541ce823b08925544aec8de902c2102c20683b1084e0dfc1bd869119fa1d4440287b50f8a1b646908189078222ec45f88fb10a2154c097853d28155546909872d2bca349468e858110e6214409780f101f242ac610495592aa234aaa6d4c108e555161ce951984760ff43d894fea78b16847cf513d8c9644f24a6c74b2bb90e76af28123073a253490987150e5a0bcc17b836d2a9a43649e28406a99710ec0ff8de90c4a2f448a78c2ea78b048c12b8c551a4a3474375858101aa3a047468e910b4214b41ee8dfd253f09f47415121a33200348c7494d929a44841ce95e51af64a7a4a6d2130e5a1cbcaf28d7b22420e7422482d1070e048c9e28f63080e0dec23484332b8e0bb479683b11d0a1a8c01b8239110a2534aa294cb2a3155161da92fd247e0f4ca258f571eca3c447ae86bd0baa1e543df54cb9e5a3cfc8b3827d11be384c1f58043259d4f1690987e31ecd484e2249544a2430e74af2825707e231549e292130e5e1cb469286eb22423d72909d5e504ae0e741f892132789532690a8572a78b33f462a8cbd2992532c86880f904e230840d182129fcb4f147e58fe51c794f16af1828105063f02909c2c52bcd479626485f0873b5794aa88d7f21b20e7462a8c4d08a2439e21d847310de52da1cecf532aa2439c6bf90d906860e7439795650dd63dc4890c6fb0d9a48a21ced5511ea635fc86c90e7068611b486b82c5089255943758f711ef611ec46a88510fe63dcc22487af073a484c8f283051e5e3dd47a080c904fa1d7409950e7aaa2085caf2955121ce35fc86c8cfd2b0e2f0c61093c503063c4c0379120a1cf55447a995e504ae31546bf834308da435c69286eb1ee21c0468e858101aa3db4743852d0a520bc49148e1521ce3cbc892827d1e815546af281231ea655441b655b184fe3d02ac3cc552b622f0a3aac75523f60cc29e2d5e5024631545e18cfd2b0e30820d4c1a9278957ae93e80ef0da65352af4c33100464602af3c44905fe0e943f955e59016455aae3c449072e571aaf1ce2704fe38b2af0c461091d577e40188010e965282aeec7512839576e22487af0e5e1fb2aecc0d503f9561e04281831e26561c70a55d7899615c2aeac72529be1a42ae9c7570675533e3ab92290db6533aae8c4dd1cad573e1bd83e0ab9b0fbca7c55cb83923822ae4d3bf18c9571e1758432ab8b021469c55c381ce0bf2ae0c21500ea430276ccf3f1d8e0c447b04e7b9c0639ec0958ed8ab7f380c6ff81271c7156f603781b8ab7745c437d95b98d9a)) (q (ReplayFast.packedGroup 6 0x114cafa8ba529c705a4a71847aac6308540bf941b087e11cc46888d310a621a46f48bd11a624f1e0b49630843310fca9c82192c7d239630f895726450866b289539197a33f41b9815908ae11bc43688b9043221cc428953905820d54692964b1a3908f62c093c682b354e465e8cfd08ae0dcc21f846f03ea0b041688257178608540b484031de236048d48159047a01440218e871e5e3da44728e14aca354e4160835527a55916a52964507cd593e430819aaa73586ca9c55c988c64642a9cc4630582095c405964f2322311c62f9539087e191406a820110e621448ca95c8a32311148c8564f8582111423181f521de202c9f7964d8e4e57aab25c0d523294dbe22b936eac930af417e54f78c0a53da87dd0fb26fd591e34894a10ea22012b22c2530e660c5ab0fcbc32c3e05a478996419de247048d4562f87060f8aaf3c3730721561619e826708ca43d2ab0c0d519d955560bf9386a9eb1cb440a93eea1e34484742412d84ae338421f8de910e6214406a812f025a43c42bd80831a2e1bdc30c84c90a7152c621d9560a7ef16a430993270be143761b990dca7a7119c12b8ce11a4a347421f80d51bd2160443988512aa94cde91d937ea1e315d409780d51a3943ae11282270565280602080e68aab11848784159819201240fd817d10da0564a7a88c48583095c2aa82c1187631d421f8a01191658bc23d4d998c021f6a5dcc7150ec92806223880b140110762fc90d685834f4ca58855504ae048c22082c1188e315499b8bdf08aa11e446788d1216a214cb209409057a189410680f108da201c3ab836f066d0b069e994b10aaa561499b8807083a534c23d88cf11a2235485a8851177211b491487570f6a11044298de904ae33b442994090c561894069844103f622e418483732c8205a41df8d99057a094c61b833b01e204bc096858705812ee6069844110a607ec0b094090c4a534c236825719ae305cb2081690eae42f410582bd177203c40bf833706764fdc14981e8883b11b42208c2119fa349491487570f6a1074b1f4d9988b242d445c88c5041a0efc15e90ea883b116412b8ce106e6034c220886d10e621d445c885111460efc129841d01e2579a20ec33506760af420e82dd1b023664155875b1b25590e429963f9bd23472b1dc8cf11a222e442990e52a155826428963ea78f095c670837310da21cc45c8851025e08660788213043205fc9e38d20ab0b155413393372b0a5824232844104ae58ec6058bb108aa11e446790b524524c143e48cf0ac77034c220847b11a2214ca0481fb0c4a05a45c090bd08aa03c4b2082bd2ba55616a5893370aaa034c22095852c130fdcb04558584ae33846108bc302d207ec43888692b0a57ce3e49228ab0b2f0c69095f32a1f06140e84671834a543a160c0d308821144a1988d110a607ec01788cf11720dccb2090e502ca0efc11082c100b6024c41b8835103a22443388260aad3100c7a954b190164f4aa2ac71528a952b60b48eeea8ab1e843f953d3a21a15529a5c71527dd4cde10b8554a18b43ec0fd4a0188be4f4a2aac2572962155461d8c7517e231b421f845b14024314b218c8aa18b111c1af921e94031554a588bf118da03e464f825718ea10fc99b8c97113b37a42c090a88aab52c42aa889d197a2ffc22a9454913b52c42aa8a01057e095c2208807113a116c9a58ce1218a116c07c82572ad252b42348cd6a697116c07c8441057e4d2cb20873310f62344106862510065024234886d2ad211cc67e489d857e095c6058c212a02590444e4a0182460dac500519988d25612500c1231afa0afc12b80d31d0a466476380f918163084a80963b113b2344a19448d88ba0fcc246455581a6110422394b104ae15546058ca901f20afc4058463295a532c44e93cc8aab2804223880b08c629ac533880310021d442aa555d8f461e9433a4a01a962111c40584631006200439987510e9655749a5845b1401557607c8a0193fa280424954b1a9625574b228c6c86371e8418d56459916114c12b8c75087e590e8b5962f91a2214c6f48c96aabb5574ab7c80723fd4d2e15f964126955576a58825701a655746708cf51952114c15f90ab280650cc07888cf11aa22a4428956f0631557606994b102460dacaae8c41197a3d4c855945529820fdcb178ba4a8ab1104a2a8cc8aabb034ca58812306d6557485580f12c86114c22b8c5519fa0fdc5e1962f9d0a05a4b175643857e1104b20884f11a211cc69295e7abce3472b20c0d310a658ec3159408aabb52c4aae563faa5204baa58d4b12c7d50c69e69511286158fe230844727cd58f643a9408ac771104429889f104607ecb1cc38905ad58de22a9432ac6b57a4438524f8092493ab19c32906d50cb62d685ab0709030619680c0ac5f58bc77756318c0a0742b17c049232d4ebe3da93aeac5b05940b58826ac5706b43e491caac530e0421956278d5a093a18dc22d07210c5e18d8415062d589641690e8abe3116caf85565845e5592ac9d593078150b6a1690e4ac47010c0be549188b25242b0cc85303fd4b5e02992d6a75b065432583c1275a082a86ec47321ba0e42afcc011003202aaad8c30305fe4bc602592f0aab7008400980e6873b56c47b842578246095cb0c83ef073a556c1f6836f2bf15886252849f0b85583e3d8960eabf7012c02483a89c23) (q (ReplayFast.packedGroup 6 0x52fc7094fdb9fb638cc1408ffeabef57dc7b15581a16a5602b35c5a9225a155c2f85669874a172a4aac95508f5599e85a914ea9bb43bca6e8432accb0c44815545184765142755ceab05aa3f22b31c64908aa37dab30c8790419597e22883beacab116ca1c4d419a8223129c8c4572721594e2fe8beea81b192422a940cac9b18e42b95645919a196aad9c6090fb556863239152905f20bc23d559f8c8e175aa59c017296556760d395750d1a1a0c3e5558786a6028c0a4856102a54a7e22d929ea9b715e4a6d486fa8e621bca19540581465012a9fc4950fd61fc48a6841f0ea2200aa9dc467253553ae08790aaa863037438e9430a5c7118c971542d888e118ca75913f0e961d44400953b143e286ca16553ba69656ca971c44525c544d60fa913504214d2e9a58006a9f745343f754eba9d60d742319106a9e318140c295ed260953ae89f87510e9600644cd8997285b118c400844709254f4e230929aa53f42d445c88c5040e0c2c1de495b92b653aa92ac45927a545662318800870b0fcc1fc8384a26b0f6c2195121a53e561a4adc95b29e134f62018f7a880b0f5c20143db87b6594a0adc4512859006600c8f6681873a1470981251d8d0066061827b024654fcb228d3d05c60bc4acf833f088a118c061827b04ae4484202880104f6118c12b913522b2368c219879d070a0044127867704ae1e741c287cb02b616c400c915b8c32479200cc019002209ec09180af1c4a0224a9d8ed6a2b3118c091929f2c9a44fc21985611a9e49546c5812b1a7144d623181f5241251aa890d6451a7a0b8cacf844508c6368c21983cd100134f6acf9645067e111423180c304f6095cb2a8d3d2b3a101489f88010da61d2c89a94fb02464a7c2b091212c9a3b448ac871505ce568289ac463100244fc369844503ea0854a34946b226a1e748ad87ec9a7b118c400959f07ea030c13d96552c8a0cfc2228463247e0f341eb87c7227e08543a58d3d29f73b0ca7d86eb1b2256ce87794d49a7b048cad98561224234f4768843305ce456294fc01f003204828acc123060a4564707812b253e3a023cdd0db0f35567e061827b0246567ca9f565d8ad21584298565b8aba44fa8afd15f0609567eb2284452b3d59664009657883e1fba756cea51bfe0a04756565588c6111c3ff86a90d4e1fb2b29c15b2c9959461fe8241013a0ac2b26c79d070943de1b982bf08ae0c6487b88acac970dcc9d6c4592759591688680c304f6048c1b48f66ac8708bc62a431584aa0c549c8563f84e252bc03d81e8ac77118410a5615a6c64f743f6558f845e3cb2ab4ce87235a3cbaab0c437072554e60bf90e4aa1703c48735509886e10e463a54b785ee0daaa4bc6d90f3550ae3da87d8a7a721f445e93d2a7e30afc21e8822a7a70dccac7511b8106074a878c5410e61439eb0a856e862711741f9848e8583227c411838b05b1030ea9c831318aa030c5ef845521cd030e06194e1058140c6a66937e8627030ca9c82c1062640c419e90f10eae11b416290f504a648a412b843b29a611dc46788b9089a1ed488d8cd71af64fc41df511b8f6a10eca69847711a2214c4a7950aa1e3308467e875708b2095c670843f06e60cf423690f504a63d0c3da83bf2c8622ea818c7572b0928066ed942b0785253e1b984511bb650ac1df43138582030c162833d223508f685b8dda8433113421940c3aa72030c62a8c4104ae311c21f823d296d030e160844d018504b607c903081870864061812d04ae32a460580f91d8e048cab090f0825b04b406195010876253c1898478929f04b406195012a7210ec10c82571af611e446788d1216a214c6f4963f185e55a407c95171d8e081c698817f27ed030e096843b0582095c0618a00847b10ecabb41598e8a5292096d53904ae32f4670843f1a3a37a443690b502b23084b1d80f92a2e3484a4c812d2c95056612b953919c210fc68e8de901aa32f4237894f19fa115c9e9880702b208f469253d384ae3384237843f1a3a37a4439885101aa525c8ca91ff1a49253eab793d2913b05a40be8eee8433086416083552a72095c44e96452a7208641608355087e58eca80964d1bd25424a858c2f01f20dcc23990bd041e233c3128d31216a07fc9bf85a9040e05845e8817f0c2617c42e381eb129e1712b26d501087e48eaa63c22d298d592e67084032c3d591610c82c106aa54e412b9645113b302c6548ce119ea03e421d9561113a33b2b22d53904320b041aa843f2c76540423b963f887e233c46890b510a637a4a848c2f01f2545c103820d1a6205fc31287c923964dfc5e8563b997a34946108d1d01f2035444e55f581f2357aabdc02100360482aa6c4692c8e1d2c40255418e6e1b8c3b34219aa72095c10c8ce108762806654845308f223444298de919d9086616082190187030c21f846f03ea42ac10a817f2a9a55ec468963b0f6a1ef4a52856710a610fc6f49540818710fcafa80c308f60c4e46888532a11030e0d2821301e20fdc21f846f03ea43bc09184532aee37a456b8473119e234446988a9116620ac18995ef1402030c3f996318e4e1cbca5040c38f421f8c3d68391072608b40b080c29403084c078964481871ed43fa94a10fb20b2438985f9060a030c50081eeabdf11bc0fa90ef2c9a1fc2189c41906e257bc18955f588de0854a0d817f2c62) (ReplayFast.packedGroup 6 0xdec1f6845d07c15a8ea39905fa1fe196a82dcabf0afa2b2a4c7c589131d4166712827d1ea1414e2c089469cb3128c2528e589f8f20243304e5b8b1e14c272cc1f50c7d394650380f914dd393e78b8f1a9c97405c7e382d51d4d208e4118e5909c23944727973b1c95393e4118e5909ce394472784d70d0619f424f97271f05396624f8e5109423df2728c82309b613cc27684a12e763e3a727c8230942127c7c984db1f11392e250849f1c96414c27c904e9c97139c270905a9047392c4118e4f055e0ab47fe4e4f9f42393c26e849f1f01393e2508f8c9c9712847c684d70d0619f437f849f1f4213747c04823893e12847258e4f09ae1a0c33e86f9093e128472588231c9e1e04b794e4fa0be13a427f84f520a5392e4118e4b1cb21e047288e4e9cb3127c25096f29ca3128424f8e5b09b6139c728482390463962727c4a1093e5a8a725c67d0d06135c725849f09425a9437c8e669c9719f434184d70942392c26d90589c97127c25084d70d0619f47258e4f09ce1be4728506b894212942f74e5b9c9613cc72d505989e61be472d4e598942127c82c8e4f1cb2136473050598942127c82c84e509e2414282cc4a1093e416426f906aae6b192422c96749b37128424f973521b6366c6c384d92e715cee26b86830cfa1284b9d8f8b2e4e3e4ab9dd73b09be5cf47cf8e250cfa1a0c96a8f66ae7b135c341867d0df21e043c18f58ae77135c341867d093e3e247bf97278f021be2411c8230942127cb9355d189ee5742b93d7271c961384726572789da136c72b482389ea5c9a111c2210446208ab9cd72b1b16436ab9bc5932e654d9606a9364ae6b127c6c190daae671284251810f0ad95cc62a48f84ae5f1924a7589ecae5b1d142b5572b8cbe5ca66d190daae4f128424f84fb09d2413a98ec52d263949161e79244ae4b19dc3408730a44301c4910408d824a0232b91c059025213f40484c5d8ec23172b90c69b0de14e2e3d8938a80731a7401c4f17ae423c5c2e98f90ae4317442e78f20a4ef49dc2e2516f82aa45ba04bc4d9012e4c82632c5750ae1316eb908c650dd2316ab90c6eb0dde34ba490c6d912415c7e308912aae3b079c058528b80de4a2ab8dc515028e59dab8cc065024e19aa256c065246100e601c84acae2f051c05953498d964d228aec03322b95c5641b9713a2065c4634c84f723d148be989922eae1f04dc8cb54978942525ab86c02d02560242256c54b09594cd627b9334ae171ad485f57098d5a0a84179824a8e431d7438282d50e41474624491d0ae0f383c14182811e555c164b097038aae44b2b80c455086e0dcc239929f119d5bfe0b4963503f55bf622996fb88f2103c18c56f988aa19248a456f7830657b48a756f580761a8c11c52f1874a4bc2b79d6f31cbe415c27a9076ade75bcc73584df20c55bce26d84e91ca9534615094d0a8e300c4a3854d185e25342b78c5cd23094b5629692d4a30b1b248c256ef854e355296ac2ad25a95bb63608924add745a426356e99e5e3d0413e8e14adcf00fc11c523ba476429ab72c85304052da631c85c296c75b945b1857716d15b962c2857f1a555b8e2c1858916b95b8622387ecadbf182432d56dd8306116417050bf8c1e42fa9bbc44726ed5b6e2c78662a7170dec1f8938aadb31d94416891cadaf2364a1956d588ee591446b56d38ea215aab68d6ab27015b3e21b8476ad9b202c8a856018c8e17f432b55d9887e07fa8fdc2490496003433b91faaae31914aec43c580be0f12a5dc4592975372e0a08dcaa90b0ff4a424dad807636b2a14c6a9288d509e21f94268e9f1d3cab852bf80764afa957d429255d231e14088c6a39f58048e7524380d2490a081c07502054ade03a92b692bb125c4ae45ad896a16b401456cb88765b0a8e4c6a923915ae62f196b8accb59947f156c988820802b63c017001a03b2ac0d5810cb95b16a398c78ad8748ec10056c19c7209f47f0565581f25952b5fc455260945ae22a916a823b03e408e56bd8a16188ab5dc7810ede15c2b5cc07d09a959d6b3a8658a24b44942f755d58d220b24aea56a39c9e5a8c73356b78c72171ab5ac21706c95ace22587f2ad63152c7aa56afa41a15cab56c65b2d57451423d56a98a963a32b53c2252d4d55f630f853891d3110c474528f88924a3c1d583af045605eca95528f8892046c08a8225048a4684a99957c8b5b16b494756a1810e074aa49c1f5292541ce21d8200a0bf5a8482f84df20e55a9e11482fead4b5a8472796a389ba3962b50c4eb09ee4142b4fc6a90d5a0eaab4ec44b283a1fca7e4cfc91fc609f471d559d88de567410a569b844a089c15b569981a628d2b41d68316015a061129680ad0751cc584559d88de5294a0b90cd2d065672afdd5fb01d95a5e3038d14ad2b3074b49d47317d15a461bd846907c14a3e1be928ead1f116c61f53538d664d4ab46c7c524515a2e3d983aaad1332e46f48b2e873b0e7479756878afe344ab42d4a508de488c10a56838d1e1a143e554ed809253b2b40c227056159fe4299472acfb116c65c551d88a654726abcd571b294df6224937cac5f11a43e1962eacf7114c4375679824e04a46fe567780e60114057567590f2082a170c64905c2082ab39c45521714a861bd92a0ace331e4a098b46acdf05d40b791a0acdb146438154bf885a108c1d84fff9eb2))))) (q (q (q (ReplayFast.packedGroup 6 0xb141a08336932b26544ddc9ed0169265634189950cfa287c37c89bb1586208a4ddca55132a2a6cb9789bb0c12190ca27865714ee24644298acb214d417e2348802a0b703c476c456b8aea15aa82cc9172c01413ea9b95e09ff30fb48984ebd9af610ca6e4c0231b913ad622f833f21e9398e7a78fb706223b52728c1832e6939361af848c95bb0fb49f44acb82c22b8a55fc16103fd2ac642989192dbd2a4e718827d05063fe2537d0591e7929ae8ea843294ab202c52a4a5d80460054ace4a55804644fa4cac593132928c630f8532941b202c89f4a078c12195a4e9c9f328e6274a4f6d3b32e5626560119456931f5b04798497b88ce0852011c74500451a2682f9426881f08bc74f40238d1202d40118575131e17e425084a30c8626542b694eb01e225ec231840f139b202c883497b92f615f4503940d156d26862a385451d2525ee4f9940d1545103e4058357081d1a2601185b58aea4fe2011c0230d12436c21287f080471a242da802312f5266e5189473154525ee72c90db1b2a202405a897b156e28c438e8aa292f725ec9ac8a070e3a274a4bdd35913e51a262da898f0bf21ccc38a8e592e52202405a8a59156e4d6450345b59016008c4c785b527de1a24a43440f8d1219f439893ee8047008c2078f588047103c54980b50046263c2fc87330d0619f425084a306a60d5c1a086fb0ada03c409d93c11c9a196c4cd8a9a881f2a4c05a8023131e1a0c33e840f028e0d4c1ab85610df642ac9e08abf13da16d2207cd7b0b6a263a011c98f2e721d5c4c785f90e6602d4011865b12462364207898512f625d621d916c881f02d42fc865b1246236448c8853081e10ec6f4847908a62972207c0b50bf2196c48c8853122e22a452a89751342103c18c80f101f229aa4d0cde9154525d622d8e5913d1008e399898f134202d42fc80230cb6247441689cd21d225d24e6c80b2b91008e4c789a10eae005401189cd1016039c52e80d51d6a16842948ebd0dd63ac41a88a0c939b118c399898f134217e440589cd03ea16d24e6c0b50c8646444e6865b2c4a24724e6d6551399268653789a11cb2398a4d0c75713420054011856101ce2b7406a90ab1ca239e2537ca93016a263c2fc875714de2ac42c986830cfa1be4565898f1587128424f943b0b692ac632184a1094615b4b9980f1209e281a549d739131d298e7bf96a91f312966b6c865a949b02940a849ed8942127c54945b58946127c25285b70b6a17224d6c4412861266e49188d9122e22a4b7e8a58932b39649c1498fa76602d4411899520b615d49d980b50d0619f4250849f0a6614c437d80a72706263c8b94995a89226542b093b3016a208c250849f0bfa3e7c3fa906b13362b0c9ea8532932b51249d980b51046128400a84a3094a008c855856d132a27cc4f685fd0b2627e44b885ef0fea039c06a8e9a932b1d5c9d980b50c86512485589ad094612842b688230c92116c5268659122e42d410680f90bfa2652526c757215626b422d93b3016a192425084a50be205fcb3a49ada76602d425084a513b217f43048a63135a2ac42f88a4d02fe5cd2a24cd8d21b5265656185931329394672889a0a7ab1a0c33e84a1093e14c405486faa783128424f85930a69263e2be898e847b10dc11e9490a70715d473153598c8641b28b9cadd0afe5cdc4d04abf8c862b2c4f68abf153615f4836c43b2df1413e324845b2cc21952731c4a1003a128c01191730ad52d8e5b1857d2dc53936250849f209e398c26e84eb1c99413e250849f209e5744836514788da51ba74ec455228d39fe40393be9ad759fc48c4d63900e4f0256bc80704e92ac625084a5035a358a549d4491a71287e2cc8a1e8ae7128400e84a300461d142b9956f2a960482540c643128d29ae85589e8947f05a40e84a1f8942128cb9649c3a29e21e4b6f499b8c1217f44e1468d889a1cb43f64275889a4e0a05ac0b5156210ec3468027003a0054011847b11a2214c0ff86452bc502d605a8251901650b205ad4f5133602d4a368a6b2bca2a0421f868d004e005451f82bf04a20ffc1f9817d15260dcc22b8275072622c46b588c484eb127c25287a10b91094633e801504a228fc5358a810d1a1a0c013801d143e09d41178fc11e0209540be83f51525266e05a946d14d65794540868d0d0619f4013801d002a120c244935906be0d8c1ac8a1f049e09d44cd95bf147e08bc0698e7f1d3a05f412a8ad6a6b302d4244942c816b202c05a942c95af4d6454940b5816a51b453595e5150210fc346835f06c60d6450f899b147e2b5cab280d30c8a4f5205ac80b016951b6405845f220e0d2c1a680191335271e396946c8d1b1a344e3816102d22b8c540572788de505aa15c44b07592b8e24f84a50f621722563c7a128551a3657197270d1a5cfc30f8ac6ae7f5d04250849f2e7d5d06341867d014a028c5638a1f0dfe1bbc7b8468dae4e187c0f386830cfa128424f8ac70c261a341fb8a1f0dfe1bbc7c18f8f09be387a571d7272e82079cba183f70c3e2b1c309868d95261a0c250868d093e2b8c3e587bd1c463e1c26f8f90ae875c9c4cd974103ce187c50f86830cfa2b1c37f80890dde387aba0cd7f21b55cfe70a8f6909be3daab9ec3730f7a4eb290fc363243d5cee1fd93e884cb1b1c132572782c25bce24f84a50b8947de8fb932cad4b) (ReplayFast.packedGroup 6 0x3d4c1b584871ef52b2e26b87590dee2b2c7b8425f806e097a12ec2251e5e00dc1138f411afe481450486850cfe1a3c11583b5061211948ce918d07c60974449911904bf08d48b28f730d461fa47bb425d9d96097c12e8f6b0d7e3b049118f710a363852b18c44721dd58be7af962185aa3cb2aefcd7705aa3652ae8c41f07c14816069827b0246004c00d95ed240a273caef8749015626a40428d392c4a28bcae89620ac4b117424190eeac4309ec20447498246089c11483f107ea289c1b2836f145e119422a843708e6233c85a8749067603c41068649221a203451d520584f6048c1138013003608ac112961d2dd24814055561d88ce07d413d812321de120cb5a55ed82460ed47a995e3844e3cfc1128f2d044e459c13d8013003609f470992cf237602bc05592c7258a3c447ad84d703c23d5c7aa80670ba23bbc352895cabbf09ec09182270026006c112839d2dd24b140578f690a5a3db42a39698aba311c4ae8827b0246004c00d80ab2bbe3892ae8c227044a020c04296e907e25742aefc227044a384c707878306dd57560698a08aba3034c4d447238e46200c20f87f0ab931f143fe55bf8e8e2012975c7b125d556161339130a2e70cdc8b98330aaeb005c00680e6a6ef1184ae0963b254a07d422393e1102e4ddc247920114d555960ca87bd08b2433aaa6c45528ca0472a9fc1850bfe0b82a99c10f042554b6235810d042154aeb6b8922a9f705fc103485590aa04c2a79c5ff0cad53b63848800a9bb1f143e08690a94317fc9bd5145a28a195a53bc757137648a217ec649023902d61628a7706820cc487680b505f9521e2b080eea2b320448ac51138eae444aa3ec7152acd510e2e394430b8521ae0ea886b08ed51e685a865ca8e316a48db546f88aa57b4105546d90125872a2bc8010e12200aa24c7510e961a42a1dc3d3295d0be6018827d00ba51e413142eb85d60be421954318d9a1e743485425817a012400a541fa99a5022384c6d30fe21c24249541d82d253340fd4a75838e29d2046c7090daa1a42016c059005a0232a05cf9d1daa04a471153d98a821d2c2b753d58f021c0236bc6d7064a491413941398272465a861d2a10f95005600a90c28b5b00542d653c1802a57529ddc0152d394e8e00a9532a51f00549475393802a59ba9c5c01529b94e0e00a94faa6830054a765339802a54fa96cc0152c6106be00a81aea56f0054b2352b1802a55320d9c0150365253600a894ca55f00549c9473f802a1cfa908c0152ae9473e00a952aa37f0054aef4117802a045a8d0c0152341044e00a81128ea700543a9518d802a4ac28c0c01529e545ee00a94a0a2ef00548e75173802a4602392c0150e49453600a9424a22f005488b5107802a507a87cc015283943d600a93baa1b700549d1506b802a4aba081c0150205396600a92b692a300544a84dc9802a46326d3c0152299245600a8914892700542494691802a1a42014c0150051366e278932098cb1264b764ae385ee5c3a2c5c5490256162a463c05d118e28c2565c6bf2e4104f609e952c956f011c28784b8955704a48bb4aa385164b6254dc29f2e352a2ea3e933a90371b24035934110365c8253ac03100b6024a52ec0710536078a52ad26b22f65c32518c05d28e1287e0a091da93f34fc446849f3852e5c724f6d0f90de127a69318da712592786b75888493b30aa4b8b4143828656224e9c6dd2d7126ee10985ed0ae126de22a843b0c865b0a4cac5a90c1e170a4b8c58922911a0e40a934b086519f621684230751128e05c9210893f08bc16d4333ad623a1205ac0150d664602013c011237d008e00a962f036500762c9853a802b396424f80271232214c4e9849f1cb226544b889ed016a190c01389b70816246442982010192128c22889e108a6276422780230d0619f400e8015058a5614226834106660bf46bd9338932b27b405a8e59093e190c01389b708162464429820101aa27ca013c0271cb2127c4fc899513da4dec05a49b7893e396425189ed016a009c4fc8647132a129632184a18876454a24fc4a313da02d44ca8643281a03c46e44027804e184c252849f094217124cdc45505c1128625284a10be2265401381d91edd26564f680b5004e396425084a50bf226542fe89f90be25bcc86d81d91afd26564f680b50c92128c22a80230942190c4ca8161214e21b442990b51232083432c80f118c926562fc96f2930b17547c6472b843a1a9401f872a8ae7236485244a38946009c2b980a50942127c2c98a3090470434a0c457394aa2a6c41180270c2629545558a551536128c0138573016a287c55b86e91cb227a441185f90046127c252937b0c86245c48c891b216a214c4159491151611a44c2844d271629d4aec81610b921e849ec498594aa266a2b9ca551b362a6a251ca55130a27b405a85730c862adc2c484a31cb227a4324865912325884b7988530f620584aec8a74894717e452a8027130a27b405a8a5d13d215cc55b85890cb624644298643004612842518aa31bd2102ca059438804f009c4dd496b919e35622b5c5892d59009e013896b0ad5009e2fc8027002a5bccb1087b102f925ae4b58a551232214cb5589b7284e29d457181612ae22a8a2b5c0230942128c2b5496b94aa26544c2896b087639644b893831d3a5b7a2b5c56b0cb52b0e2c4865a94ef)) (q (ReplayFast.packedGroup 6 0x3a1a1a1c44d068535ce091955b1ae654a4247825d01ce0c5c6bb8d791d9a2b4a6bcc645088251cc4a388530afe23445568ddb151d35deb508a3b146a28bc2bf90a92a8d35ce091955b091e5a84091955b091e0974abd80e71cf25a746bb80f914a235cc5114d7793ca273c6b9d62510dd123e1148225089a1cb418240e78246004c114822b0042111c2478f3501ce3af4b508d4f086611fc7434ad9844e08947408e831cf23a4474a831104fe282a247c48f15b23af41a2812300260084072844708be43bc342867f044e08946bb8d4f2baa1beca414ad988be0cfc8ce448f88c6202c24744919af2357c1888d96891f111c877812315b255ec009801b2ab64d2c248848f1b6634e41548d732bea272a871c43b24753eae31c85630bdd28a60698a289e73214c48c945a9d9b28d454f8a5b0c8642ba762c643283d2aee21f8de88c2b1854b6d4a7d8b02555caa3431790120c5a50ac43b283926f6374939e934f2a1c22b8a50862f199430e8685279619fc333858f0df229f409180130452006c11580ad134e57b4b4d8a151d8a113419e83170866113c55d89b3296226f255dcecd152e52c455d4ecd810e3892762c68b0cfe1cc412e87f11ac3112c2014a158d1619fc9f083510e61269e11282270246004c00d80ad0d0a19fc37c8e0f144228544d386e9010e387a56cc1f5228929f6091955a89031c0c3fc8481024127f62c49358824310ac113801b004211b43fb8469024227f456c8aad14ce2a3c4cb8e6301f2095c6b08ec514fa0eecb804ad98c923ce43248ad926b2294455982fd216a245ca2d8a9e93fb006c010812113ca280c4b689fd1d9a16247d5847b11ae233432d96df0bf2268c88891ca9e733ce44c04ad98afe162456c4ecd80360084090822713aa280c4b689fd0b123b347a283111f353eae4fe96d113e93ce64ce898b1df75aaca2d4ef585fa03e487147038d0a120420f867f044e08a411283530e060c140a0814527f211bc77986fb1c1d3bce5088a211396286cb618a189ddb077c2034eeb844e08947a68f3904fe3eaa381c46f06a6120438185750b2e051cb578a1113964d6450d470385ee5ac41a987f909021f8c342867f0ae2052c956801300361fdc23486fb0e0602c4203966c8e071a1433f86fb0036029426a8ef30c261c0a73ec227044a3bb477d8e7d1dd53bce0ed81e70be539f677b8e7d1dea48b477956d7887619140ff56c38afa4d62b60c2130d0a006c012814b0ae25b040df80a509a95b06009801b034e132405856b186a6120420f813b026e08a4112830501e2043cb5886432d5e284451089cb2cc65ad62be8a18ad5f1a1411382252d5d5ac63428227044a202450d96af9a7e383a9d0c46d274117ee2fd937aad535aac9bd56a181a6035451a569d94b627bc07c898aab0b0fbcac25699901a47fab3ad6ab2c0159ce11382251c1d59be115822502c2112c1d84f1980260084072897f1e3228a2b10d62f1d265884742566188a2114cb1291e114955956324914eac8f18143de87d8ab8707d4ae1563b887658c2785ce6b1e52071c78556318c92190c23b96cb119e235c06490b5119a083432c80f10aea0532b12c45508a2277255fc625157d4786113822908d6478253cc9bd284e29e2b0ec0d303f557b6342867f044e004c00d8225015a1be415a55c388de43baa4ec0d3283951be2f28622a73f11dc9cf87da9d7b118c75e53378c3628da75ec2290456111c75e52d584f64816342867f0df53a9611382251d4a37fc13e8e9ea3c30434198519d845208ac2228ebca28b1184b184f35888a004c114822500420d64ae14e0fae0e383c7a4827d1e6944462f496ae9ed7028cb404ec988a2114c5254e978c960614a374a378b1e19824e3c43f266d0d0e1a189c6935310e48b6474988ce43ba12ec74904ba28da3a4c123002600841da825d0e920fbc1fb80e513512b2e8a2847a9353089c74182251d0209ec009802502fa39f401d89a9071a3a5c74282ab05523a446fe86bf00ba098c4498897220620ecb8892bb1d1216f474749a9844e3a0c1128e8104f63a1415582a91d2237f434d86bf00ba52724b5ca2702d226a23a4c25d0246089c009801b044a00844b58a09159603947408e832bda09f4b0e8dfd139e1d24055496b84ba25ac51bca371d0d3a2e4068a1a9597004c01080e51d0d0e761138225073a1e0c7bd496b84ba048c342867f044e004c00d8225076a28dc7408e831a9e25acaf1827f04fa58941b78e911bfa4b1c96292d50ef63a2c7448e8d012e3a4a4b5c25d146e353c4b581230d0a19fc347822b141611948c6844714223a141b78e9b283e204c3218a1a946f048c009802101c925ae12e81230026008418480e51a9e3a14b128364862f048c0fa957b1af635fc6d982a91a710976069825c84bf59cc23d425da40a282412e83ef07ee0fcc51389a9145e10dc12f8217139e25ac85a96bf2be628da12fd205141209741f98a2f08d20fbc513843707ee26a41da8a2308a611cc46788d3216a22a4434825f283628dc30290ab042a03c40bf83d72d42074c402812b0e6644448f0831684bf288c09189cf2af603e41048ec7146e52641b5425d82460974511825f08ce273cabd80f91d91097e12e82271e8208947978d7f240a2824091822b076a0f8c1f090ef04be221488c8891125a3b2c7b592231596) (q (ReplayFast.packedGroup 6 0x4d1a445cf650652388c13e803100ea01e47908f9128ba3e942df85bd1dfa3eec0e3874982aa222a05ecf65017a3eb43a4892785563de2463d2911f211d2605e8fad17921434291925f1eca02f47d683291c4609f40188bc90a1a3e442918fa528ba3c8446391871dfa055c02e8d9f232e20d4b8680931d320714945892723361d240df51979eca02f47d683291c462f242868f91118e4a428c3cf65017a3eb41948e2304fa3e9402e922e979302f47d68f650652388c13e88c70d562c54095920b1d3124ae2de8efd1b5a3eea463c6ab09ca13ec7c893071f490ca6036813b055a4b1205ecf6506523a6402680bd026e2f247d98761118e388c036892b09ae4512495c06d1eca04dc026827f0d7e1a6c378892b2522461c7c848c786523a647b28137017a2f247d98761009a09fc01884fd287e24b488c891f05a2465a194c0f11b420ca4711805d09fa04aca3188c6865309fc34d8f6500da04ec023925b1f2201ac8e98fb706524c7499589331ef14cae13f8f9100d61a6c8e98fb71eca02a47bc929d1f7d4c7602391451ec9496e0238f65027601b48c3c50f228b4adc057493d8abe3e4236ecfb70b1b15747ce44a9a5863e1a1d0c29f1ec90c1e2a2875f0d7613bc34c84a90e0a24f446e40f39f0e1a6424b8fa504f61b8426b8d9f0dd61f4c7df8f791f7612241518f3b043a00fc13f8f4f060e3b5436e851524b648549878f9d1e420ed41d08061038a078477e92c312ba055446e88e111ce17f4413885d120a03cc2c646dd8dc212241838ed524f63edc7c38fa509ae3e442989203028e1e1c475932b2206446416888db228a3bf41c39186860f04ec18383230dba0db43c38530a5d704ec965d2b70fa63efc7bc8fbb0f0e1224151836f1e760b4494b52b785523de294ac07500f23c5a945c1cd03963bf4a128f20a44f1aa435387eaa26700cc27a92269113004400681be84df152434f823511121c820fbd42721fe528205ac465058a0cc4137844d016a43d40fb9628816b113423282c51af644cc05a522d8b524792910c43b119e234485a88530cba07240ff494f886e253a7a6c4371e993cd6ae18f34a39f184c97551c9886e540a258c03d0961455632491548e47201c39151bf845650c28dec04325154676307925e9ff311b4adf445d88ba3fe252ec52f14b90a5e14b9220a3030ab498e44ad89c612b28a2c6a52dcd44461c696f4a1d710a48c050d388ae434a160c43d0581437e10f9590a1bb570486f431588ae0c527dec40d1bb53d3622890dc9e6b07d4af54ecd88da533a6d1c453280535de39f93c082b710dc0ad4d7388d24ada6afc46b2bfd2a3e22b951a94db1a9c8e44a4b889a57ba514c22b239d289e23491be9407537440049f5888e118c4fa49fd8b5218448f249f5901653b450649dd88aa5a3a4cec80928ad264610d8d7b1321086e226821a932308a411581b90431167e114822b08c610ca1dcc6850cfe167c1dc497f844e3d441128f3d06223d9c76b835b06c204ec09b813f1c4a3a6c7cf827d00ba518c5048faf05aa1dec7da497d89d613f47c9855d1f3d25961138f510ff23d322cdc22512d6100c8de43b98b361be20dcc46f1ece12040dc8809077121e65388013004a22744d943b9844e3cfc22787f908da3d84528831110f106e67b381b9044e3cfc23684690fee20244ea8a4b1eca299c1dd95808373089c79f8f6712ca113c09084690fee20243fc8f6520b63d8418681b912fa272a0dccd7d044e3cfc00d80250ff611ec467897d13ba0ee41dd88c51e2210dc0dc83fd13b525f623d88cf216a097c103864907762a3a43ccab313ca2ab454f8649041a21e4a2d49678c8a5b2a4b2c225044e09ec90291668ff71a1433f90eb2d02029c37c412181ce12044c0899d02421fecae1844d089625f44b28809132e190c818847b12ce235cb9388cd2c0226424b2d0ab01de58cc7b347fb81ce10ec114822b044a25b422a847911a21fecaad8f3d1d3636946d18433089a112c4bb897d05a60b547da82c10fd23ef23fdc0e7087625b422a847911ae233440489970c92516c4c5412181ce12044c0843b044e113c236846f08d225e4abd897f08f2233c3fd880902411fee2278f511b4a3b5c1858311118a3ee41dc87fb1f7d120622384631016368c87741218ff204821a1c3732ac1086e39696a681cf086c10b80e7043635cc1a18643087612044db82011406214c2c488d1123211e432c96250c8e57cc4fa448181ce35cc06a89ef04b310ec22a864926b211e409390b881cf039c4f2825901aa2a7a12cc0e71ae619241a18ab30b125044517844d0c86196448c88530456089410081fd087e058494a8a70843735cc07383430436096452889e515660c5e321864905fa16244184259843635cc1a1825908a635cc10d831701ce0d0c12c8481296227ba240c1232af608a4115864901f255346af8ec71dae10d4219848106d5096653689fd13a9086e6b9812301ce0d0c11380130436008432195c3215610d4226844b01e20dac072825d1e7e3a1451480d30196288c5218965145e289c22b825b04b216248a4923b2c5a443c32392ca9ae70c5c0738aad08f623444298aad2a8e2b4a1a1c0e70246004c114822b044a00846b9834301ca5a846a78e85069235dc2258d9788da10ca6bcc22704524e826bbc12300260084072825d0802) (ReplayFast.packedGroup 6 0x256018805300da3eb42df8fa50d56014497f84b91f22147c7ce80951e9e09f4a2e86c91e4224a476a807517910256029806d1f5a16fc7d28f7900620a6441f8f2103963d9489b80bd012901b602985c11f7601b405bc7d31f4901b62df80539ef23d940368fad00a601e635e83d31f21014e03c8f6500da3eb477e8d9f016e3d3c14881c91c4602fc0178f3b00a61ae49808aa326064b441268f9100ee01ec74c82e309d63b5479086d7024a071c6db40bf80f202dc7a78f6505220724711806d1f5a1a6c141850f233e3edc12780bf0a1614747c88f9d00be474a127c06d1f5a01e47b282910392388c1418efd049e131442f40bf9eca02dc7a7829100f20724711850f233e3edc0368fad050602fc74c924b1f661d6c77e9721098a24b2287c06d1f5a0a0c77e807900fe01ec7c88f2109d629d441b84c5a232143a0e4c0470a4a079c97940bf817e249c7dd40bf9eca02dc7a7829100f201b47d68efd1b5a221442e80bf049e388c02381c8849f135c14884eb1f2248f490a8961240e3c8205fcefd1b5a223441d821d016e3d3c7b2888b1c4629d49a68fbf1e4207142449234816f01b47d68efd043e02dc79d827f049e222c711805d017e013474c89271f7636b4442888d10765c349198f9d1daa4a4449e40bf843e02dc79d806d1f5a09fc127888b1c4601e44958e99098a01740368fad04fe3bf403c8dad110a223441d970d1f3a147405f88c69257087c05b8f3b00da3eb413f824f1116388c02e869b00f23d9477e89271f7636b4442888d2232224441d892d04c228c4378830902461d647df8489296e3ecc3b08f9d0cbe4cfa493c5bd00f1222e77e803b00f23d9402385250b7a0aa492981e7238a02c450f8a171f763b5479080571d3236b405c916e849f02dc79d80791eca01b47d6824f1c46011c15481c8849f01b47d6827f04a6017427584fd1f223e742ae888b110a22441278260911724ac03c450f9b5a13162de8fba817f01e47b28d9f1ab63ecc26282d105aa3a6490581450cee582c05f85dd09a913160368fad04fe3bf401d8253123e221444882610aba093e2af8e62816f02dc26b912a8393135c0f380b12e2e01cc7ce84e31f2102de03c806d1f5a02dc1408e230a4a44aa05bcf6500a61ae414e824d1b3e093c97d847f28fe3ecc9688e9926663eec03c806d1f5a3bf405b8e230a4a476c0f3971706b631747ce40b78d2e3efc05b934d107624bc378875b0ff23eda05bc1c5038e101c1e88f2080f33d940368fad1f4a3de403c806d1f5a3d940e48f911ef20f4c7d280b71c463bf40178da10d360a0c2628f4f00ba4aec95f8837106a05fc88c889103d608dc1318387076a100c2448fbe898b01b47d680b71c460a0c34d8f6503923e447bc83d31dfa3e940e684ff005e48f403f82911e4207ac8cf8b8725fa016c7db850906463e74a05893087a71afc35d8f4f1f6e01fc148919e83933de40368fad1dfa3e9405b8e231eca072403ccf3b00a64ccc03c41c980be1af425d81cd09fe00bc6d0869b0506024c41b88351f7e44648b48489046e131448183871e2e4afc7a7829107a6100205bcfa51eca01b47d68efd008e222c79d869b124e143c7c886bd1ef23efc1549145091223ac47788f32232218444c81c9016e3c840ed9235080e3d3c1da827f1d9502de01d821d02aa01a42e8922524860ed405b8407080202941c3823905a203340728e9883933e944458f3b124e143c7c88f6500da3eb47bc82a9228a23bc43088eb10b23efc2448efd0076011c9748f211e2e17d40aa80690392489468a8c5902da09fc4a7514580da3eb435e80471eca240c79092e9259e148409d8aab9f3a12b476a450f9f4a01b47d680470a1e1f4c7dd86b50971249e0238f6500da3eb426b84e709f23e447ce8073028e4512445c06d1f5a3e947bc82a300f31f4c7dd406d9eca01b403c888b124e2aac93893109b6f4bd47db4aab8d564c1a494c4e51555222ea3b8f7880f301e49378e22854336dc3558527125101e67d2806d1dfa00bc0e68079124e025676a86ab012a1e1496d851f269247f474c8fb71f2213a497b40959daa020c7ce940b09f602547c891fd0f063efa04ac059011e20d48b4904b25ea3d3c8ee8fb680f33bf47d281cd005e01b476a8059010601e4790807d00f63e447a784e9124e0a84a05809485431aac96d851f26923a6497b8fb680f33bf47d281cd005e01b4041817f03d6249c0418fa500f23cec05e8f4f010209f4367850d170e4c7c27d8f9c817b3b5402c80830da201fc98f8f911e2e502c274921680f300340418fa51daa534474c812525fe02042fa8f170da22be498f814a80db3bf405e800d00ea01b403c80771e42388c7c88f4f038e00bc4458f3b1eca0a849729627232e3e9494a84e923c645d48c251978542148c147d2751f7d02f605e8f3b051e3e94291912a851f367c05e8f3b23363e441478f4f00a63bf48cb8e23005e07342748f6505424b94b13931323c7534474c805d1b3e023c7bc812302564bec97c8f9ca337014c97f519786523d9205ecefd017a3d3c8c3d1371ec902f67b283291c4609f48c38f910a1a15a42af8fb71f3a02f409b8e9904de3ecc493931aa30f3d941948e230076367c5e48f9d230e465c27493291f49465e13e91e2a30f07347bc94771f492f263648f650652388c13e80bd09ca)))) (q (q (ReplayFast.packedGroup 6 0x1cc06f8fbb01d31f8c7df40df80da3e1c01e8fad0fa635d47d28efd1ef20aa40f140ab80da3e1c04bd2e111d501067b292b700d63d940368f87007a3eb40208f9d028e48c401f827f0d7e23ac47988f122322264497891f269e498c16883090eb20da2020cf6500da3e1c01f803d1f5a09fc34c881b162a050409d8e991daa49748eb84ac807b00f47a780ab1e76025c0208e2300da3e1c96188dd22d2037c28d809481bf3d9406f828e817f4aa47db40ab815602fc77e40ab8082388c07480ab1f3903a60208e2301be4bb47c88097007a3d3c0368f87209623ac88184ab0a8a151c7d996ef1d31025e04b80df8082093a04bc4d7054101060368f871ef2010427a84f11f4a3e74a3b8f6480833de401e8f4f00da3e1c04b804101be3bf40748f3b0d5a0a949518f6481d30174352827d1515037e02080971ef200f47a793251e763d9415580e901be1dac7d940e985561aa495140df84fa01b47c386a500ba00cc7dd91eb22664a5c47381c503960b541908f211d3208dc0ab8049070e05f2020cf651f6e01047d9870500da3e1c34e803d1e9e1b0c04b8f7900ba00cc10f84971b42037c9928f3b04fa03a47dd91eb22664a5c46e88e703962244492832104c2098c3cb8237061e04a69f888bb219d03a601e8f4f1ef2037c9928f3b04fa01047d9806d1f0e1a7402e83a705564d140e2840909124fba06fc03d1e9e025c0368f8700823ecc34e8efd267623748b4805d151609f479d94d11d3200cc0e688e7107a023c0928ed50256037c7ce4041812e17e47bc803d1e9e01b4020827d1e763d9499296692e11010604b8f79007a3d3c02e806d1f0e010479d93251dfa2a2c3508fbb074a5c247b24041807a3d3c7db86c3012e3de402e806d1f0e00cc6cf86a51eca2a2c155877b1dfa01047ce80e91d3245fc76a855f240204fc7c8945d1e42076409482d125be4592094c07506d20dbc184832709060984219889723aa23c4b7840e98ef60bdc024930b028a0da409c845f29ae03a2020c097007a3d3c02e806d1f0e1a945458efd1eca1dec7bc82ab0d8600cc52a930d1d323b5417b8137008251ec1b440979ef200f47a7805d00da3e1c0198fa502523cec13e8f65055651dc7ce8a551d3204d47db930d1daa04dc0f693071f2235b404b83091f661dec17b836883db01b47c386a50d4e3ecc6cd85450eba1c140e4c8e112721c7a09acfa51ef200f47a781291e763d94a3b8f9d055601b47c3876b0ee63ecc3808d9b0a2e231c46e41299ef23e9435682a5260e3e447b28f79264a3bf415286ad007a3d3c02e806d1f0e5344a3b8e991f3a04ac9518fb7209619ac475875d22063ecc7df92870fc63eea02bd10300ad037e2af8095a0963e4202bc06d095101060368f87007a3d3c7b2805d006629546cd8e991f66012490c8ae31f6e4c3476a403d807a0a547b2403d9ef204a47b28785007a3cec06f80411c46015c77e883f0a1e50a479088e31f76055442d8dc2807b3d9401e80411c4644dca688ed5024a3a6201ec12901be0104711806d1f0e015c77e803d1eca44dc3c28ed500b204d441b9103012a3de209ac785262a023a094c0411f3a04d40948f78826b461ca0541298082388c41f8f2100b601b47c384f101be015c77e803d011e20dc88192871f7604a474c92f125863cea094c06d24b23e1a06fc0411c46015c77e81c71ef220fc790404180da3e1c02b8efd007a367c97380711e7650dc18480411d32461c76a80b901563e742a381271eca49ec7db812901be0b547d986fd09ae146c2518f908253151c3528843108224ec470872124d63ecc26b86fc815746047b2404180da3e1c6cf92e71e761a9403894370da2566423283b500ae3bf402081c9025244dc8a1832b026a45dc963927f01563e4426b852f033e3e94790806903d90726296947482533b540208071286e1b44acc846500ae3e7409481c91f22146c6e5928320d50726790806100da3e1c6cf92e71e761a943689599076a01c402b8efd097613640f68fa50a5e27cc0e480b083db3c5c4ae41c980ae3bf436881ed039214bc8e18fba825301040368f871b3e4b9c79d86a50da2566403880571dfa4d447c884d90252449a0e4c06d1f0e1364943812991ba45a47b29203017b49ec7db40578da2089c02b85cd017a388c52e80712b32010c9398fa5286e119478b81d7237a4d5408190c0817b07240368f87017a3e7427880830da2367c7bc8f65226e3b54a05812904e60f3c1e483dd1f660ca47db8fbf23a20b9494e40bd80ae0a8429485131f4a02f478b40579ef24c9479d8057098a388c2968296898b01b47c3803f107e3c8402d850f11ce20f426293091f4a13d40e5808f02463d947df84892452432a287c095098b1e047df409580da3e1c98494291f4a47ac7dd405780da3e1c7bc93251e763e7404a943725fa015c0388f911c46137c26088eb22063d946cd8fb30d4e1deca23409580da3e1c7bc93251e761a9401f883f1e420254711829709ae146c7c88069259a130204acf79264a3cec04a8f9d1eca04a6094806d1f0e13c41928fb706520f747d943298a8a4c843ae927885430a3c7b24095a30e3b52036c05300da3eb404a8e230a4e13147b2832905425c5c0f08f78898b01b47d68095049f388c1568f64812b014c0368fad012a072679d80bfa64a3de205ec83f1ef1) (ReplayFast.packedGroup 6 0x3cf47d7827f1ea101b6010805906b6004c076807700da3a6a03bc05906b60d3c03b8a2301ba296a03bc06d01e6016411382251ea23cf44bf827f1f721dcc7d7406d80da03cc06f80590b320d8c1ad8361069e089c11287750efa1e0c09a814115b23bac7688ec3027204fc0a280770622152479582d514690516511886f14b504fe229845513a904e651780dd153d04d63c1967301e504ae34586850cfe1a3c55694e515a659ec533406d80b254ec94d80f301be16641b0822500da0504b6087330eea1dcc4b28f3d04fe3eba079c80700b20d841a787450255037e02c835b06c20d3c112813701e6037c504812b1e7a3a6c3b682d51f6904ae505897f1f7103ce0798059021e03c41b1835b06c20d3c06f8a0913962774a1988cf216a08343248e8a81e701641b1836101be2842074ca931c623f141408fd881bf016409d806d844e089403640bf844e08a423695d2817b42940c19506816f1924aa640ab88924a8204ac58f234d024e31096da80ff163c2b740799b2a167a03bc227044a3cdc7a58ed304fe0c447d487731f610166073805902420d241af835512f226044bb845310de262a02fc8d30bf257a202cc05901ce25cc114822b0242017c223847f0d05017e09093cb00bd01b6707878314dd01a6235821880bf039c4c0812101ce265c321843b08f6234442982010192123c4bb9473131501660738973073a048202bd2d31a85012e88b911e80834854892403d82aa018440c403980c202e4410400f9ef200f47d6806d1f0e003c27b8e2309de3e742798fa509ae079c4ec8f64801f3de401e804100da00e402585351f3a3d947c38e230066003c7d6807901260164496892f220620ec6b2915d24ba02447d98e990b02015ca0540598072388c01e804100da012c29a8f65012601e47ce8f87001e3eb4931875f1f6e5c5401e804100da00e402585351f0e388c019800f012215a4a05404b8072388c0368f87007a3eb4b8a80391c46003c020803d1f5a01b47c3804b0a22157c26484cd1f4a3b5402c922b266a3bf40e281cb24a23c82025c06d1f0e00e4711803d1f5a3e4402f92312e2623aa01ccf65001e01b47c3803d1f5a1a6401c8fb300963e743b0854513da00f47d686bf0d7602f47a7404b801e010401e8fad00da3e1c295814725963e9201cc4131e7600e47db927b1e9e02ac01e8fad008203a47dd87d31f4a146404a403980da3e1c2098f3b001e00f47d686990d7627a401e8fad00da3e1c2098f3b001e01043af8f9d0a5614547d28f9125d63b5404b9202801f010401e8fad00da00e47d9804b1f6e003c71180690ebe3d947ce852b01e5003e03b8f4f04f600f47d68d9f05063d947bc800f1e7501a601c8fb300ee3d3c020827b007a3eb40368f8700e201fc79d8f651ef203cc28c852b03ce3e447ce89351d3249acb8c88dd1daa45a41919231287601a4790407f807204aa03bc03d1f5a0a0413f8e2301be3cea025c03d1f5a3d940258f4f050209fc71184131e75012e7b2827b007a3eb46cf8f79001e49ec79d82831c4500e67b2827b008201b47c3803d1f5a1a6401c8f4f050209fc7118f3b1ef203cc02281e70a3214ac4998f911f3a3b543b08545095a5c644758e9922060bc48d684b107463bf201cc04100da3e1c01e8fad00723cec1418e2301e649ec2958fb7060e3e7201ccf7904f601b47c3803d1f5a1a646cf8077233e3edc3ad87052606012c74c80390a96072203bc27b00da3e1c6cf8017001a01dc03f8ed51f223de498080b705e20b8c74c86d7017e00e205bd301049209341cb86770cf20c7413982cf2489003e35982f328fe092c007800d073e0e5c13b831d0d020b3c922827080af01b47c3803d1f5a2b8c02492671df901060208e2300da3e1c01e8fad2e260104711803d1f5a01b47c388eb127e3d9402b827b05020a0c37586e51ef23d3c79d80b71b3e4bf49878309064a0bbc1cf8fb727ba1cec3828fb280af3d9444988370082388c0368f87007a3eb434c80571f4a0f143e98f911f763de47df83d30912024c99a8a8b038a072c77e8f21074e48f42018f4f076a098a049c05d00b63d3c91e8f2080af20dc0368f870082388c0198fbf00ae0714049805d00b6017c7a78f2113a63e4205bc4c31f2101e601e80791f59015e496883700da3e1c01e8fad0d32015c37886bd0d763e4405b8fb680af20dc01e8fad1b3e1b8c02b8f91016e3edc3af8f9d0cbe4cbc31140b780da3e1c0208e23006600f47d685691daa5c8c2c6405791d601b47c380410986388a020cf6500823d3c149927b1ef220147a183cf295d010601e8fad00823cec022805704f63de41518fbb026a3e4403980b103ce02da09ac06d1f0e010479d803d1f5a015c7b284131f6604d474c803911ba45a413d80451ef24ba479086bf12063e948ed9253028e2aaa09ac0411e7600f47d68f7905463eec7b28a1f016d015e0208f3b00ae04ae7d980df88263d9202bc0411e7600f47d686bf00da3e1c34c80570de224b488180391d32037c7c883a12cee05047b240df80da3e1c01e8fad0d7e1a64949805780823cec022803d1f5a01b47c387611eca3e7414f8a9b028e3e440578057220600e474c82f12c15015e03588eb2461010601e8fad0d7e01b47c3827f00823e4402b892d24c6037c7d987610eb61b7206fc03d1f5a09fc7b280411f22)) (q (ReplayFast.packedGroup 6 0x4c9c9429780264e0a147c01326810a0e009933884ef004ca4b426180264b620d7c013035d09760098d72849f004c95841b3802606ca126c0131299092e00992ae8457004c39f422980264842113c013144d045e0098116844b004c8d041138026044a10dc01322f507b600994d48373004c392417d802645320acc013222d04fe00991068277004c87c4139802643d209ac01321b5040e00981028243004c72c40e780262542072c0131b4d01b600989148053004c249402580261a42010c0130051006e03391e68027006c012802100260ed4af1801b024204e4012827b0d0a34fc112867f0dfe135c902876f0f02048c796813f1eb23d7c7b0852706523d52009c0210902004c012827b080d008600d8f528027006c7a98139004a09ec09086851a7e039c112801b045242c40098021026a039433f86ff027e149c7af8e8500da0cccb508b22826b089400d80250d0a19fc073827b02421bfc0528229027234fc85892050f02004c01080ed02a5048600d8025044e08948b340e78276009413d801b044e089407392051fca26440908481145e02945598a71045e2a5c3768fca81cf039c09d8139102a260409a801b044a0564012813b02722054538821b145e08bc78082271f8209ec0738759038a1a1433f801300423f947138d3f0f021bfc02e802f1f9a263c26b808f107224142c580ed1d4905660f0813e827704ec09fc0250036089c1128f2d1e7e09f4709413b88e2009413d801b08020ed4af18135804a09ec00d86850cfe089c11280a50dfe459a01dc03b0e9101de3ca894a80db006c1129620804b006c75e8159027e01b409d843b08f22344429801b1322004c012807702fa3bbc4b5886f026901de00d843b1ece2644ab387e300ee59bc91d415980da07b400d8d7b037243bc22588788277006c0098021132203b4125801b1af626440098025044a06e4877844b1ece3a140be87e72c5e25ac777406d827601b40ac822b0242092e40981388457006c113822501460ad41dc815282b3006c4c88013004203b20a3c0f91cf101b60a381c50276006c0368aad13ca05641fb83fd150e29c4b9e8aa70c26039c4c88981145e028c112801b0276089c15a8f2d1e7e384c7ad823304620174303934526ae2a5c7aa8f570dee47d20acc01b1ed6039c4c0406d828e04fc09d801b0d161a1433f868f02b2264403694e482b3006c4c88159024207b6403813882b310ec00d80a32c62273c43789ee828f051c0ac41e38876076632181c98bfa56820acd4eb0241051e342868f2e4e43343e58158828303c4107413f8276050400d813f028e1144b308f18828f006c75e81c9150e11640a389e483933b244d3413f80363af412e813f130207246bc8a5108b653ac4f241c980363af412e8981002600943fd83f707de26cc44e8a70827f006c12e8013004a11540e4813f12da35e43fd83f707de268c0be94ad13b50726229801b00260094ae190cd028e26ac225817d295a29220a3c01b26da35e409041418036264209dc13b01ce25ca09dc481142204ec00d91e11416114c21d899114120afca198f671afa233c46888c510a60504321880914350506112801b13223cb47b38a09045608040ff962f02c20e243f387e30762283a09dc01b02763af4508413b939610ec09c8809100e286c51086432d6a5be209cc01b1ecd04ae304915281e73f0c0798ff704fa39b2079c28304fe38ba06fd14f216e429205fc6412e6902c6215880280f326847444077947601b64378ad280b30374a8994728037006c240807700da016403c938529d6016405883531de502c6345867f0e621fc203cc01b00da089479e848100ee0164345867f0026008420f844d25361cc40768fb51d3603cc16a8347146a04e42a4812b0b2e3e7a00dc07700da016406f801b06ba0d5c24380f300f1006e03b806d00b202c440480bf003603c4087812b027227bc54f8a350c9258dc09f90b88037016405f880900da01dc058801b0026008407694eb029615d4095813913de4d6454f41398c8204e421d813f027615f4b7c886f139d04ee4378a42827304e455940bf822202fa09cca2f135a2942058c059045208ac05840df80b21a2c33f822904561cc41ab80b18e060d4c10c81f510123bca00dc07700da0164345867f028e120400d87310e060d4c94d93f91de5006e02c81410276051c1148225003610949559453060a355c6a795df1469006e02c806d045208ac00d87030431006e24080590276051c33f80b121de1fe49568571156e006cab381388037120402c813b028e01dc03680df00363bca09cc0590282051c34282270026009405382a9055a028c0be8e7d0b8a4934b5c83e70b3502c602c8141090204ec0a3807700da19fc1138013004a08ac20f844b0fca02c407980a70552028c25c817d02721fd41f1859b1de104e6009802502fa4ab42e440f39442286438e8a08816312040368059027602fc1b382a91ee501de240805901e6050403b813903b101de0368077016203ca0a2ca6313425cc2058c059027609ec0a281c8803715c434280130036198c28c80b1271a13520ecc05901e604ec13d806d039302fc1b3414580b21c0c114822b043104e61148225084a457a079c06d01e504d653c8ad281e7089c11292d51c1d037e02c821725361c0c1b3407784f601b41138225240a) (q (ReplayFast.packedGroup 6 0x11a4113825d049e143c393842b0d7228f22d7c64501ba1154b65450f8fe6108ca6f442b812a1f9c3868ad5226a1204087899887070254557805f15c22a443de845106e64eb4182c9ff29d61a644cc41ed812a1eb43d88a7f0f520c841828ae900be2b840f68a6924524fec3da87e30e9e09745488373275a085c4ff4305812a017c57088072ade1ff411389ff0f6a592c54841ed812a0ca455787b114fe1eb43d483210876017c570849722da233c46988b9105607b440287b50fb21f5c2fc86050c021b8437589c5158a287405483051522086c1fb854107061f8c4014383a14616e481b875b20690c1604a87ad0f520c843d88a7f03da20143da8329155e017c57083b52aca43943e589ff02fe1b640fa82132afa14dc2ad913883db025402f8ae108de11a44ff95651521017e04a86a103da201c4058ae9155e10ec02f94a51e8620148cc850f14d2107c214842b152245b446888d510a620b48968ad52cf65b5c4b38a3d02c203241c187a10fc61ec41828a7f045a3d321c1c0950fe65adc38a861129b62b1202fc05f0f5a017c3d4832080bf1ccc04a81ed10162abc21d86a100be1b7437685af0f3e0e0c54886851bb51b7604a805f03da202c55786a10dba10ec04a916d0fe6234438a872f113e28f456a80dd27991bb604a805f03da1ccc4058aaf087606cc534868522d91b962d794e88d0b2354416809503da201c57486a10fe61c5434246dda45229a2342c5a9012a1a143b1405f812a07b44058aaf089a28f402f86b993fe115435c405f812a112c53f81ed10162abc35085a90d0605fc0db81a715222714a2184512d9e05a402f45b18e5e0c820f6c6a1100210ac20f87fd092e12642d487ef0fe218fc3d687a9011a16c490640b1900602c420f81ed0c7e1c2c3f846d78e7a1c8a350c0950f922a441948aaf08a21a84345844d147a1ae64378ad48d4302543e48a9106522abc22885a90f8a2b544378a3d0d3b113434d80e5063a1cbc3f9469b8a821c9c8514699a9622b52341d4a50b521a0c10946918f923fe2347c17d04211a2e3fa830e8be3134c2f846858dd22b1430891b68d0715a42fb468188ee277caf9850e8927124c896467fa9d6264a249c611092519ae23787c92aa119a624e849b0c922402301c65b11ea246a2eec807277e1d1420f87232b920a5a2ecc6470b3d16d623082288a27127424c85128b6316f482b459f893a126c32b859f122e104431b45ad892e127424d8dd51201167e24e849b22a6105c480459b9f7a0f022c6c5670a8b45f4112452f812a095c23fd4eb13310f0e0bf91d8874709541e1409588fe151404a89b503bb18749d9409588fe15142978aa9012a2a6424b84990c060e8c4f391d90a4e53ac4c180871f1a3df470c804703b90e8e297847f0a8a2aa432580951532180c1d1890d11064c1422d8a530b17202488645459022199c33291412cb6156424b84991efa361c8bc45358aae16da297c60f2765146607c9194899b23fc43b9472895b125c24c84ac88ff11ec23f852f131a14642668adb0b0e1ba424b849911aa23dc28085f92765133623f880d23fe16544f884cd0cd114be23f852f29d627c2297c4cd276514b64ab86f88a4f42ac2b496848a3f20248ab451ba9d6267a28cc09508fe2af2266c5f908fe187430789bf099a2b3a289c195292244bc2ec447fa7664f2c23f450f88a611544eb447fa7f215d423f8645092e126c2878a95026a291406e854f11fe21dc839450f88fe191430788090a1e18744e4450f95ca1ef4228818906c6455c54144ab863a46ca23fc47f2766143c28985b50955144e2fc8095099a183c560450f88fe4ecc2fc857909561334404864508aa271c307915714f5133632583a3225e5afa255c48108fe4ecc266864b0932143c4b489c1095620242cb90710bc217742b187fc8a1f185c4c9850390124e12266c80908fe10ec3228455093a126c6d288c92a4d13168558809290e4fe2258c1a727ed11fe240847f012a15e44f594eb130d11fe21d8645092e126c258841f089e20243f8847f08f112c69d985f90c8a025424b84990936202418384b11006113426288f911fe153c06e8a330a0625f428044c58876236443b94731bb628aa258d3b3026a12c44e884c3a99a51ca258c4691012200c40086d309324fe410a88291f2512b66c28d8923ea364a23fc8d10e2a11fa255c42b084a0c1a254c46d060d0f4e0db83d289470aac154853a890316042404493892e12642648543272a414425a817c891f13242f894d92b1616bc2d8876f2cba08ac25b82248903125c24d95470c8a4d9205ac341016911fe47d854c882751cc51c43dd8c965afc302887d12120e8a1e9c7c922750f3e18e85c70d6a508a0a5c0a502950f2605281ee878b05840f543b9902219921d3c469060d0e8e24e8499030a1762192c3d5064a20121d0c7f506750e7e30496ac873b0deca154397a1fe2aea1c4c45727b50d8e9bf95a9219d051621b81692afd01e60a28078812f01ac26d809723bd0cce3bc894486571d142cc835b0e5a1e32025c5892821004e009804a816b004c05a4329802627d2193c01314050c8e0099424811b004c04643218026512218ec01329b90c3e0098708860f004c4ce40238026008a177c01312410056009801485cb004c2d642e3802635da151c01327750a86009879a853f) (ReplayFast.packedGroup 6 0x91c1d5405786522d5c22a8b2510de2d92029c24926c6015a00ec57d16c900261d8822d2c2d00166b5945a8007000c8558009003a00142fe841706522aa4001811f14c255e45674009800611bca0b8003000a17e41e985a9003a181c3048329136a26bc4dc89bf08a246dc26494b10f8225a408785930ae21fd40464005800655bc0048adb000655bc004801d000a017c3238ae50876014c54a841b1bb62b2446b85772c89017e001801d0c86195c48c88532a8e146a004c005003a002402f8413159d017e004801d0c86125c24d857d0cb6246442988fb0a9a1c540028327003a190c3f9844d0bb2017a004c095003a0024208857d08362af2208c01d073e0012004c5cd000a0074208857d0cb6248c46c90a50012014c4d744178cfe000a208c003137e5c9c567400580060ca400e80050c8e10aa002c00306520074321849d0936240420b80052ade2ad2002c01d0c86127424d89010822195c48c88530402245c48383290932025454c80050b5a37d42858de4800b0ca404a8a99092e0014337849908fe37646e385230a4a14746ee8d451bae1f3437593311bc61fd46ef447f8652025454c8759092e11fc6e6850923ea379c6f5875f0f9a37b43fa8df088ff0ca400e8497093a126428585171b9e1f34acf8dd30bc22aa220bc3270652125c24c8def1bf637846e888070a162ad404a8a98864f0074321849d064e195c24d89010822248c46c841708f2000cab7801d0c8612741938657122e241c1948499156a1eb43d4809506422a64a52841b0f6a567c554432780060ca400e8647064e10ae554956f156a025454c841b800607d424943278f42000c3d687a9064252943da895480a7506c0014009ae4e000e029801d064e000c2fe89f680070c9c029832913ce00740018609214a2694b1589de8007014c19489e7003a234442990a7119e22e419385f90876190c00480050006127424c849b0c12181c2d489a513d658ac8db84c913e2277c3da93951bd211440bf896f078243942c980a5083605b431b88590c9e20dc0478e56864f014c215832713ed10ae029832913ce0074209c6430bb10c9e029801d064e12644f8857d0aee28144f5880709923e4a193c0530652279c21d801d0cb6248c46c90a50d0109f62b98922812b007424b84990dd2160c3018500811b125c24c84c9064212cc82b4053803a190c04686691b1e0254046801d0c8619a46d288070822192432b891910a607fc0b08497093212b46c28d890b7a17846ce87cd00a5023604a85a90bf209f41f3942f064e1fbc3d4808d0ffa5724058408d861e02342f743e78b521fac3f887ad064f107c21283270e1e200a13ec3e708aa025413e85f928ca007432486431d3a19642ba809508aa16a432e820d02fe03c489d87f50f8211dc468885303fe05842e387ad04950f9e2fc801d0c12181c1948807153226d455a83e70afa2a821f3c095065258ac544801d0c865cd40bf922c87bb43ac19d427d803a10ec21f8609101626d48e78a72824f201c1414095803a190c093827d0cd2025424b84991b1e3614b5e8d8884fb007430485fd1381049e00e86490c860ca413e8aa90876115423b96cb0b3e233c46888d70c0e42d442988cd1582083432c812713262b3c02f80a528b658c41ad8ae484fb0ca400e86490c8617f42898669082e104413e9153151109f6194801d0bfa190c33484170822580449188d91232214c0ff81610932127448b89072b3e1ed4170817f123a23dc85a847704fa260ca8b922914a509f61cd87b5003a125c24c83dd07ee284c1f3827d15321bbc2808577154109f624b84990c3e02946da8dd91b9a351c13e82810a1a4b5c6d743e789320f9c30f8dd924524bf21f3c49912c236221eec7b507ce0f741e4c61f07910f7624c89611b7d07b607287ea80bf104c567401d812a00743d081ed155e017c4ff827729d62ba44cc848115a9017e04a801d0f4207b4557805f15c211541ee830515210f762348095003a1e840f68aaf08aa2b544378a3d089a1fcc130872f100a4acc190438388aa54820f6c44710161fba00ec09506522abc0f6827715d2007453f8383012a112c22a845308a227fc5348a91292648a49c382cb06f60f5cb0681ae870702540f6827715d2007453f8329155e10ec02f8ae107062a441cd89c507ba181423b825713fe234c4cc88691056043c3ee82130dd605fc50e81d107de05841ce4383812a017c57083050a5e27fa182c43b2a4509de4039657277d007604a8329155e07b421d805f15c20e0c3ab8a6922da233c46888d3117222cc415801d15221ef4ab290e506861f644ff817f02c217e430081f50426172c56284b50b19007604a8329155e1d5c53484530e9607b402f8ae1060a10ec8b688d31056233c85a8453012a540c3259517138a547c4cc801d0ba61f7437486eb158a287430f83f7207d007604a87d90fae17e430086e10dd62b1450e80a90b260fdc00e853920823714259856304ed0e0e04a8329155e07b421d805f15c2125c24e849908fe0e0c2158469100a1ed42dc89ff08aa540c3258477138a233c46989071056175c3eb86010dd62b1450e84b307ee40e22dcc09506520e0c5578ad508d20254240929b133111fe04a8329155e017c570850f15221ef41b993ad13fe2b54240847e8a1f11a43e188048857025455783870706)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ec05b442f82b600744038ad71912034c708415b82b60b6e16d801c8753227c21b8453057e58e49f842db9a4211ec46888532a8e34c2119c71b04660b6a178c231046617620adc70f003a056c1788d230c861d3ca708c9d215a114408f94191a1d0bc6387801d05e20ea412c842f0f2e1cac616442f8c8610ec2c4868520e621cc429885111a204bc23c80f108a2084c0d28c7f0e56341a1d4c01d05e2056c12c94e1185a0c96a669546862f5aac32c42f1803a162432182f11912034ca0a941110e618b447e8d1b0e3a154a178c15b003a16242268643003a538460f86490cb2245c48c891d216a214c4288d1b29c2307c3ab82c508da03546f48abb2ae204bc099840b19be0584078873f2226447419d842f0c7a36cc17894c9064a0ea20adc01d0926007418b815b098b333cabc8d3282b70c5c387815b003a13143cb854d286623444299414898b190c2628c95215e331a0adc317003a1c3c0ad866f8a9a4d64a588c2c82b711340e28643098a2b34663843b08a648ec23c88d111aa234c46b8853105a20ac46690731586032c06885f90c0e1c84693878f19d605942a7866f105e03c4a0c821302b6341a337cec10cdd1316a588a7d0ce213122a7c6eb273651543eb415b82fe056a18bc01d0e7632ec691801d0e1e0c5c68d801d0c8611340e280d50ef6196ca2d85f90c0e18b468a878f19be2aec439887110a223f4416882b025e04cc2a785530dce1c8407b93450e2a1bac9e4478f82f25494ab387b10e5e1c9c2e585c7096a16ac1128321004a593436c94a48ef7007406a960912391cfe2368433041a03c4914875707b20cea387c01d0e1e1cfc5ea8d2104ae33c464d875f887a527239fc77b003a1e3c3af873e8f2f09645f7478f8ef6007438790ab01e21e3c2c48ec519391e3e1cf8a8117291cae21c85890c82035c38e878f28b618b42a988ff11b2229c395478f88722464491889f11b21cae395841528651dee00e8d230b121c3c6448bc11562505239dcc8901a62a04a94873a8e57035c38e82dc8e1f00743bd870f1a4230cc22a872a8e1f1dec387801d0ebe00741cf825916fd1c3e3bd8c1f0c92190c00e8d230b122f043878659122e246485a8853229e509c67d8cdf21b218246bd8d8b1b1a0cf4311852b2b8a314a3bdc2170e1d1dd6a2f876f8e5e1c9c01247498f420934aa187d88e1f0074387874917aa34846668257186633c42a6876b81f2271c312825e8e93007418b87490ebf16243a7c25918691d2600e873f062f348c65d8317183d1cfe1cf935916fd1cf64ad8f128e7732ec77a8c1e8e1f00743878d21199a114c395d4b11a611c9622683ef06f64cb4a9787af0f560972391d1a91de11c863da87d1293e5292387c01d215603c4249870f073e2e8cabc8bce8e1f2f0468d86090e130354a0746e78dce1c643b447038e6a1c5c3b246a1858a1a821ecc3d90f3a580a098c1310ed24e6c76086e90cdd1bf621f82008de343fcaa3455581d61a1474d4351888a0d442aa46ed89d613fc7c644c588a6131236ec637077d1ae600e80eb0d0a3ac2350c7571d9a3ad22ecc59f0bb11a667a093671ee119feb74867f231d1a1606a80d319291a06324883105f919fe35695ba8b37166c10387b510fe42d43fe88af119e1cccb7d459b88aa060c103887d216a22f4467859a817b115405e403d9172564a001c003007900e600180388ceb000c395466f8006207a334c0032ab9193e001962c8c6f000c86f400b8006002a301c003104d178600188188bb3000c46545b9800619d22d6c0031249167e00188248b1b000c40e454d88aa114c5fe452f81aa1422292c6e90fb501e603c8a628a474504952856127bd146e04395448a2f0abc059451388d220349df450d9f12197c7c0450b86d63d62284c0f9025e213442790b511f64dd408e44c588a232ca256c6f70f1d1276a4095cd2989126e08c90d9037d12661b99390892f52f486144938b1215fc69944818b120e7a12cc259136d11fe30496dc885711bc0fa8447141a202ca3580c1241249f220dd3eb04e201ec944441788c627321e9c44d060d015e92a914e803b015c58584c500ae2c2c237832916ae0074312862d03ea2dac21d956f16da0f4c59294e1166a114c871847902c2233c46888d710a622cc47d88cd20e603245b2857d0cb617e452584111682105c38a87e30a9a129c2e54417889a1fcc3d087ad0f52104c1b883732a5e09745a644138c5e2314a6383908823189431687b12ace172c38a936087a7015c585832916ae55bc5b68b65064f21bc38e80dd28e61054a8896128013112c38a87e30011007602b8b0b003a13145b5409588c2111c40b9377209e0ee2046c45322910076046880b16ae10ec4038b6d0c86015c5858095164a538459a8453003a452204ac08d100e2db40028b64811b015c5858a4b00ae2c2c592832916ae2d94b3d8005166a54c45b6405780ae1134046864916d64e740368809074e1fc45b68b57169a1c545b290a511aa20b4a6d933716bd02360468b57012a20244038b6b16da00749ac4095811a2d5c21d845500ae11345b28095273a0e9c3f88b6d169a1c5406f847915f2235441694db16be188451b409596d62d940468b57012a5b0c5b6409584ea015a046c05708c6202c0369191162e2dac5b294f516da516c2be891d105a44fc39990e880bf) (ReplayFast.packedGroup 6 0x12ec264910b19ee3b6437483530a0a022c625479b976a1e6c3d9869b0e1d1e6e0bf800f24820eec8858ed91e820d4c203473996f25b7c48c88530e721e6c34a48258aba0bd23cdc7510e961e3e126873b0dca1e6a39dc7f52bb60c7239cc91910a62de434a891b105624644298b79089a182439c87fd100a109c214873b06a608ec87090b101921f8caca81fc8e77303c13884072a2a2f6a39cc7b50f8a1f043ec876f0f425aca34ad37f180517d60a88f9b25723d122efc0dd163d123e247941b00c9142ea39937f18e106e60dc956f29d6506c855850b00ca521a0dcc46f253606e22c8c6092da9130639d849388961ebc3f643658e3a1d92197c3530ece1bac5c242b382761fb211bc4c90b2620a20abd1b30f82209207fc4c90b32043c19796bb0a61030e0618065113a1d148d995c90f8234f41c38f9f0b221d147dc87591ece124c1b28785092a3ed413d8faf004a1c1435d869504861ce479e893f223208d411b8e9b0062582cac48e24818722741b58f6700cb0acc2ef88790bbe0acc463889d01d620bc032852b0a4217d4ade8157284501962ba84c909ae173406186431eae3b1c7428e1300ca130405c88ed11e6212441e80ff24661e3c13d817f080e2152417c89d11920acc26488c7105e15c441485e50ea2093400788cb2bed177e40390ab03ea232415988c7113a11bca7c80eb044a238444682250056476426484d70bbe255c46e80a10086238eb0386fa91bb3ffc46e827b0cfd177e0fa84c90a621794a5285670bbd238601584c909ae101c13d80a111ba22347ff48dd9e7e3d5c8f88e1291971d2c90c82a28567201c15948c98806231c7a942b396c619342d088c71eb1011615982b9008a02b2463c89d100e0daa457d3610b91229e36785ee913b0ca40dc43a5ab8e0e943f6488d8ab644b213fcf4704fe3cca445c1a122b5220e16494fc90ff11148c982fe90f344844fe485584e217d429585291fb5213e2d485c4818f08440d8868f0a86031a426c37f0edd210e29c85330d5645c2420c4c9105d20fe2d4943d107e02b22e0d2570b821fca41fc06f00e64e522fac4c90bea4794418c7f52c9912a611d84a8905f15c490787f50bed20a62b8856d0fea48323cbc2b90f2e0ac2112c215036208920e0c1c11c29209eaba958884e3442c9f593a904e24fccac648258dae0c7401287410ff920861b981690725207e22683e70fde1c9c072881d8ea257223d5c7ab1f5d206e077927d0f820c8217eccbf05fa308a40cc5a11b15204e399950a8a6314c402385388ea71c9c3978753063a3d0a3d9c7c10f8a1e6e3b79566899f11442298b2c85c716a43d895670e4e1cbc2e185c7063a4d7c2f786e5099d075e2d485ef00fa44ea0dcc1d70f3611243a288071cfe57248cc81b90ffa109c3e082e3048e1ecc1d894c307551feea588cc08f37075c3cd87b12ace1c9c397831d1e861b940d9479b83ae19343cd87b12ace1c9c39791cf063a1b943b785a90f3e0c8426885ef0bee184489085a104951f9e36785f48f5713747c947978d5a1be2034c2c500d1075e56b81d6896307d4258473b900e1c3a247d41b1a790cbe2c884c9091e05f408a91cc83af17342d4873b0e1e184c3cb84d7099246dc8f281ad1f260cbc475910303ae1eaa3f2c4b50a6d1eae3e087c5063a1dbc24a41d789ae1a4c2598f8923d2449c71281d71dfd1e5e32687968e7716a4326869b0e76184c8e585ef035613443ce91b716c616846c5912c8f3b15042a180e502b2171a39dc69b0f3e1e742fc873a8f3f11348cc874b0ea21b0607287f325661dba34dc44d0b521f043e287f50ede1a6c360479d8b5217cc2f7944309a21eb43d480e506421a6a3cdc44d0b5207d4855863f0a82159ca5287c10f8a1dbc360c0e50fe50cbe260904b097e01947a886c11dae0cbc7dc479796c64f123c7c6490cb25cd448b9479168d1e2696b94888ef70b146cb474f88aa5b3a39fc6491bed1cee32684031ede18442d08b631ed91c863a9917686ab058486b821283730d543a291b32b921f040dc82e30de61e22387d1511a791ae68a186708d0b16242bf8d1e8cfb55540e8467186f60faa337c8550cb5188620383ae818f06d40be8dc9018d133e26780248b0b1614b4345d9886e376a2cfc92311b25b3a0d0c1ab034115364ab8d3e8343068401043c5878a0e3a247c591091d14be30887008a370ca403f450784aa1bac34c44c585ce559a254c67d27320eba217c23b21c20c043f194ee85b7202c03f40b78c12296203fc0b7279601fa098c4cb2da501fe05b858b00fd03462c086e90c16536c043851b0197152c283407f80fe0074262801d00fe02dc2178acd198e114c21d880905b611e422688cf11a223543f890b510a621444168715149630b407c954d074e081c3128d07031641cc05e80cb01a22f3c09885750b0e3f1c3108d26885f02dc404842f00fe1534a58801c885f292c16dc36b0d7101fe16d801d1a46346c2c080b7085e322406b871d0c8a51cc4a3887301e223f441685530a7a1d94a6d873300fd10be22684a880ff01fc68a42db803a348c68d8581016e32ec16d8c1f0c8a26b42978c890e2a11349d342db9a4632ec05b8d1b1012292c4d68c88816f02dc16d43438b3e225a0adc161068502de217815b2a960074ab780b689273e7c3bf8f66816f19bc2bf8c2d198e)) (q (ReplayFast.packedGroup 6 0x38c12387208f1f19045034773aa96004a39dc4091ef51ce6af980128c2320b49cd4463822217d220bc917123242d4429914f0c210f6e009834b082d0e169de8012865f044405a421588c608540d892a503ea111c405841727d2283440080c10f821f1421983db070a0cbc1b4471f888e487a387d47301ba568a362d2d326ba1712357c5770afe2c82062d12d29460312350c607178d1a769bf8ca48d1f1824b6f940f1232296407888fb0e66154c29e90e68d03164cb0246738c0e18245bd466d8aee15f43048bcc8c2351cc64145dd8e2a536a2e0d47317e5158640592e280270ca4009453190161dbca8296e0898315f42bf8afc897f30c42c18c24894301442e0448f867e1a82182c459060910d6321922082af201c0ab43cf887e2082195c80706550cce3538332861f227428d423788ca5612115c33f11d106e623790d282fb1154a8f412b9376529207fc6430ca9004e2608012816f1ea43d681b8802702dc0be801300ca0c3c07f82250c1208ac61886490c8610ec095422b8b06519c61240ff802602dca758b6280cb2f1c2c18bd28027130426484d702fa02dc2e68013113a0dac7b38f5700ca0ed43e491991eca1d2c36284bf11d623bc49b89130f7e19cc33687930f2a09747b186a90d5e3d747af87610e3d004e07f822b0c1216a430891b70f9236347d3912d294608dc2a18012844b114c22a8bfa81ff02dc2ba822b044a03fc247941b00ca455a112c46f29d622741b581f5215603aca0d822500ca53e44708f7a845705f4187822b16fa2e84229843b08f210d4467422baade05f405b8bd30b1253ac57b417d898205f41e78641016e15f42bb830f05c608ac61586090c921282115c17d079e190405b857d0afe0c3c304822b113a2c3c5948439235508ae18780b70afa05f411582e388a61154600422b879e0c3c304817d0c8202dc2be857504560b8c60040c5818a0b3a171c641138e59ec6068bf30c220b8a0bed56f0a6103fe304861101fe05f2298c0b70afa15fc18794eb113a2ce4b3d8b28886b42d42ee865c879f02dc2ba830f0aee15fc2be8641079e130457e8ba717062f342298531086a2eea298c7c922a215842fc9470886b13243248ba708a608ac2fc85a913fa17bc0bf87b50cba547cadc887c845719242b09153086a08aa1e7d56f016e15f42bf94eb15f90cbe40386d7065d01d621c812a802713244fe861100ea004c1e785ee82fb1324087856d0a8654d4b02817d0a621dcc817422ba8720b84078817f045517760bf89fc865f112c09d87ee861f02dc2ee830f197215f465f430f861e02dc197868122a20cbc3478c231a3e33fc32486090aee453c0c18d1910fa132443481d102c216a41f386110b8e17bc3f487c50d1602c2347c32f0b0615f4689860922ae184420190428d0315d43408c231a3e116c30485770c82158468c46818aea160c2be8c1d1a26116c30486430ac30b84a1c817f01e22102197cbbf0afa2f12187d56f016e11bc2ba8685065e49f41878d1f16b615dc68c810f0992084440d856d0bca489c2a185310d1d0c3e8a880ef24fa1a14187846f0afa2d54304810f04221d2c2f290431ac23cd2197c6850ac2347c5ad8577065e34622b0c6850b0615f46898b55065f043c3088236861f2efc2be956f178908ae26485f5241e0c3c2fb41b98456092a05bc0b703720cbc1cf845508f6192446788d7216a2334105865b02fe181c4fe8bc6865f02dc0dc864120d906e605b81b9065e0e7c5be432f816e06e4197839f16e50d9649188d913510cbe05b81b9065e0d92260c7450dae201c3fe95c90f820c7409f84c086cb0e7cb3d8b70865f02dc0dc839f089a11ec46b88cd0cb617e43038b7b0b5246dc3e2868b0d39030e5df914f19f102fe42d800a816f06e405f889d016e2fe45978c690c92504205bc1b9017e2274061919929321ccc1b580b7065e2d5486385611eb10cbe32486410cb21a0448e8b1f16b620b41b240b796f230746118be90e3a02da05fc1b9017e32e45cf8bf90c82192432c8917216a453c65691512332201c3998609197e0cbc634871d14b10cbe32486410cb2245c85a914f0a0a32b205fc1b9017e526419786490e721c3c68f8c8d0c8235ac32c470f8e7206e405f832f0c92116c8cc87330f924544387873b2dbe245c48e90b5105a082c106876702fe03c437488251082344a39dc64908b61ccc320945b0e7e245c48e80f1216a20b4105836502fe209442095af19091ce605f85058f921e7a197d1990e6652643e48b79183a308cb6f891d105a0d943cf8be8817f17740dc832f0a0a1ce468f8cff017e2f1239cc6490e1e1ce439996df122e247485a882d229e31e41b28cf8817f060c05f47398c92116cb6f8917123a42d4416820d229e03c463c8cf90bea1c74a6d8cf68e1f192422d8bbf17221904a2d871d0e7e2474078882d06ca1da439985f50dd22ef22fac5932a69141660e8c23135a2fa2197c1b9065e18943208bbf183a270c67c432f8e72192432c8917216a0cbc67f914f17890cbe39c845b0c92196448b90b504162474416891910a61cfc282832f229e1d443a5937f0f1e334a197c73301e22ed4197874b0bea1fd439d870e8beb1ccc0bf800f104a0eec2fa45058e72116c3248659122e42d4105817f123a23dc48c88530e7e03c43cd914f0c124dfc66987b32482) (q (ReplayFast.packedGroup 6 0x1a260bf9532866319043238657123620ac43489171172101c2988189066230fc22b94f72c8e17ae9b881610f421d0a198c1d303a2020c0b083308a6333fc2988c4a891f182423784491a4615f4b6f86bd1236314c434823b021e084c0bf81d103a60584041849d0f62559c4ab847f909a0ec219fd56f0187004c9de81bd0892190419f848f0c8e17fc06186572dba062448b891b17f222e443484570f6211fca7b93710476565a247c6410bd615f4691433f837a190419f80c30312201c791447f880e3c4a19fc64119f611fc60f422b84560fe424743319fb6255c471407b858e004c194807a818732b40208c0e80f719040fb86890186191c2ff82c508da0d0432b891910a60cfcb6e869503ea0434109833100f6491c10c41f780fe07dc59e40c38d12030c32086470bfe195c48c8853067e062448d882b10d21844a7c846f0806074c041942719c615f43de86bd2b66310c37083530571030e32086470bfe195c48c8853067e246c415880701861a3219fd42719a50b1e163833e8a6315f435e426b86f611a41f7826a858f1ec43b99566848f559c17995671af60baa0d7c23b0892524c163846906f607d4a978247048a086c0d794a50d72084a135d32d02761f1c1359130879b4c641309566867f14c43208013067e1d5432385ff0cae246442987950c8217fc32386571232214c48b90b5016a03c408682090d290cfe2988445067e35ec3bd90f3079a48a23aad3bd003914c600985310f261d523cad37f16791e4e2ff86410c8e195c48d882b0f261e843d687a90fb21ed41274793889a1fcc3b9c72f0e4e1d9613092b304b91d5600e93d30d13337c30486890afa0cac69145318c821d5429886118c8e17fc32b891b10d224644298695008218440b48ca28a63190432385ff0cae246c41584690a611d563aa878f0c92307c909879318691d5632089191236214c415875508d21824298c80b044e200433d86770f6a14c23aad37f19bd1af648d882b123a20b437590e927ae56ca350c2cb0e711a46a39885312321e3a211c42d08460eb2339c2bf001114ae95685c68a5351cc58f45119f4e3e7c31185110a3a14ac29484d71f263e247128faf0d7a021493497108bcb06242f2466da8fa4e6a2aac01d05b60c3c2aa46118bfe543a2f6c611123917ae60f8e5119f513062c68846886b57f424d40c38f42591a04dc10d0eaa54b203ac10b01360532032c10b0981010622d953e8027190c03a832901862efc032889d172610e457b80130c9a1dcc5e985892df20102032c64301861dcc032807506522efc009843b2df22df40869285176e429446b88cd0cb61d5c23186a0873f1154a5a40c380ea030c1cf8013070a085c321889d16122fb485684512be6304a1cfc3290186227403a801316aa321c321940910a6246410b85eb18390e1621d86430c92115421a915282574dfc66e40c78b06344a061c01300ea0ca43b980c3021a031c1c2847b11ae23340868757025615d4b6f438583ea182432185a90c7e0e1442989190cb615d453b4385990e11049bf81ff19ba05843d89567073e1722063c013018e030e3b9801300ea0ca4af9838501863074609843b08a2164429bc79b097d030e19480750c92030c32185ea8187245c49190b511b2030cb1b85368bd71924503404180822df2032c07500261e6c03245e5810a074a29bcbed229e31f20d8d37f180d031e235810d042206d40d89285058a0d0409c80c7089a44546af44b7a85e0f9a050c4230fe101069c395f324521d5c08f812b21ce06c40da85ed0bca17ac2d085410a86008418e80a100820ce4952836e814312dc05086f50a6d14f6358910880eb004c10b8074873f1ac4878407580ea0e7c1948b79002614f444e8aeb16e21cacaa58b828a7b01d43b9839f17060ca45bc8013277a2dc421c866d2be648a43ab846316ee1ed45bd84511379130604d8150814f029c204439f80ea1dcc29e84c1113a19243208659073e586c009453d80ea1dcc1948673070a14f2347cf43275e0cd229ec6410c92196448c88530a7a00149ac8b908ce7004c2bb857d0f362f3229ed47317310f6e0b5816500710e7e48c885328e62bb412c8b9080eb0f6c00980750a7a0ca4aa5857f113a1904326867301ae0e7c38e868e873f0e7c6114673873e2fa229ec07507b6004c1948b072a962c3c20bc57d073d01d61ed889d0c82004c32480750afe196448b90b5229e0ca43b984170ce61904324857f0cb224744168851123223ec326853c8ce715fcaf9839f18f1105e32086490afe1964af9841680eb0f6c44e864100261e542be876500ea2274320869108fe19ca3b2c57d0c92227432092c10eca281a3cac6490c82196448b90b5229e0f6c44e8013065257cc33940758c922ca403a8b5a8ce719245a384550ce51d96b6684168a7b035c38e8553025e1d9429e88128e7311948c1407588aa01d2339cb1d00ea2d1a336c79b0ce517060848020886b10ec21a8d5887b71dcc1ed8013070a1ce433687950b82214c46887931846429460c45c18b8215f408887570cb617d433947959232248c42988d908f65a4a336c6410c921e5432b86590cda1e6e3ab84628f2b192448b8919124642d442988d9229e45acb6247938afa5b7a3a9c92311b22464429864122d6142a390c46d068204646bd846d06820b143a992ef2162) (ReplayFast.packedGroup 6 0x1d42a38f5927360d4c5c440758a222f445ec8bc308aa21bc5cb843b08f2234442996d70c8a41cc06488d5105a536c5e58593014e058446790b52ace11343f180750a160bcc1bd83b080eb164c03a814f1eaa03c4083820702fe0b92053cbb1014e0d4c2048f730fc60bcc7bb838d1e5d029e0a980a71ea5042608487570b26522a288c06d0a2115ce2db86648a2314442b98bc517322f4c2c5967b174d15ce2c58573177e2e7c4d68b908ae7162c2b98b931012140c57b836b01d658422b9c58b064e2e2cabc850315d9155632290728aa3210cadb454d8ec615248744531845a579a28fc44d0e5e1aa43f94511901204d428f8d3c89371bac2a68f5c88fb035406e8aec888b03548ca847d1575091e23790ab0ace43720d8c185025711149bf4041893601041238013036204ac03d851123b22224a59846f2b824e8c855801500fe17fc323844b2942246c4918869105623648528b55282617946438c5104761d241d8449b836211bc095807b0a2257048ec801300fe17fc32381f50082091c67c8b4b08765284a09892318fa236424d916d196114a631388328a2353ac0d8450b85e60d4c31041b18256091c03d80130362142c2ff864329425b7449185731839142e67c8385182504aeaf2804182560102256c4510949127621b939f0fb21d84160449388d22014a4683ea86ab5afcb3e930486371ea43d6825c848f01ec00982470636190c28586470bfe528424e891910a6190c24984ad0896524c1bd8355190e11040ff81612ace1ec438695730e610d5625684931a3e246c415886906f6112c0fa8469035e1c9462886eb0d7a1f742c487a116aa043c1aa83b08927201c36b80ef24fa1d0409fc7c3043604fc249450b895a112ca4982bd06f6346c23d88d110a6227cab387b122ae429c0b08009076206bc64a44ad8896524c4058a0d07da49f438887c7043604ec24986b329dd0c6e123812b80f6004c1948643095a191c18d891910a6127409544ad8c86346c67589c7284e05a4304845310e2331c434867c848f010456e846900f6004c32181b10c8e1274a508919113e214c321837b08963074a9f8415081607fc0b095670f621c541d8822d048e0b64643404180f6004c321804103620c6c48b8919216a214c9bf84ac8363346c1c28c2c8083190c03d80131016142c18d891910a606c4020910d0d39142e6168649289e33aa257c213029a05fc88d44ad99ba5afc0d8449d8c122b2a175d5670f621c341d582eb2251123e22c87bd227912364348a3e88ff4434655444582d258d221ad4731909105e2018f12875b08bc740431b8c8e53ca173c4390afa5be2068c3ef2b9d01ee03d82e700260344b5594a081a30344ab784c306350cc62be833100090c6e20b8c9c81a30e141d68bef10a61824b3d89190cb62ff42be954b01a10b9e03d801305ce19042ff864715950b9e320841708e201fc9de8ad7089a4a9c66780d10876114c08796cb08ee16444e382130192234c2ba8cf302fe21a4ab387b103a2074c0b08083029a0d4c17382f32926188217fc2ff06361fca19fc3791295058e22996ce81a30e1461a407b81a201ec304857f215603c438440f7888a06bc1f692b481a301ec2bf81230c82082432385ff0caa2464429832901a210d4b4940d180f6048c1948641041217fc2bf86470caa24644298917117210d406892290d2a37a4ab3840b081a09849b88c0e81a301ec19480130c8215fc0918209067e10d46118bf90bfe191c32a891d105a1b9c47b885101a2278c48c88fb10a61a5406a95712ace503c0b381630e2a03dc07a86030aa2239c25744358c8201ec2bf8123041217fc32386551232214c0fb953e867f19342ff8759100e1442104c0130aa907de2058de880f701ec00981f7086a082419f86410c8e17fc32b891910a651cc32086470bfe195c48d8869123223ec4298917120e1ec48ab9567100e1c54646857d08fe5b140c494f70f7a05842ed86310b4622ba23fd157100e3234ab387b1089611bc1bd94930e1a1cc435983ab07de1af461c4209886a07dc03d8641002611fc32385ff0cae245c48c90b510a65a4c294953f00820824a48844f081603c4b629157100e51cc1bd844b18d207fc100816101921ec4ab3839d07620fbc96993530d6630e42e581490e6235248f6447f983e32243248690886b57940fb43ada8e62fba19fd4eb00390b1e088833e83ef004c163832903ed0b1ea7582c686631c749ba40c188de57048ec90ab03ea111c50693e9018229aa163c07b0c82004c19482c70662191c2ff86571232214c285433f868e099c19c4331983e348c324875328b50b1e3268641100e0b1c2ff86111f4e1d1c1a786230e76167425642c7983e19243a9878e81870d74246407b858e01ecaf284490c82004c061807f168e17fcb6e8b0703ea11bc85591d92b8252cc44493a3002a1ec4ab383b12b8e0eb2061c33f018611bc224864100261824198834106a653e420384350c8e195c48b891b0a6222e4434882b031211fc61f84572c8e17ac0e8447f86a6074c041867e886b348c629857d0d7a5b7a198c0c308de07d40098331058a043421a82128663004c304833f018611bc224864129f2123c3238657123621a4198823b0d12074c0e8808302c212744ab868d110604ec23f937c8d1b11bc4ab94a5111e1a1ca5c91bf0761)))) (q (q (ReplayFast.packedGroup 6 0x9542a687b5050a1ccc11686b90ff9096e6238cd70802141a0f5c43b08f2234442988cf216a131a0bac175073632a20bad4eb02ea0e6c605417588a610ec23c88d110a65b5c0b085550192234c41588cf216a05d4234843b06a6028c1fb847911a2214c2aa96d701920584ac3815303d220142c983df0f8e1e5a000c38729d610ec2d894d30002100423a88d110a607ac1138ccd1ef607c6b6b81610d1907aea7585b129a610ec0008475119e22e40f58bdf182e0dcc12a9391077a1ed43de817f239630ca0f5d4eb0b62534c21d800108ea2344429896701963decb6b81612c7e3d043468d0d04aa3182000d4eb0b62534c1a980a30002089c6668967019205240a98d7b11190006a7594d3087611348b688cf11a2235485a82c310a622cc41684c7182e000461986130b52056c38a87270e5e536c18e91b71851056e22687f305061e840ad868c80030dcc4fd843b22da234c41588d11166233c45c80a306a609ec09187bd21ca597c0bf825304b60f142f587db0cd217e4300883d03e207ac614800102e2019409c853e878b1b8437482b5185208b430f83c4898f028c1a9827b0246259c0658e132dae0324ac3814902a63d8407885750e6e081c887805b272e45d426345b1a9d616c433e8bff1882115437596cf11a620ac2f2467da9d610ec8b688d3105619f45ef86a38dd6179623485e48cfb10ec8b688d31056234442988cf216a114c4b396d7019205840bac46902ea316c2f2c5e50cf916c6a75843b0caa2ffc22a89670a0a036c2d8465587ee0d4c21d916d11a620ac23486550cfb20143a8874b0d81195680282610fea1794800875b200512a630c84c92ad614e442186ab0cf9064612a86eb11aa226c1438285006220b446788b90746547407d8190847309540ca87bd074622fc46088b9113622044a98285050e52ec3ed87d7006203f430086a30472221c047428f889a0d4c05183fd0caa12a4a40842f28a229b436880e1051e0c6e37c80658b26019214bc469089a0c6c40187510e960a5a18dc31b0ea21d2c3fa86c1889a1b0218dc469089a201413087f32b4e0c6a308c611193e53ac2d78c368df7028c1a381488c231bec10b80750c8a0c9c5f884552d9618445f846ffa55a1e742b746fba9d61bec5f889ad17fd1bee03a86fb064e31b237dc9ad0c221642344d47d29b5184622a843b08f2234442996d702c2234c41588d5105a233c85a80c902ea32442bc94db0dd21c543b382830e661bec34486108df711a4b15880519361ed46cc4175814a052c30f80f129f607aa0b7c58d288900860b7817500410ede85a83b68297164c0a546e582fe569235ec43f089a576410081610192171c3f190ec8d73201421384292ab20ec225bc6130b5212da35acc8b28e626b438e8873197a20b43ab846329b6345a359c74b049a0c8434ec31d0dc91a5622683e70e4e0a5a348c6190b260294ab5468d8c2616a4340c69b109e171c33f86b50fc61ea426883210d020092344c43b08ee234442996d70c2616a40b0884f0b8e1ad43f187a906421a04012831d09a219fa340c541214519fe309925e8cfb56dc850831d24191536375854c8cf31864340465586a60ff480245ffae7a455c67a4227996a0c145ff40a7889a029c1134191831606442c685e1106e221404782390e32536a29fce3d1a820a94b2442c38a7e1cd438b82c30fc1032e06780db08760b44091864b060a34445468479119e234446a88d3216a214c44d882d1056526c10596d701fa000c41a88850196313437585eb222217fa065c27b06a6028c32580cf01b6032421d812308f2233c46888d5216a214c47b882d2922526c10596d7151a03c4001814d106a15d42c993970196340a308c6110c430374645461181ba2fc464d83051901180e6ac847708a62ffa28fc9570a3e1bea065c6e929b6180406545b1824629945ff8ccd0c9611546ac817d119e063485a803929350fae22684692936192c078820b07d6316c2f585e50f42201495985b10fe50fae2c9861f07d517fe1448285011e0c442bc90e88bd71f742e987d68bcb11343da82612791168e67082bd08961ce22c8c6450a92322c636843b2aee41ca2a4c547197a0c9c6684547935a59ec69243eba7b20c6c23485c70b9616ac956920f06421fd425986b112c21fcc21083ea848b091401041b9a2da233c45488b9037114462b394a48a17112c18340c1842a0302044c6ef011238021c6c60f00fd01e636694b90dfd01d603c93cb00e901e603a921300f10b9606e949528e5093e229837313f226a203cc0792a9601d203ccbd100ea093c57d825717622f0c21b8ba508a601e4239424faa96093c1958b96849f2e94b3d8bc280eb0ca403a414f8f92124a03ac51117a201d457d825717622f0c23d807991a2214c55d4075a9d614445e8807517022f0c2d78b97089a01e4053c6770cf20a5a03ccf6706a63dec113840680eb14445e18b8108aa2f645e88645087621bc5cb847911a223544698853105a20ac83980c900ea1c542a480a70b2601e47ac835317121bac8748f6d1f2e1ccc20386ab11be143c12740a78a222f645e586e917a25b5c0b08b8108aa21bc5cb844d0fe61e843d487ad0fae1f743da85f9280e093c427913b238212e203ac51117862f645e884550c8a10ec23c88d110a641cc46a882d10de2e5ca6d8bcb0b26) (ReplayFast.packedGroup 6 0x4fe36b8807027d02c6403859923664ab42b886d9016104fe25b84aa826f201c6b1813f026e2ffc0fa815bae4e42ac93e80ef0da6159c36b815a826f55244038d63027e10ec09b8c0b0372335a09bc8071ac604fc21d86d7026e2fc40fa9727215649f407786d30ace056ea5c82a0826f191406e813711a226a209bc2bf10a6227c10182d7075208bc6dd8d5d06c204dc8558bde827f358ca60813f10de31b209fcd63027d055eb3d8c74827f201cb3d8c81060a326c25b815682131b5c40391af0f8e04fa000c001021253ac61741098002347469a807502120644684816f1a6a064468483051a62086c21d8ddb11a222cc346869b02b616a4309942f02ee46dc3f184b90b85064621d845508f2234c415832f199219543518c5e82df0c1440f8d308213000403a816f192e04246848d1d08aa50cc46788d3216a22e441594911a6207aca488d3108aa0642084cd351a3a58dc469882b058e317c375810882df00040b78cc91a3a325c21c916d119e234485a80011a12325c66482bf1a3a10e422a83b7292234c40f88c5f06ce09c486841f181f6214c568807504f6028c0f8824f0437473c67641f1887218bc3158d3b02fa08040ff802d01b2000c41a416f8002332469a8d1d192e01d4b1b88cf11a205bc62f83670dd63d747a983f119da4d6cac7416f88d22b44091807504f6028c1fb816f073633b20b7c89f057e10e422a8e151b024fc41b883752be203f407d816f0462036416b41eb9a6a317c3758c9702221d5c91485f50f6a1c043ed85f9239e16a467684010d8a08bc7e74191868e11b4088875724521a3c19b87c50f820dcc16690eb19da04ec12183fd29dd04260888757245257cc3da87c71a621f6c2fc86011a5204242c986fe81370d04162809a800f001c24f85a305b9043608885931499038e85a80390419032e4378bf0809b15246364001800201d402693bd052e191407180cb021a559c200410d99fa315469286eb197a09540f5867704e604347f594b90e021aac34840cb829653ac6108cfd089a0d4c05180cb07fa338421f837303e21fcc3d687a901ca0c844028429262e0644152828d11621b7c45c84d1044d07c621f8353029653ac610844d05061fcc3fb869b0f4203944ab8d212aca22ec45992390a620ad2065c0a306a64ef40f88ce1047647dc3d780ca83e3028c1a9814b29d630849de8cfd089a10fc0f8821b0fe61e8407282390f5a442c065867f045a3484af393f52ac908e61b982b905620ba40c888b10d9e22e433f8227aaca348210dc3530606561cab641f199fa0dcc21f80a306a64ef465e94eb1842116c3da81f104a6440413c83bf029207a445d80c902c25b920f8c37306a653ac61082b905621b3411f86f9063a164c69081a382820542071c00100ea01349de8cbd29d6308414b8cfd05a23494091872f01c6315437581a303d607c411c821b04e2089a11ccc551a4a1bac0918701077a089e11c8d2084374ef46928c550dd632f412a8f4883e332f462a8255247e237c7a441eb99fa315469286eb197a09540f5810d04e2512c69087bd2089043662a8d250dd63fb47f587bd021a1c020f5d3f311be3faa0d1ccfd18aa349437593bd197a09541c384010d31038e39793bd052e0d4c05180e307fa08ec06540e381460d4c393871529d6308467e8645089a33840d180c901c6038417d81eb03e2083c69081a12395083e1b9864b032a1ef4107956501e222ec460815111f6242c2ba85930aa6345c31886010bb5032e15d80cb056107c63fb80290db61b3415a41eb85f60bb41a98d7b0e5e1c9c2268219065a18fc0f588050ab2462a0f5c31d237e0f6415a41a386e60d4c6bd80a329d630840a4815301e2156c107912d1a41017e1bd844d0f8e086c09d805e82970b24a30404d8296349464581eb0c421d5c91487b5009a31540d18ce103e2473c69041f18b9a1a1ca5c87312acd068e08886450e3a068a026c757022211b41a394050df635ec19c9421066e164c0768049009a09a416680e52e0a59342e441eb88da3494645871d02221d5c91482c72be6143c3da87c718aa001c37586210c8a068c670844b07e20dec86191ed231a0b2c09d969f2bf6539c75d41a388821bac24f88a1114a227c415887512861f6c3eb8203273617e43d081610aea14aa0ced4eb1841052e6458547197904361de8d20814f187c0f9409baa5a208c235810d033a068c04d81390df500063088001277a029ca758c36814f01d40538d11029617fc40f8d368297344421d83051bb634dc468885303e1029e053962b19a2114c3228d370c9607ac11396cb1ea6097c06480f102960524697870118b6079cad642278c9610ec3228ae7024609ec05183f72d9605f470a80db019e064c0c6816e83d734dc3258cd108a610ec1a98479119e234446990b510a620ac0be96d702fe05841f540018c224ef40004191889a0bfa0bac3530801032e368831b22450006a758075000205d406582271952473c66640cb80ea00040ba94eb08760b440658c17181645b414788cf11aa234c5ef88b9113620ac3758255050a0a1c0188191239e30ca0c8c7bd2cbe0cfc3eb40cba9d601d4000817529a610ec091847911a2214c2aa96d7019605840f5825b239e06421dec593014a1864264920d0aa1064606488d5105a226c22682d118c22b7c68686eb0322)) (q (ReplayFast.packedGroup 6 0x17e451f415b82fe00040e28889235205a400080071e0a073c6b78ebf1e060d4c185851f118a3c1c140821a826f000408281c50806081411c85a91afe001c21b94c1089a04dc09396cf1ef6233c46a869b29463d4c416800f06a609c47a0815b0fe6039426887510bde14bc36f415b9ea63dec6c087150fc60bcc7bb8f2f0716231418695dc829316a40eb841d0bed05060c88c2e820b01640824127824e332209bcd35032233d2093c191195104160828cbd033a3384000800708b605a4a7885051a4104160828007026e032400081410a0a049a0a0cced1952114c4b34137820a001c282843b0002001c0938cf5195233c4605916d0c0a043c46988691056179437586e9188e339c1a98593095d049e21d81270c8a33246988c2f22da11a430281d111a605fc2464127938e113c2298bff199a0744302817f02550416003850508aa0814000843b2a0608b40c88d3081db10a421683f707c102c60d085f68147042c0a4400180b2001c2b0800081430294a20405995ae001a004c7450161001e0049549000d0026003871f001201640e28c8b026e325a004c0070012028440a844727a24fbc6768ca90e2a0892050c00919c201640e2813719d90026003871f00b20284004800703ea201c0ad40a1801207ac67e83731842016421e81c5000e049c1a780a302ee08bc0828807014203b2082c401000e0d3c02c8d1d01ba33f422c871527ba36ac16f82bd01db04fc8a381411a41028e67e80070b32028c003834f0346348430985a92802054408280ec83470dcc0d1412780b207ac68e8009184210f40e28cbd057e049c0bb822f05c9049e67e8007041e1c54093420f800e0d840518d1d01ba1914107813f1a4107ae02c8009038a001c0f58137185e5cf409f8d3081db5b1c07681592a7908fe0829420846f1084ae8415f870205c40af4225857e110438741eb99fa04dc684417798aa04dc62f4059800e1c7c004800700b255bc2018b9718ea05a46408bf1030607aa02cc009000e08fc6708bb1044a081466b8451087205dc1288ca90e2a016411b422599c22ec411c84392a96093c654871500b2089211fc009047e001c40380ef048e201c36b927d049e1ca418e4251900e1b5c93e80ef0da607b211fc0090806587c003954b0012100c6c094d3047d093e40383e6847f08fc437824f199108fe4378d088473256c0de841683a3043c10840c382d20744061812a8013358c003c00700120944692421b988e0dcc62640a7814a029a0a7c42b2155030e2948864800f53ac0038251038a000202bd14f00ae5bdc43d87cf0435001e004814f000e57946454007829e57940038009184234740048cfd08b22f0ca39886d216a1ad49828d20800f053c225837b000e0fb440580c32c1d001e0048d1d0e3a0024310844128e626b44398cbd11460b1c0038c54843722cc1e741ebac82105a0a7c009029e0944645414f80ea00240f5814f04a2308468e8cfd0c8a26b422c818306c6557c65e414f8012053c0f5c25119c1053e128814e836b489c3ff414f9a3a1c743109473135a21cc65e88a3058e127c62a40df8872376c46788d111a622e4459886901bd0136228843903d50026004804d1a69037e1e790e5018b1f3c51f40098012013464b400981be4db406f846f029e53040fa821b087601346848cc9057e08dc4d488cf11a2234c45c889f10d2043c109956722ae1c546d180c9001234c40da87b12ace112c06294a327ca4e2c398817b0a790026a7b937102c20dc4004414faa76037e10d804d029e037c21d823929a630bc6848473119e234446990b510a620ac982914f1a6218940ff87b10b5205843ab922908c6171c3da8d290bf2149211cd4d3087608de6768d0903d705a4b67837303d5037e0a7821b009a037a118c22f17bd037e21d80df185e1154a8184731a622354ab391990f9220b438a8733046e1d8c3758c5e81bf30bc67684552d9e233c85a930501bd053e10d843b009a053c11894c1185e3324684818308e6233c46890b510a6227c8a786250c5e07fc94f956722ae05841b88672846310ec112d4c1199233b468489a906e605a40f5c1eb11a1053e10d804d029e0dec21d86030462233c46891510f9242d44548853113e30bc6648225057e124c0bf956704162afc004423188e210ec30188cf216a30bc1aa8d30829f013421d814f043508b6605950319e1053e6178cc9044a33b415f89c72d9e189431588cf216a22a4462930504160dc4698817f029d089e3008524843711c400041f190a65b240fd862b075107ae459885303fe07ec1c783930c560b5416982c081bf57cc69840cb919e18bcb33404d81be0134a7594d30195037e06f84c3193d037e02683272a762fc2026c04d0b5e327a026c4710002013422a80df24521d5c3da8327190207ac64d84631922182c374843b273d07aea81840d2759055eaeb82a281bf11c4000804d03d60c9c6368c8118ea037c0c1844b214a1894317864b119e234464d8853087607fc94f816106e21ec42d491090b8e5c7c1d8404d88aa11c4000804d2be611ec46788d1216a214c9829473193501360f5845508e2000421d8591009a0374322815708f2540c4688c9b10a6559c3d885a9233207fc35981610d6217220f5c471000211540c8c645138d05de6e08c0a826f0004aa58001026e01d20b7c22f1899) (q (ReplayFast.packedGroup 6 0x3fe00380f704b22fd207bc07b2e76552403d800701ee03fc08481370bfa333a09bc6490bfa04dc1cd8cc7196609f4a2d41378bfa32ea084c00700f603dc07f8649021204ce22a84a480bf017c98c41218c921292084c07b197604249bd409d8afa0272085c195091d042648b90b529220e6c65640ff97f22ff42fe937b12462364852839b17ed03de8e7807b865201ec5cd800717ea0e1465140f5806a00e204ec1952e6901eeaf2800701ea01ec009804117462dcc5d0809d08aa1904170819502122e7207ac01300f601045d18ba7174203063238efa813b17340ce4007a9d6001c085809d0182328ca348ca70c86580448d882b0bfa03d41a88c3d219a53d46508cab0f7a4ed207ac10b000e02740608ca328d2329c5958c670c86505442989192c010306b9d8b2f197203542bf864101820c3c32385fd01fe245c48c88b910a608040fe840b081a05840ad8cad0f7a503c0789592818331a4060956f197d03060608b2e813b0ca4003810b00f72e7c03d8cb8800f53ac003810b013a04dc44e80f5167a00741a88b11219a4764a7a8b3b02fe2d142fe80f681eb04dc04e800702160c3c323956f01ea0d4486690ab01e2190c09985890cb2245c48e8851025e035466a8121188904ce66c8c490f7a068482c40f58c8e338c2c486430cb2245c48c891d1172241c4298851105a17f466e870301aa1b9cab88de9025e04cc017840b081a03c407a8213283205fc66987bd038504de04e8007021604dc0a78b3c826f0274003810b2ade053c09b417b8bfa3d6a09bcc7119c6030632185892a52251a04ec007021601041948baa800f11bc94d80c12e76027408580c12e4e01fcab7817902b6001c5a3864316b617f43de951902f62c4ca948136800f05e40ad94f92e4e01fc32385fd2ace1c54342951906da03fc48b8919123a22e4429882d000e29649cd87690e66314437480d5189e503c30f9664800f347c67f8c571bd21ef4003415b88920fc40ad417b80fe191c329857d16a904de12a8457122e22a445c950c82431ef40d0409d818211bc09083fb219a42cc9f690ab29f2203c1b485b5053e090404e9485056e23940f941218182042cab7839b2e4e0dac03f94f90bfa01fc23781212ace1c5403f864728264dec646891d0b1229644168733273630e4b28959c82432d1c5ad90ab23b208a4078817f2ca203dc58981af18710306a7580c081ef1bac09040c1826e03dc06041218f7a0e8c46187da81ef42ac08a91d9039e03dc0bd8120839f42ac08a846f23b2227422181f5111228a400a93e91016283412683a50761070e2ed83c70b4e169431b40c1818204da0d7c5891501069e121968a826f042cab781a7113a01fc2fe90ab01e2010457a8bbf026e1c220d3d56f06d603ac0208e8508fa2efa0d1c5fd2d2d068645c88a9062a2a3c1c4410ba9d6042a0cec6090bfa2e8a0bbc365270105ce22984a482b706bc95a413188de4a148cc866b0f9206dc33883ef2285042e08581311656056c633830f0bfa10ec9bd891910a637a4652415b821604c47628b2a826304c40ad8471239e01fc32385fd094a4334267415b8262042c0208aee8263042c0a58130828317f4b54413188e255bc0988ec518de16248e796d100fd04c6ab78ec517161204637410b8216114c23881f50c8610ec23c88d7119a580403f81a727ee42aa085c10b02620104578410b8262114c0a0810a829722740a58471113a5aa403f414b88e217f403f41498c8e12920a0c1e3061d04de2c4857f17a504c609b845308e2473c098413788a611c4009813183c601fa094c5fd0949049e32689110c463e9a087c43b0c86114c2fe91528217190cabc90af18e50386321843b12e102ae1b984570251028e008800d038502663b6877d01dd02067d18e21039a3be203bc05109710166734908905023fca01bcbf10462302a000d4eb00b200048ab4007881a4e42000c80b00b202ac01b8001038a001c1a082c5089a11b439081bd12b602646b88407294e52f43ba4037800207140558081080e026402c8387000e0b447a987b12ace3ddc393872f05e60bdc18e8f2f1d0e003c01b8076813306f439e408180b2455c003835300b208ec22687b12ace02041d88427085a0dfc1be90e10ede04e4136809912ae0ad2040c00706a60164ab38d7b0f620004055823b02c205ec0b9810f0732028c07082ed0272086404c87f90fee46243b7826d056a1b3c04082f5029200544338ed910a632f4b6b8cc8810307140de810b0101028e02c817302f6001c1a990e11b920264051410faace1ec41a9842f265a04e41bf80990ede09b49dc40ab824e016400380ab05921ec4ab3872f0ec902ae003844d015604148f9810e824f001c1a9846900b20dec08784c50431043e0848469000e18f428f8d9118b6164c082814b02620a8a082c7270e5e09846b3825c80b3001c2b08059277a001a02cc10500b232f468e8001000e33f432281c5080633840b4843f06e6115c0e2844d03fe21b443888b9116a4dc41e78d210f4216a43f987270e5e0c74087868302fe510c2fc812a821f30840c18d81253d0166082810f00b2000467a81c5000e100c6548f5306a6096a087c059020a0004a60813702820714201810f00025304093843722da234c43488cf03ea001c237821329f2292c0bf815b0b5218fc34d94a51f56) (ReplayFast.packedGroup 6 0x16a4309879d225907461cb8658832f1ef411340ab88ae0dcc32385fd0f7a02ac1e0863321f905e60a7807e822f0fdc9ff40ff8e3a15f42f68652805f2464491885311b2045a011c643070e00bc0e785fd01fe0e1c011802f039e191c00380f70cae2464491885311b2579408bc9a92d2903fe1c380150736008c01781cf0b9a001c0f5811680470e1c01781cf0c8617f41c380152bca0e6c01780f708b6073c32385cd038a50e432b82e101f6245c48c8923032a42d442988d901fe26a401196c901b2074207fc015073603fa099d491216e26a207fc387005e073c07b845b0c8e173400a973b094a069a017d549042e03fc0cb80150736473c0f595670f6200bc091817903d217e430f81331822305460c85832da107ae5f78be70bfa191c256419781fe005410b802f279e2fa400a93cf0246473c60f85fd2a96065a08bd5e517d103feaa480150736045c07f801502f21ec4ab381e90bf2519a0f4c46d0b96171c35885ab036620143438730822f00541cd8643002a00bc9e795670f62112c07f81a7022e19240bc81e90cae17e42e585c725a618ec2d59725297e430c91441e99232214c48b90b50c920e1c00a81c5088251cc10081ff01b203340e8845919f10746106820b00c205540b688570bc22a140ca8aa4822f005408b802e83771154a9541a798f205246444117868e0ff40bc87b12ace51341d994ff0846109c1bf837d048606cc8b9823f0b8100be3d8801502f200bc1fe83b3289a53fc211842706fe0df412181b3022e560a04ecc8d18f2321c04e8c88832f00540cb812118464f3c5874197983a4f3c584417396120c9c587413388a211046ed88d7094a21bc46686470cb62c2429b8c2c824315f4b51410584b2190c22a86492866438c46788d1216a214c32e820d2d9201840aa80d9019a05b4080884510ad00be00a802f089604140bc91572ace1ec49a983af297e0ec40f3921b084e0df42e5959b008e045a082c37b07e20412085c0392871041601086b6814703540698bec805f00548e7801501460fec03f85fd002a0fec03f864707e200bc08581052ce1042e3238132805f455cab3921b02f20fec03f83f1038a0e1c7ad8eef1c263bb40178f1102aa016c0b6885710ba065c3de800f0d0e52e4aa48730820b11640ca810b0c4e0b82070c19502f900861bd81a901a20082051c217002a03848e781792ace1ec40f483af01464f8a070c39b002903460fc86a0803f1e1c3bf87ec802b00541c3801f277a0e1c00f8015058a034486c863d0eae48a408287130f8e0a8a068c387003e11b473f8041002a0c3c0b980d10c8e190cb008917124642d446c8103024252441078af301c22eea090d0a516ed034600a83870456007a00ac015070e552c00f40c1802617f4090402383ae31e200ad5e501820e1c00f864303d6191c00a83ef2cea01040e88b90802b1ec41bd84650896583c0dd839d2c1a099c06881a703f210c40118015067506ee1bd8465037507460208bbf170a2f14a2d857d0e3a17b2060c1732bca07ac2fe80410c8607ac32380c10cae245c49190b511b2040ca4881d081832df45bc80c11705083e22a8459176908265be947316e106ee22581bb086507f6b0c891883d7010400981c317ae04dc1938b9483af110432181fe8377112c1754173870e085c00f4149a922065485a8917270258043138651091d007eaf29549003d040e5bc94911769007e003807b039e007c0208103021f17f422981488207191c5bc8bc52ace2efc38a872728b615f448b891d216a20b4a48939b176a09ac5c2401f800e112c0e785cd00f6043c0b9837b08d2040c00f8173808217f422d81730c860b820b9c647032a05cc5da410386d60d9c1f787b1076636a41d5828b2d220f8c081868b09220bac950401f88d20dec22585cd1af6559c950870d29520b3c7638017003e06ec0eb868b20b60f5417541d79e220dec00783e50ce217541f792fd1ead043e03d8007039e0104323810f16f10746b1b8b8e839f0ca4aa480f4838701045e741af8c0e041c68941a18cb60676303810717d5056e15f93da824301045bf41098896125415940f581ea01ec08480ff02b606741c28bd70876192409085f90c0e34b40bc80a5276205f20cec07b01ea042407f815b08b61924321838508764d6487184790afa233c46890b510a6083432e907301f603f40aa803502da215c56685e08243116c090415b9a46190c22d864902b617e430481a30f62559c5e0859302f2346c2e385cb0afa00142d584b30e7e322419080f12bae1dba0adcd230c86192432b891d105a559c38a8d1b026e15f4002939b19125464629413780822f02083c5a90992164c0528533096a222c2a181070ad9031e2be80c6825310d46894109800e01ec07f8c35183e10ec22990e302c2114c23c88d7119a234447d81090bf230b42be841128b50426229847911ae233432d857d185903fe8e7801281eb08248e7807e80f703fc03d8561021101ee07b8ca3000e2fd422a80ff0246291c321843b00f617f4b00940d05c224640c68853040203d40ff407b81ee328c07b807b000e2fd4653843b0c9204fcb158cab1942376c46b88cd28b63292084c0f7021203dc0038bf508aa192409480f718ce01ec6538137027e32aa09bc00701ee2fd43248005194903fe07b8b2b01ee03fc084c3291945))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7c6438c710c9215fc0e8409d80aa000c004808f01d6008c0518649013a034ca088e790b0a15fcb3c8cdd0152027c6288249075902760758b5501ba0272051c08f01d62c1c051809c811f008c0478be9163e321c6388c8d0c923ce455d408f811e192405b8685282102de5aa800516b5023e321820f160e23fc43b94088013000c004808f04b2015405180eb013b201c74d408f80120154001843b0c860964051907310a623448b6802302b21764762808f17c62f9c32395f300fd023e12c8bf30b12190c18b40098c86000c011808f0c92002404e8b23163605ec32c85750d5e1d14a9a80be813b0024001808f08aa19243218023013a05ec32c86570aea17e43a2856f0c86438c0b096b7016e02feb00801c813b2cfcb3d954b00f5002604786490006008c0048b231636089c59440098006023c3248643004602740bd865916c6115421d8479119e42d432e817f2c02002204ecb45064e2cfa047c05500062c0458481732cf6552c581400993fa01fa001c009017e038c3248003191a347c321947310a6246432b86590bf206ba001c10501c6192405f80230c8606745168c8718e231a42be945b087e116c39f8917123203f407d90b510a6082c10081ff01b605840b2864f000620d404785f90c0e17f409481071911023e516845b190e15f439f80fb01fa002c430864928b62464429802318e2245c85a820b123620ac48e882d11ee0b0c09181c5013a0ed40cd81ab0252023c052861f0b2639820d5d4db0dd2152c28085d5097a19a43ea419d8c9200140d585f9033906ae32480051972116c54e802319ba190c0e2943905c2195c07e80fb02fe245c48c891d123642d4429882d1056075cb648161006a059432780c90016218408d8cf9033606ac0528593079205341fb836683572a740638d130dd255040d5418b820e062a0d5c7670ed21cd438d86690b721edc3ea410581c6192405f8643020a17e40d58c8d1a3e51cc42989190cb206be2bb8d19020e17f469141ab820a17e432180e30c9202fc01181ab190e31c42be945b087e245c48c88b910a607fc0b085fd0c0e322409485a92c56213c2e396c509661ea422c83732e6a06cc0bf868f07920d1c20041ab8bf21924002819d8bfa06bc68d418b8bfa346a082c64301c6192405f86571232214c0828121991a51cc68f41058c86038c3248657123620ac48c8853017e008c0908c8718e215f4aec8161013a48a416387b5276a30e204ecc870c92195c48d882b1232214c04e96c50c2616a4b9a85c702fe0412090c6430c92195c48d882b1232214c48b90b50242075c0b0811b19f248a416387b5276a314208dc4592922082c68d817f0c2616a42e38105958e17ca073c1ab0be1038e05f805517d2190c60e84cd041d02fe011811b0bf2067432480e30c8602fc63b8c990bfa3274b1581071906324c2ec857724c902fe08d819d017e038c22a85f90bfa0414b3d8d33020e181c073410590de332a073cd2b2cf63312071c19d023617e407185fd0c0e0884b618c8e81c7046c0ce80bf0c8611542fc83272c6e4d6487188cf11a215d42c18161216a214c32e907302fe03242fe80e3014a0f240a6836709460aac259853927b2132c01287a90b56171a071c5751a4e16a49ca85f3109e4f6417785c6817f067422a86490236048c0118309017e10ec0738c77148232642fe8c9d2c56320c2ec817d12ce233c0c580db01c5039e22a85f90bfa04140738607037658ac4378d328377343c0838d0481cf11b421d84550c9217e42ec817d10de23440bf8d3310a616a485393950be6058430386d90f6a1f044278d2b129e12cc12980e707b904163218649004633bc0dd8cf30cb215dc0838ce8817f067408d81c50c86041405f810508aa19242fc85fd0c0e0884647859f28b5088608396c3192902fe324802318e615f4a2d9663122e246485a8853017e1972082c43b0c860c2422a86490246071408283272c6e4d6487188cf11a2160c0b58165216a214c44f865d041a41cc03080cd00720404110821d04462ae44249617014a20e43ae808f0eae352a113c17b28b5067602a819d17e6130c618419d8236015401181590c86089c0ce845117ce58acb29419d80aa2fb421b85f9045606745f7422b8afa452a113c3270bf201542fe8225985a041c3038c248437015410d8bf305c621bc618421b804601540ac843704362fb45f1857d08a65b5210dc055029e0c9c10d411b8c86046c02a802302b208945f98c3128e6214c46889190bb24dec60c962b18690896011805502b208945f6857d0cb6248c46c85d917ce58acb688bee844b0154193847b0437235c466937b0cb630b425f816d8c26041a08dc649038a50344cd86571232248c42988d92c6e046c05fc061004628948539073006a05540b680b9017d08665f48c23183a26b45fc420f97d2308c60e80dd066107e63808fa082f711542cf4179919e234485a88530cba08340ff83db040105666068be5064e301a0a7c9a917f60c9c600411b886e46aa08ac0c90df901560a7956f215653ac258817929d601545b1861f042e0dac0bd4055a9d6008c10b836b043242ac07581f50c9a12c40bc81f90ab6151408d811502b216842af84b5013e1f9402a81f3054a083a10cd4eb0c9a085c1b5846f0c3e54dc2d08ffa841f12d42e5936300a907e62fe902083d3) (ReplayFast.packedGroup 6 0x50e407881490016164c052814d0c86041cb00891910a6032483985fd0136000a02fc46907e2017a04dc61f052e559ca8c93ab189635547e4408f801600d4004807b013603d4047800306a6116c324800b014a10ec252847921c617e44678161216a19740bf81ef052e100204dc45b0c92000c2fe8149094a0a5c669408f8016023c07a845b00160294b1d408f88b6002c2c980a50c86000c2e685fd2c0250e448c80f110a60534064907300c30a5c0474035800615840058593001201ec001809b014a00d41ad835300c2041c2548c0880c3000c04d86432c02043c48e8c0318462f6c4168c1d0afa19b201ac00b0b260024001809b02b200d46018c23020e17f460e857d0c3e408201ac07b0006026c0878107006900962ce80248013002c052864300060024324859300c2116c04f835702a603dc0a8409f80060024005806108b6029c1a9835b0b2610fc1c380a50c3e05b414b8401275602dc04f80a30bfa314c08a8cfb04aa15f47f440a38c86028c37282e0816f192421f817d016e438a053c00b0b26029400180a70656042c06380bf022b05b468d40bf8c92190c2be945b017e1cfa085c6430bfa5804a1c80bf923203c442981150299027e063814919fd018600180610ac2042a030c649087e190c0918455013e05f405f96cb01e202e40bf806121c619e4080816b02ca297c260410b800605b465d8149052e32b205bc17f02c20f22053c4552c750026001856129d6002c0048003014e02dca758593070e05b461682970afa3db40ba8f58814f53ac0058593001210fc32185fd2c02248c46c80a700ca308c60e861f0afa3e52053c47b17f1019622981c88013000c1ad800b0b3a0e1c05281530e8a019430f81710012029c20086f72afa1e2c29d910b05f650d207bc0f1019208348f786fc81eb05b466f40c782da348a05fc43f03b102de0b68c34806b05b4604400b80064ef40018561016e02fc0058003006a031c66d80f502920a5c67b40c7800a041c67493590afa3392002c43b0c86001201ac0b7017e002c3218003024603dc0858d19052e031c67b9735029205fc01a8d14821702fc22d843f0006113405b86490016190c3a781c911ae05f48a990bb119a05fc2fc80f10cb215d408593d92b1613442d480e50275042e696945b1a4d03de21f86490c86295c65b845502f21d3a05fc0030ac202dc0058003017e026c03d8c051836114c0f180f4817f02dc0058003052e02fca758c1a817f000c226843f0c86435423b96cb0392233c46888d70192214c45988fb119a57640b094eb1856304461385a9017e0dcc42785c7094e1e84612857d28b618b49bc8412816f2b5c001400b80064ef40018561001500d68e587c50d361a52005c15900160e1c07a80f70bf6247441686070c86000c01a814908b60b840bf946701420e6c3448cf88143028467f40358bf6248c46c891b1056000c1c3809b12ea308c1cd8197181d002e0ac86070c86000c22680b70c92195c48e891b105a20aca33800b19c61ba43ee87a102be3372005c60702b2056c05b94670c86192432b891b1056247441688f71232214c48b90b5000611340e281230dfa576401a816102ca05cc2c186e90216116ca1c82e101fa002c3ee87a10236057e2ee87f2801702e40b28035150a33e4327800b0586057a085ca4f195a1164085973482e7190c30386490cae246c4158003089a32fc67f845b02920b84691817f0b52184c8e58ac7027502de0ad8003089a0564a7586070c8605cc48d89231056236423d8c23181e1ba405b87dd183e1e842d48613027505ce303865b0b0615dc618415f8356593a0adc2970005056619580028277171c25085c2804b113439686d7100e1fb43c687910d521d0437b813b004a56c43cc8429100104e60bf80a187e211a41e640658142019409c402187e2008209bc013026d053e00981c28253115c0ad41218cf61a72034c1f500d1044603d8ca8820f0e1c0e740f7870e03da020c1c50081041622b86dc81c7147425c409b8136001a06dc83d269902fe2fc86130cae196c3238583184d02de30385830c8e25640cb40038652000a058c4d3016102ae7559028814719240fe8656813b191c3248c1e80ab10dc017c641000b17f48d54003800603c404e802f00aa028c0028649027e358c03f81a70bfa02aa017c00301e20274002802f0c92166409f8d630dae201c13b81a72366039405586d90d9a17e40d180a50a7100be0018111000a190c04e805517d22fe40179601027e307a055c6432872195c22c89192cfe33e2047ccdf0292334a002c09d000603c402a808f02220864324800508b6083443d88530242000c02a809d011e044410c864901e2001422d8643287217e439f80c70afa062a002ccb918d2001465f40a9832a02aa04ec09d0c92000c078825e813b015404e800301e2008c0548bed17ca2c0406a8abb0afe42a2054c055013a190ca6694092d05027621d800301e2027404fc6492179027602a809d013e358c09f81ea813f000c04e811100aa201c04f8bfb277e113c437409f8c860154b3d802f2c0204fc616409d8876190c0018055022202745f68bf317c615f4229808d08f2191c46b8bef119a184c0d0409d80aa000c0888643029e234446b8853119a51cc10d85f92c020892004c19f02bd000e02a802300060024321809d17d2)) (q (ReplayFast.packedGroup 6 0x30820a0c003186d04ee0018b0c826f000c5e1413380063472097c0031a2d049e0018d248237000c63a4119800633b208bc003168504560018bb0821f000c670410d800633d2085c00317b1041e0018b26820b000c640410380062fc207fc003192d03f60018c8a81f7000c64f40f78006310207ac003187503b60018c5481c3000c62f40db80062c62068c00315f5033e0018cc8818f000c66840c1800632f205fc0031a6902de0018d10816b000c69740a9800634a2053c00316c1028e0018cc28143000c0368cf4813f01ec9b5409d8882587204dc18308aa03e42cd407b8006202467a40619c4a071c77f405f88da2002025c0030a3a197c5b0400180060002020cf17130a003a01bd1d90f7a54e2012c0031916590c6704023800600da010c0032a1100560018c8b16b2338462a8d1d045e15ec798401388ca099c08b80ed0741002e0018cfd2e7a3082004c00304ad001e001816f19010016a1680038006552400240038652000c05480048007000c56b8005800a008c00a80070012052a003c005000e008ca708005004600540048007061e017c011846d023200540058329001222749148757002603c400a800900460c3c48e885100423074583857f01aa04ba010c91910a6245c85a949129362d1c0fb8cf880270b14224833b223a1b6ca64863d092d002e22483f101a200841bd92b503520912002c02500960274194801300fe191c0028cef168a19042bf86f10cb10016194801300fe191c0258007013a0104002806129c2301c378800a80c30274194801300fe191c77d8b3e800b0ca4009800500fd01060208003171a2bc43958bac80970274194804b1806001c0208bab29c2000a025c329013a338c0128649013a0ca459e858900c25b7c48b90b52caa334c025829718e1018604e83291756000c44e8060800f00940208643013a001c03d809b061e59d40128041013a001c03d809b089a0274003807b01360c3c194829701421a149c08917123a246c85a882d10560bf408195171806303ca8c87bd0a9e2f6a04ec09d29d6027404f91d902fe1824321812a813f027c1948013014d027e04e956f0652004c03f809d013e1a149c0891910a6028c55d8d1e81470ca4009807f0d0a4e0448c88530c8e17f405180b529c202fa05ad3811232214c19486470bfa028c22680b7052e02d205bd381123a20b4aa0891b1056214448b88b90bfa1ef40cb84990fb21e8405b8bb90fe502fe21f9688816f0dcc22b8735077e087c18886690cde036c09740b5957633e204fc329002601fc2fe809d0c862bd45ad96010006245c48c891b10a620ac14b8b470f7a1f643d2832916aa190c37e80cf2bb205940b5843f002601fc04f94e12d11027e45c85fd06520b0c04f83730f7a04143d187d8813b010404e40a9900e358c69e409d804a0ca404e801300fe02d405b8ad7015102de2fe856b04b24dec3788c30816b0ca4009807f013a10dc32181c908aa1144575815b160902a6001864304b2507c5b840a7828201fa04ec329002601fc2fe809d014e028c56b86852702245c48c891b216a214c41580a9052e0ca432195d91576058460e811b19f102a655d8bbe814f0ca400980a100fd004e009889d0005028e0019413172102861948af5160e000c0a4809f852e2d1a04dc02300062e345d68b7522aa2bc2047c0d5190d0236069840e80cb3a1c1918ef080ab0afc9b74035a1521bf2017c189025500961948009008200bc5df80350c9200945e28205026e516c48b90b5020601545cf832f172219042fe80ff058e2e1202ac041001200bc01a8205026e2efc3248025178a516c48b90b5020624744168919113e00545d5857d0c8226c422d82c30e7e082c07d80fd031a0a5c5c8843d057e1c74aa082d905e21f7c1bb93f0804b00240178041004a552c5cf4025801200bc0208035002a2eac09b80251ac62e440548bb4805f015401a8455001200543248013008200bc5d68baf0c8201945d9857d28b60b9c39f8917171a03c485a80b529222ea2032d54b00a900be02a8035001219240098041086e00bc5e780e1176e0cbc5c9963711ae233402fc6432c0100be00480552a96004c020802f17ae15f43208035086e5be202ac009002a00d43248013008201545d18baf029e10dc320806500be2f5a032c32b2cf62e5202ac009002a00d40208065011a01545d68bb3171a1904173405588aa1924020843701c201545d08bb717a62e4cb1b82bf119e234446988d7216a22a441588cd0cba58040bb85fd02fe18ac24e93f10f6a0dc4249408d80ca002400a80350082358c046807b171a04cc5d4408d801200d46b18649008210dc01780e1176d019601a8009002a1924020802500ca2eb45d9945b122e42d4a4882971751019601a86490082002421b80e1005e0a5c5db402f886e00bc01a40258012004c403835b004a049a01ac32900120104a758b79006a2dcc004804100262dfc9de820910a62464060937a806b0024020864300262dfc00a803516e9017e2be808c806b10dc032400b980e516c60640098006002c0048341021900260018561001201ec01a845b0c92002c3218003011e041c2fe81492c0250e4170891d01e205fc416809b06b60d4c252859327b2000c050805f19f2312c2be90e927361ccc38a81568137190c01a808f020e002403d845b0bfa) (q (ReplayFast.packedGroup 6 0x506c021404f886e0232024c009018d010e0e2815300d2002403d816900860124027818523b20502027c0691e25012600487228087010c0428069010e02d4004807b02d212d4778804f00923da47978e8701a64a5a021c00900f605a40e2815300d23bc470a804323523c4c0c2897b02810216004807b02d2048c0e2806904f602140d7406980d2049c06bc1a9018f000404a406988e2000404a80d70216002403d8069028211548e4807f23321d5c3b580c680d301a48ec40d7800202541f8807b08f623444298abb02e9023606981f080d30004238817f00d2042c0d683f1034a01fc03d8141086e0e0a034c3cb02fe000404a800900f610dc03481b72332050422a8d59119e42d41038757011901a604a8471001201ec21b817f00fe4724302814102d228fc433886910a6234c0fd816301a6031c03480fa811b03e4063408982d2034c777924f1d09014e0048abb021d005600a8053021d005600a80538c8a507a00ac2d1024603ac06b80ed002a014c90e935b0c3e022409740158c8a0054b1e88a4802b048c16880eb004a035c74f808d01da10f424f82d70e2a10640ce812f002a1bbc3c28ea2833b191421e80d70c3e3a840ce83912c7a22da0cec7a10fa61fac3c18ea2811b048c16880ed01ae0dbc093808d0e3a4f7475740dd81a603740b841658b2e000208fc0e5023d04a63619236811f034c047411f932a014485f4109837204a4084880b29ea0062084c11f02120464b93941b042e047c08481f500ea04cc067816b206218ac89690ab29f2100c2b381648253047c0dc812901a603fa094c11f01fe047c0dc812302125c9c0948759003201d408c80eb142a019474284891d0d04a608f956f017d047eab781e3283642ac0f5972700ea047c094819d032107ae0d481b883c755bca0d81b90032202c08481b9042e043c0ce94b080ab056c06080fd1aa201520dcc1e3101606e20f1c1090002045cb9380d102e6085ca0d819d03b306440b841b980025c9c0688109022e05a421f8447000a05c432294f5020e1fbc06e87a1040621c445a83cf072a062c72680da82130004004817103720004ab78129001202540848327020d06e600081092c360852098c21702f90426a75813121560024084818b29c205f409481f5087606e434d85112259042640581d9103a04220ecc80b0e5e206a0b2c4370bb23d047ba88cf061a4dba094c12929d605ca094d0ab01e20024094956f024d04a608780bb888a04ca032c0bb026e53ac0b991d902fe0194a0d807f0c0a110406980092dfe043a032c0bb29d64764855813702e6034c004810f080605a403240bb83b253ac866815b23b205fc85580f108de5704168875906120dac4a081e30e661cd4a5287b5045200ac05d810f2ca203b409488ad117a0e8a05dc2d10eb20c241b5845702e6034c1b992bd06e6115c15f844110a6227c9f882330c6a18ac3ef8db10176080c0b2863683c743340ad8457057e53ac0b9972700fe034c22091d902fe42ac07883191156227c9e687152ace1ef487b810e83b3085c06041d79e3e38840e38ef882df140c1a9835706b60d040b741d1a372000205fc0bf033601b468f41c98ab643020cdc1c9017e066c9b441c9833634cc0ba807503a230c4302927d0f6a0724061915700f507260e88c3102ea01d407780bf08de05fc0c482111a1604d40e4809508e2326407596332c2107460ba80750876540a0e4c17500ea02fc0e8843b0c1e34cca7581c883a302fc2cb8663017d0726a818c3082eb02fc0cd936a812b07440ba81c9161e18743078afd003a02540bf818912f62d4204ac1750c3a2bf40e48b0f0c1e00742fc809516a2119c40488010a161ed403d80c381861894095409582ea187457e81c9161e183c04a8b5b1012292c8ab8b2901be01ea0e7d369003907260ba81c903ba2bf20e4c1cf02d207245ad845503ae53c400e41d782ea183c0e8d3b302e9073e0e787b100f5073e0ba946d00f50726036817483871ba43758c588377185c9e140cb8306176406597008357085c0a540f7835603dc1a681bb090e00120ddc1bb0912120ca65834b069a122400c80db02ea117c3758faf0ffe1a9c7da411383ea0c7cad581128377117c9f340f7800205f4004817d101600641ac817b01a606ac07b8111045e55a4241961501d63a020d1c169218a068a0d7cef11c2a57e4b1141ab86be01b41ae834502fa06a64058018834f4f840b881070e3a05d20d1c37302d20e3a0b7c00106d904760cf8476821b155c31f40a1884256d204fc4f311b6243c0b7407b821a01ec606809f0a46338a04fc09f0142043403d8c0d08e211bc40483d323b242ac077927d2c6610147a940a199de01ec606810d26da32ac229846f07a621bc63b409f813e043203dc07b021a02849b48cf28143192c0d18b450142338c08e887b10a6551c677411d83462d1408e847e83474e1408640038006540203ac00300e906860018c5a8033000c00c419f8006534a0cec0032981066e0019104832f000c5c0419580062e5a0c5c003169d05f60018b3682f7000c636417980062ffa0bbc003174905d60018b6e82e7000c5ac417180062d9a0b7c0030c1905b60018cd682d7000c684415f8006340a0adc00319f905660018d3082af000c6904153800634da0a8c0031851053e0018c2e8297000c60541498006) (ReplayFast.packedGroup 6 0x4a010c0090009004e01480131a261914097880922ae336c02a85f90c3a183c5de8d15005e06c40958021183605fc09a8d630426321468c802301e2414a02ac02900264ecc097401380da004a025c16929e1004e909880b002500a60148809270a00a4404804b089a1fbc3d08135004201742fc847112aa1ef41c6404b8052202402a804b0eb211c4a55405da76600a202ac04b00aa01745988453005202545ae939d10de2c8202ec05d0042012c01480852af2144c662408580ba00840148513017d017621d8451010a11cc46888532a8e00a405f805d27490216228804b0ff50176014805d00d3187403a405d8876114423988d110a6551c01480bf101a026cb4c8c2480ab01549fc802880ab165c014404b8b1600a2024c7591ac6001a014c0290002029ca5880a88053114c22a80a3042e0542012c0292136009484f402980521f343e99092805342743e7908a804b1f448484023a9d62d4a010c15f101200849c2815e8043008467b815f27c21c5440b8b4900464e749b98d051a02148c657864501aa16042848c1080472d2463d80d3004233dc0af88171c2100865a483251a01007eb8584b88027006400080a6800b007c00992130009007e009801f027605cc010801d08763deca81830501a2062c1fb846901b6358c02186eb036a3eba010c01322a200a43ac910d103a1a54a554013803e04ec40580230026045c0b98455087605f423b88cf216a0084012807f0092473c068404988aa10ec23b88d110a60a5c0c588070086235441688cf073e060c05e86250c5e4a7c07887b12ace16a434d81ff06e2462438a872f02e20584a6d86b30b8e4424025824a804b1154b5f9491291e034409c818a804305f40b98021020d008e009880b003e04ec08b817308aa10ec23b88d110a6008c03f968d02e251cc08387b12ace1c9c090876e8047045c22a843b08ee233c85a96bf292203441cd818a8027202c00f813b02e61154009818b060a201c03f802302fa05c40b9843b08ee234442985a9070e1914a3989672dae064408380c902c2034422686130d7a171c2e2833d0fc61e22011c455087611dc46888530b52032c068861302e251ccb6b810702c21a02009c01302fa201c14b8043020e26b40b84013901605cc00f813b08aa10ec23b88cf216a00944038023003a5afca47949b01a205fc0788013052e0dba012c80b003e04ec0b98455087611dc469882b119e42d4403804300460074b5f948f293603440bf80f10026036c3758f5d1ea617ac380861f1eb61f3c00783d50fea0cd2011d62b03b2034200fc023020e0a5c00f4023865205cc10b817d0043114c4378170803f0ca40b9818b08a200848ec90ab02fe007c0688023214a233c46888d3117222cc43480250092045c86780c5079d01263d8928e804b05cc8ec817f215611bc08380df022e3d4c22587b106d60dbc1d9811280471d64003401f80420ca40c59727003a1ef48ec817f02e6114401288cf11724edc00f83c080430ca40108023080e036c0c58173004a233cb93801d0f7a42ac078951d026100960b990a50315008e13d802103160ca401183fd004a01543fa8049001d01568ab802280931ef40244025a3b205fc06881730316114421d94a50f6a42944698869004a149c053946f0c164e7c37681d2804b062c8ec817f294a1ed40b98451214a233c45c83c106f2234c415886901a210ec500838709ae042400e86052c8e53dc9cf81d302ce1a5c02e8091106e25243d3402386520084201972702e6062c08b90a5119e22e401b801c80430ca40b9802107ee0fbc06881172836007430291d902fe538a010d0cd01b6119c19481f508120dec8ec83d724fa201cab380432492126a00fd553022d001e012800700e9005621f843b021d001e00f804300522b5c0048123000e00549098021004603ac02a8069081e48749ad91fb1d5901a607e81052ac603fa00ac0090029001e0048007002b03d407083290029001e004800708020132011c119002a046a003c00900aa048c0758815088e0d3407b96151d02008c0038e828047106c9f581470045001e12a800702d90086010843f021d007e0218807277e107c01481230e8a09ec0128ad701d6013402a8e95011a0aac14e82a905223a447408dfd1d061aec02e806909fa13fc27b8e8d1d1e3a242de801e80d300c48e3972080ab048c042404d824603ac0428e8680530ca4000802501a2010c403804304ea00040c5804322ae045c1b98001020e05cc21d8451027e01fc3de93ad02763704128817d01d6037438a80991aa64d0a012c04300520004012956f02750096034804300122b5c012804d023605b4228886f023101360218025009a1d7c082404d808600942ec88d110a60134aa380fe804b0714004800102b603f4087843d0112034c0b481a303f60094436834901d6015205ac063112204a2046c0eb1d0a021606a80dd01fd01ee87d83ce80d3484c02140298086484c000806900f6010c0c181c52a9600a4042817280531b5c1028009082e06f48d993bf103a107c014408582fa5524065811680f701a40e2818b001234f2034c80700850126084807e8087035c0008095008602dc0938451296202fa021c0d7024e000402480950086050422a94b102e90126021814101ae049c22a804900f6042c0c8819a8087000404a90cd0216)))) (q (q (ReplayFast.packedGroup 6 0x5240878001000a03e405d40fd852e03f2001c021002a000c23b88d110a6000400280ff0206041e0bb8115009e0a5c0ca410380020014017816926fe0274312954d052e05ea07fc001000a05e40a5804f01df0a5c08140dda022407c0828e46815f3e2c7bf80fb1f2d02ae05581171c9502a671d81052015029600b8132811b0234002409b810e389204bce6f02723952049ce6b1cde044c72f407b829652440b6406b9f2e04ec7bf4037806e01aa005c00b021d01ae70b8e1f01f6386201bc0371f0604147c74037823604ec7be402b8056049c0548e34805738e40099008801f3cb410e802b001e09ec1578299006e024c03581170026407403d8fdf200e1b1c96d933d203e3a9c80c87e3202e392c34f82350e0a0be444287b90b5901ae01b8e2d1c6e391404b87cf1c6a391c72192db267a37fc720806b0fc638fa035c6c900d6087434f82350e0a22144488c650f72098a049c03702423cb419980931c5a38dc71f806b0d9203dc71a92db1bfe278411a40938d9a045c009900723621e0480f4037806e38e408b9012806f041c0938e36801f04c40078037024e045c80993d5203d00de71b8107006d01ee80d87cf203900ae098802b23f2003c03d8127002640249ea9010801f003c03a407b9c6a02a401bce3927aa391a015c6cf1e5a09ec1578299006e38b40158e35015200fc3528e390abe380c03d86f90d4e1aa471f8e43010615747204083843a1b0c03187051126226433492c880f70abc3c08e4680571aac905807b1c7247d46ff802b0ad239041378e3f0eee391a015cdff1c0639ec0a680b9000a2254720802b0ccd01ee8fa92db0abe4cf43bc8dff1c06390471f82352192018a01bc29904f6049c009803700f63f747f0878123e901ee13d8299006e004c093807b20121b3c3c09323201a1f3c8078db902621b3c3c086f90cf64c8c5b4807507ee179c3e5407ba3ea1aac01587590f021ddc9058f2d2046409438286c31d52553c11a40378026049c0988f2d2022409c7f391f525b6157c99e87791d623b740168837106a4464448823500c640ca00bc04100920a5c0b58017004204640b5808908e211ec46788b9021200dc03f401781120014010804308f6233c85a80190232053c02b949100ea056434d86130b5219fc00b91b709a207a4097881880cf1b8c3dd87da8083019c5f6846f008203fc044847b11a620ac43488cf120e11c440480cb01de49f463987b5206205a4312862726d201fc30294f7278e1f6c2eb81d518fa05fc08d8d630426186cb19902e80cf010407f8089164611ec46790b52d7e3254404858b22a231ac04d8c7c808301d40448b2301fe019c5f6807b27fa20340208c6a80f7022407f84711012162ca55406780ea11c4044847b119e22e423790cd2e4e476463e807f02fe4edc0658c72808303fc21d812d03763252015c6ab2501006e0e180dd18c5003e00780a51022006a00fc0db0129006e0f386650149003e0a9813f003e006c00780a503b6079c0f081c5010605046c88ef71f423c74020812117ba00ac60f4041acd64982015c15508f623544698f5d113620ac03d8289050e0c24033819900ce055442f886310b2225c6e187d70776099200fc0a503ce007c28a8662803f02940f3801f0036396a00fc0a503ce1484331400f8126007c007802b008e02940ed81e703c2495c93b938f23721994053813d10620102015c047014a01cc9c480ae801f024c05281e70056027c0078dbd0cc500ae0a9801b81261c02007c01f012602940ed81e72712027c1f4800f00fe05440b1855f0036174c09c8f14803701cc057802b07d2003c4b08f1b1d9e3d1c0a38e8f031a064c05c821f0686006a04fc15f1f1e3e8407b8f82803f0784052809303ce007c0a9870102ce3e847c180a9013e3e5a0b3c1e1014a024c0f3801f02a61c0404f816382c604a409c8f9482c73e0406f8f7e813f07140f081e70b9a027c0ed966a813f35a46c18d91013e363200fc047003d057e0af811302723df20afcf8d01f63e020a9c0a503ce4e920a8cfa10ba63c72049c0930149050606e80db17c104fe0ed91d8814b04fc1fa8141014a001414b8d6306de02320a0c13f2c5605020a3c9612cee09fa0a0c13f07ea000403f81e70242358c0d081f8827f04fc0108400827f000400280070eb206a2048c4d70121004e27a8012827713dc009413989e6004a09ac57b002504c63058012825f161c009412b89e2004a094c4ef0025049e27d801282431804009411b89d6004a08bc4e90025044e273801282231394009410b89c6004a083c4e10025041626f801281f7137400940f789b6004a07ac4d9002503b627f801281c313f400940df89f2004a06ec6ef0025036e374801280a7551c02940d78e2a069a00bc00d002d018e031812881a351b401040cb8a160082058c43703e1005e00b80b0819320343fe40c78fba1ed43d09658818b1aac03b40bd804e46a205bc06d00fd02a6276801280f70d9c0b7836c80af05a422c818300f6189402b407b80f604ac3e78362814f0b6c9f7807e8147006400240418082393a043c087002502660f981c100e9022e2bc80128113140c000402180020082042c0130f563e2202ec001000900be017921300ab0064405802f8012043c017845308aa06ac088402f8012043ca588118805322248b140238116) (ReplayFast.packedGroup 6 0x157c2ae8ee3225642347e992dd1126225c88c80311076247c01682d101d63ada082c0ed01c201a48408d952e0503de37080f701c24174010906881f71b3c00040658d960002009c0650026422c09d906281e303c483d90570276397a078c0f101f6046c72a40f19cde041483340e582ba0392073c02722c503962af85e912c5037601e809905564f5206cc6cf019b012400040cb8002017c45340c98002017c3f3400383ba000a063c0c7000501a603480028187032400140c1823e000a05bc573000502c62918002814b185400140a38b16000a04ec50d0005025e1dc800281234cdc001408da2b2000a045d19d0005020eb6d800280f74694001406da6d2000a033d3b3000501768da800280af469c00140558c3a000a029c80d0005013e404800280872044001403f8b1e000a01ec665000500d63318002805f198400140218cbe000a00cc1272111005e30d8002802b3c2c00a95cb1c1900560e681cb1dd1002e33380028013183c0014007801e019c02540018e02000437c400592be0034936400380ba000c909800700070ca400281230012030410b80028013048c00180050106056c22b804300aa0e1c00a80190246042416d81330f7a03542c0864506e600d410080f1007a21b2002c005004211c400c8123002a11ec46888531bd2042416d847b119e22e44688119002e023416880d3016211449db9555005d001623881230007001400480150006028c01f82db001604740cf88cf296242d4036814e807f000c0028009008616a401f810f0292056c099805701aa014c09b88730c26214422280e70a3203c4060968d0eae07a431e90e6807f001400185a90012005408e819f11a252c44298119014a0b44069803f013a013c0758d4f00ea058401794a30c26171cb4680e480db002403d823d02d5019e045800f0129004e076801320cd019604b8e6a80bf1c040008944809702dc02580910129012e002805f161201b45aa84550e9e234c4158809009601d48b0801d2e7a2d2c8d787b5266e0192025c0051012012c0e7405f80be2d54291800480bf11bc002805f07a62c8a02fc067012a11bc02f80cb167d02de0688b3e81230014024880d0cce0012033d6990009017e02f846f000a202440087b503ba01d4a1988d3105600144048439131205140b480cd01b24da405b860501860604032886b0fb6061c2c686eb106e024202fc46f000a1054229845116662d2c9fe90cd012a01d4183880900be468c8a887b50da61f0c50a90310e661d3405b81b308f6033431486050186060446888d311b207b40638955030e227c41587150d62186c3d1961700ce1c1c33a906281af3c942e9907e815302a44048004815302a400e9369000902a6054806d163d02ee29680010e0102a60548b1b000a112c05d83a7163902ee0548b1b060a2c0423780ca815302a405d8aec815318140548b1d0f7a062406140bb83ba0012036c06d000902a600280a915da18140b48e97160220248d787b50786030a054c005219a2c044048d630c3a46bc04a86610f6a1d3c469882b0b1e0192024c5950091001e3ac8003000d02360b580838652000a01fc0bb2c3900ce4b0808c801f04bc09a80be80031bd40548001001e1ab435586a70d521a4c13d904d1fa240ec823803f200a0ab414a8e491fde041481e855f0aba3b7c04190488003044c00780010066197c7b6403380021aa437a800f0d56035c01982ad1ffa165c090899505b500ce37a800f0d5600ca06bc663000302a437986f5000102a600781131ed900ce7b78e1500263da2015c55d211d003e15581131eb21bcc37a800f000300042d0400f8dea1aac35682af055600ac2af800f0cbe0372007c00f01524052015c6ad05563cb414c82af0d561a9c35486f30dea1a4c13d802b07fe04e401980750b2e197c43f8f5f01ae021c709413980561a9c35486f3027a12143f9402b8d5a0aac79686a904f604e4010802b0006100c0e281df03ca3d8c788803b1ddd04f600c8165000904e609c82ab02263d6209cc02b0556197c7b3402b8d5a0aac7968299055e1aac35386a90dea1a4c13d802b0067003c8168fe3205238ec8058033020a405476d80830aba40aa089c1130de61bd405f813501120252096c12b1c4104560208c8682271bd4097805d0d4e1aa440487ea818f202406d847b11a620ac06387da820f04ac7c140d18f62034202fc80900bd040e08181070226046c73441079cba03b483a41039cda422408b907881ff38947c481051f2503f673a907d020a41a207cc0f71cd2394c09c8e6c81ef03dc83080ed20c903de09d8013211103d607a8e5d1cd203dc72940f581ea418408b905481eb004c082907481df046c70d406b80d6386a067d08120de5ae479340af9f123ebc0948f9e805700ac8059021025638ea046d6a524461172026c0af009a3e0c07a8f8e809b04a40858f7c805f033c437817a800700bc0008d63000a000c14b836f07ee0132017c001052e0232001c003042e00040028021000600bc07c814b032e285406980ee81f345ac46790b52be601fcb5f807480cb036c09087da805f04dc0a4810f005e57cc0ab402f8c0a0614aaf80c28007358c0108043000600bc03280fc805f53ac002941b08f623444698869020e53ac002801905b647640bf93c7005d02ee0b4802e8007010c01080030182)) (q (ReplayFast.packedGroup 6 0x10c0004005800200140fa92a5016e156c00540058122003c0e2806d017a0012007c0150122003c2df80450002110c00383f92bc20134019802e802b0244004800f80b604c4735800d801a00fc02b800d8002006c0e28063002a003c02196cd00ce003200dc001002a071403182ad00360714016401b8036023200ac1c5000200b400a8043011a011400dd4b9251a00c200ac1c5001e00b4033806300020fcc00d848b038a018c038829b0096011c026400f81620006011801500aa1814007805f00b600740e2800f002a0154302805b00ca013c02880270002007a00ac00f014a005200fc03d0092010401b401d80d23892000c0010da2014c01580051c4a019c014806f003e0094153846707c60164050400f838a008c098805b007600f4010801d001e3acc0328e60803b008401d803d0046016c09881c50039008601d803d004607140358021007101ae007805b038a386c032802680d3386c0108e1c80a3036c7d780db1f42008406d805f1f2d009e0078e9b1d1a01d402d8131004200767478e1d00a2050a00ac01d004e0052022c027008900a6044802880cf0224073402d811200b200dc08900350006013800080cb0224413400f804e003c00e4061804e02ea02fc12f0039016e043801c80b30224ac44055811201fa029c02700bd0146044957480970224056404981a6007201ec0d5003900ee01380be8073022400e807500163a6c01f88270135007619480030112013c01d809101462cbc03a81310072007401380890076034459e804f0096025432281b1135a2c1c5258b1e8077009c0448067012a005c2fc80c68073013c036402580060092015c02b0e0100de044808f0bbe012a018c3e9009900361f9800c805f01540de8017000900ae0248058804b022428b4015811216a400481c5010e04c406d802d0196399a002c025002a00140e28f7b13b23d9a012c00300e900560448005002a00bc05791bb1ef50056005803d000a51642de87ea800b001402a8015000a015403a800b009200947d780fb01fd0096002800b002617e4370802501e2353429a40258276027200ac5bf00ea004e0308f22800b002c79180390026001400a8e6b211600ac845811b20ee37cc07b8024805739ac08d90771be607442af86d92e063b9403a912b12c213542ae8fd51fea423c01886bf062200da00ac00500723c8c00a809301da045c83d4015802a004cb8180f72256258406780e9005603b47158e7700763822015d09b1fb200ec78740159a9a03b46fc40058072004c00a80510262004c02481d11cd6422c08d808720ee02546ad80050eb600aa01cc03900920744029805b0a36019402f909280b701240644053807201240e88f230ba2032428d40398092074406c80c9065201fc02f8052806f087c02d803700fe55d475c81250172040401c884b031e4a62032c5d50b9e3ca2026c09f009a008404240638166001c0e8405d891200f202cc0070069014e06b9076808b017c03287fc806f015404b402d801220fa011c017010500660118019022203847c740239f1603bc7cb401f81120ab4059401b816601cc93989610089003614982370625001e016800d0012022428d800700aa005c05980370a4e009c00f8e1f0036364402c8f1d00ea008c0c28afe805b002400b870100a601ec3b880c320be01e2006c055002e02240598069010e0034380807b0f0a384a006c055002e02240598069010e34e40038e17001200dc70f8527025201ac01080591c1601740064027809201ea00dc10700d500460108e24800f004402980170022008402a8089016601d40038e1b0e02021c00f8f968033387c0858e188023002c2d985bd0fd61fbc3588425089a18fc38580490e61003600d8185028100160028019001a040c0109099023641f2006c00d000a03d401080fc801b1aac006801100ee020403a4011801a001400c806325b6059489580c5005a00f406e93d501560c041ff80a901aa0452006c0550b7e1aac6ca80e30022003403481d71ee645e400481bf004e0f440e44063a5b63a4a00cc0050032040c7348e5d02ca018c36680cc80c73ecc04585cf014d00b606280988033008473a4005800a00b425380f90032365402c85570b6e02d202cc07d00d204340e280e4805b1b3c0668019800a00640968e64803300140958f98800b00b46ca80190aae01648968d9501ee44ac2af855d12c2001407980cf00c5016600c8049005a03ec83240199f0a01640168d95003244b46ca8005210618fc09385b3211100668958059005a15942b1801912c2001484180f3024e42242de85bf00c73f5c77390951fee425c7868063219236b200cc54100b200b426880090182006484140c1818249b202cc02d1b2a394c73686ab097200344af912d0012155c01a402d9b2a00b472980591cd2037c73280eb1ce603de2ab913881d701643e98e68819f155c2dd405980b2178c2df80b583ae01a202cc6e112c238bc6ca912b0b7e38a40798e070b7a16cc9938e730c7e38146d68563110a02d4738402d9b2a038407b802d004601640758961225616fc2de85b3021a3c240e380e101da12ec6ca8ff11e62421c06793271b5a1b547708885210a224496e40eb805a178c2df81d680b303dc01680e101da42046ca85570b760202016c0e101da1b8403481d1210204144b080591fe6) (q (ReplayFast.packedGroup 2 0x182002c00f0012001c002800d000207140de80430025003e04b8000801700042308007038a18e42d490dc800f0004005800f002e001c1f9805b001a3852007c005001a000402e81c08017000400783f3000e00d401f800d00020fcc003800a801f001400681c1002e016c719400b8262016c70e4005800a) (ReplayFast.packedGroup 1 0xc03a800f002e000400292a503ea003c006805b00164c9c00380110031001e000800508c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34770 : (runProg 6 (evenMask 217) (s34770,get4 s34770 0) p34770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h28 h60 h64 h80 h102 h103 h106 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34770 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7638 u24 24) u28 28),(R u1 Z3 1)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4236,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1461 u124 124),Z5231,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u60 Z2250 60),Z6725,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z139,Z3465,Z7798,Z139⟩,⟨Z999,Z4452,Z999,Z999⟩,⟨Z1641,Z5449,Z1641,Z1641⟩,⟨(R u113 Z2511 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3689,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1144,Z4769,Z1144,Z1144⟩,⟨Z1839,(R Z5663 u102 102),Z1839,Z1839⟩,⟨(R Z2679 u124 124),(R Z7203 u24 24),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z516,Z4006,Z516,Z516⟩,⟨(R u93 Z1292 93),Z4932,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2046,(R (R (R Z6307 u16 16) u28 28) u80 80),Z2046,Z2046⟩,⟨Z2883,(R (R Z7446 u16 16) u80 80),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3321,(R Z7660 u24 24),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4298,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1485 93),Z5263,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2286,(R (R Z6788 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨Z183,Z3530,Z183,Z183⟩,⟨Z1028,(R Z4519 u102 102),Z1028,Z1028⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5509,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6952,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z347,Z3763,Z347,Z347⟩,⟨Z1179,Z4803,Z1179,Z1179⟩,⟨Z1857,Z5738,Z1857,Z1857⟩,⟨Z2757,(R (R Z7305 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z542,Z4036,Z542,Z542⟩,⟨Z1346,(R Z4970 u102 102),Z1346,Z1346⟩,⟨(R Z2082 u102 102),(R (R Z6343 u16 16) u80 80),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2946,(R (R Z7468 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,(R Z7716 u28 28),(R u65 Z62 65)⟩,⟨Z923,Z4353,Z923,Z923⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5335,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2331 45),(R Z6825 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3578,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1050 29),Z4567,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1787 u39 39),(R Z5542 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z391,Z3823,Z391,Z391⟩,⟨Z1230,Z4832,Z1230,Z1230⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5983 u24 24),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u127 Z2818 127),(R (R (R Z7412 u16 16) u28 28) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z563,Z4099,Z563,Z563⟩,⟨(R Z1383 u28 28),Z5006,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u106 Z2182 106),(R Z6506 u28 28),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3037 127),(R Z7489 u24 24),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3427,Z7749,(R u1 Z99 1)⟩,⟨Z959,Z4399,Z959,Z959⟩,⟨(R u93 Z1582 93),Z5403,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2482 u110 110) u111 111),Z6856,(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩⟩,⟨⟨Z276,Z3635,Z276,Z276⟩,⟨(R Z1121 u24 24),Z4675,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1823,Z5603,Z1823,Z1823⟩,⟨Z2628,Z7147,Z2628,Z2628⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨Z1246,Z4863,Z1246,Z1246⟩,⟨(R u103 Z2013 103),(R (R Z6111 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2852,(R (R (R Z7430 u16 16) u24 24) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z605,Z4208,Z605,Z605⟩,⟨Z1407,Z5204,Z1407,Z1407⟩,⟨Z2223,Z6591,Z2223,Z2223⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7570 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 (R u126 Z3293 126) 127),(R Z7644 u24 24),(R u1 Z16 1)⟩,⟨(R (R Z746 u13 13) u16 16),Z4254,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1465 u124 124),Z5241,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 Z2261 60),(R Z6763 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z160,Z3491,Z7818,Z160⟩,⟨(R (R Z1015 u24 24) u28 28),Z4471,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1650,Z5458,Z1650,Z1650⟩,⟨(R u113 Z2516 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z332,Z3719,Z332,Z332⟩,⟨Z1148,(R Z4775 u102 102),Z1148,Z1148⟩,⟨Z1845,(R Z5675 u102 102),Z1845,Z1845⟩,⟨(R u113 Z2708 113),Z7267,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z522,(R Z4013 u102 102),Z522,Z522⟩,⟨Z1315,Z4947,Z1315,Z1315⟩,⟨Z2050,(R (R Z6315 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2888,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,(R Z7668 u24 24),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4322,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),Z5272,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z6801,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z187,Z3536,Z187,Z187⟩,⟨Z1032,Z4531,Z1032,Z1032⟩,⟨(R Z1733 u42 42),Z5516,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2550 113),(R Z6974 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z360,Z3774,Z360,Z360⟩,⟨Z1184,Z4809,Z1184,Z1184⟩,⟨Z1861,(R Z5756 u102 102),Z1861,Z1861⟩,⟨(R u126 Z2771 126),(R Z7382 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z546,Z4062,Z546,Z546⟩,⟨Z1354,Z4979,Z1354,Z1354⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6358 u28 28),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u126 (R u106 Z2978 106) 126),(R (R Z7474 u16 16) u80 80),(R u126 (R u106 Z2978 106) 126),(R u126 (R u106 Z2978 106) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R (R Z7729 u28 28) u64 64),(R u65 Z66 65)⟩,⟨Z930,Z4370,Z930,Z930⟩,⟨(R u93 Z1531 93),Z5348,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),(R (R Z6838 u28 28) u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z247,Z3594,Z247,Z247⟩,⟨(R u93 Z1077 93),Z4575,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1796 103),(R Z5554 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2591 49),(R (R (R Z7071 u16 16) u28 28) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3843,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1234,Z4839,Z1234,Z1234⟩,⟨Z1940,Z6006,Z1940,Z1940⟩,⟨(R u103 Z2823 103),(R (R Z7417 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z569,Z4107,Z569,Z569⟩,⟨Z1388,Z5015,Z1388,Z1388⟩,⟨(R (R u106 Z2187 106) u110 110),Z6538,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3044 127),(R Z7505 u24 24),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3434,(R Z7762 u64 64),(R u1 Z103 1)⟩,⟨Z969,Z4403,Z969,Z969⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5420,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6864,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R Z296 u102 102),Z3642,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1127,Z4695,Z1127,Z1127⟩,⟨Z1827,Z5613,Z1827,Z1827⟩,⟨(R u60 Z2645 60),(R Z7187 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u14 Z471 14),Z3975,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1250,(R Z4872 u102 102),Z1250,Z1250⟩,⟨(R u103 Z2022 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7434 u16 16) u28 28) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4212,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1411,Z5211,Z1411,Z1411⟩,⟨Z2230,Z6630,Z2230,Z2230⟩,⟨(R u126 Z3202 126),(R Z7580 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3300 127),(R (R Z7651 u24 24) u64 64),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),Z4270,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1472 29),Z5248,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u106 Z2270 106),(R (R Z6780 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z164,Z3498,(R Z7831 u64 64),Z164⟩,⟨Z1020,Z4495,Z1020,Z1020⟩,⟨(R Z1656 u80 80),Z5468,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2521 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3733,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1167,Z4786,Z1167,Z1167⟩,⟨Z1849,Z5698,Z1849,Z1849⟩,⟨(R u113 Z2720 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z529,Z4026,Z529,Z529⟩,⟨(R Z1329 u28 28),Z4955,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u103 Z2062 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2892,(R (R Z7459 u16 16) u80 80),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,(R (R Z7677 u24 24) u64 64),(R u1 Z38 1)⟩,⟨Z900,Z4328,Z900,Z900⟩,⟨(R u93 Z1496 93),(R Z5281 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2306 45),(R Z6817 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z191,Z3563,Z191,Z191⟩,⟨Z1036,Z4536,Z1036,Z1036⟩,⟨(R Z1737 u42 42),(R Z5523 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2554 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3800,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1195,Z4816,Z1195,Z1195⟩,⟨Z1865,(R Z5802 u102 102),Z1865,Z1865⟩,⟨(R Z2783 u102 102),(R (R Z7403 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z551,Z4077,Z551,Z551⟩,⟨Z1358,Z4986,Z1358,Z1358⟩,⟨(R u109 Z2122 109),(R Z6403 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 (R u106 Z2991 106) 126),(R (R Z7479 u16 16) u80 80),(R u126 (R u106 Z2991 106) 126),(R u126 (R u106 Z2991 106) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,Z7734,(R u65 Z70 65)⟩,⟨Z934,Z4378,Z934,Z934⟩,⟨(R u29 Z1554 29),(R Z5364 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2446,Z6842,Z2446,Z2446⟩⟩,⟨⟨(R u14 Z258 14),Z3615,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1095,(R Z4601 u102 102),Z1095,Z1095⟩,⟨(R u103 Z1808 103),Z5577,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2605 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3855,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1238,Z4845,Z1238,Z1238⟩,⟨Z1947,(R (R Z6043 u16 16) u80 80),Z1947,Z1947⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4195,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1392,(R Z5024 u102 102),Z1392,Z1392⟩,⟨Z2198,Z6559,Z2198,Z2198⟩,⟨(R u60 Z3060 60),(R (R Z7521 u28 28) u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3454,(R Z7775 u64 64),(R u65 Z117 65)⟩,⟨Z983,Z4426,Z983,Z983⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨(R u49 Z2497 49),Z6874,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z300,Z3649,Z300,Z300⟩,⟨Z1133,Z4738,Z1133,Z1133⟩,⟨Z1831,Z5638,Z1831,Z1831⟩,⟨Z2651,(R (R (R Z7191 u16 16) u28 28) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u106 Z489 106),Z3984,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1254,Z4922,Z1254,Z1254⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6234 u16 16) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2872,(R (R (R Z7438 u16 16) u28 28) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R Z616 u80 80),(R Z4219 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1442,Z5217,Z1442,Z1442⟩,⟨(R Z2237 u111 111),Z6647,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),Z7607,(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R Z7656 u24 24),(R u65 Z25 65)⟩,⟨(R Z776 u111 111),(R Z4278 u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u29 Z1477 29),Z5254,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2277,(R (R Z6784 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z173,Z3506,(R Z7836 u64 64),Z173⟩,⟨Z1024,Z4515,Z1024,Z1024⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5477 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z343,Z3759,Z343,Z343⟩,⟨(R Z1172 u24 24),Z4794,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1853,Z5713,Z1853,Z1853⟩,⟨Z2746,(R (R Z7299 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z534,Z4031,Z534,Z534⟩,⟨Z1336,Z4962,Z1336,Z1336⟩,⟨(R u103 Z2066 103),(R (R Z6335 u16 16) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u113 Z2921 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,(R Z7694 u28 28),(R u1 Z42 1)⟩,⟨Z908,Z4347,Z908,Z908⟩,⟨(R u29 Z1502 29),Z5316,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),(R Z6821 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3572,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1040,(R Z4553 u102 102),Z1040,Z1040⟩,⟨(R Z1761 u102 102),(R Z5533 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2558 113),(R Z7021 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z383,Z3813,Z383,Z383⟩,⟨Z1199,Z4822,Z1199,Z1199⟩,⟨Z1869,(R (R Z5970 u16 16) u80 80),Z1869,Z1869⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z7407 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z559,Z4083,Z559,Z559⟩,⟨Z1375,Z4997,Z1375,Z1375⟩,⟨(R u106 Z2170 106),(R Z6454 u24 24),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3003 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3413,Z7741,(R u1 Z89 1)⟩,⟨Z953,Z4384,Z953,Z953⟩,⟨(R u29 Z1565 29),Z5376,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6849,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u14 Z264 14),Z3619,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1117 u24 24),(R Z4606 u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1819,Z5594,Z1819,Z1819⟩,⟨(R u113 Z2615 113),(R Z7110 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3863,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1242,Z4854,Z1242,Z1242⟩,⟨(R u103 Z2006 103),Z6070,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2840,(R (R (R Z7426 u16 16) u24 24) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z594,Z4200,Z594,Z594⟩,⟨Z1401,Z5047,Z1401,Z1401⟩,⟨Z2211,Z6575,Z2211,Z2211⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7556 u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3460,Z7782,(R u65 Z127 65)⟩,⟨Z988,(R Z4434 u102 102),Z988,Z988⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5443,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z308,Z3660,Z308,Z308⟩,⟨Z1139,Z4745,Z1139,Z1139⟩,⟨Z1835,(R Z5654 u102 102),Z1835,Z1835⟩,⟨(R Z2675 u124 124),(R (R Z7197 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u106 Z501 106),Z3994,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u29 Z1267 29),Z4926,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2042,(R (R Z6298 u16 16) u80 80),Z2042,Z2042⟩,⟨Z2878,(R (R (R Z7442 u16 16) u28 28) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4232,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1450,Z5224,Z1450,Z1450⟩,⟨Z2242,(R Z6670 u64 64),Z2242,Z2242⟩,⟨(R u127 Z3246 127),(R Z7622 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7639 u24 24) u28 28),(R u1 Z7 1)⟩,⟨(R u14 (R Z696 u13 13) 14),Z4238,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1462 u124 124),Z5236,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2251,(R Z6736 u24 24),Z2251,Z2251⟩⟩,⟨⟨Z141,Z3467,Z7803,Z141⟩,⟨Z1005,Z4455,Z1005,Z1005⟩,⟨Z1643,Z5450,Z1643,Z1643⟩,⟨(R u113 Z2513 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z328,Z3690,Z328,Z328⟩,⟨Z1145,Z4770,Z1145,Z1145⟩,⟨Z1840,Z5667,Z1840,Z1840⟩,⟨(R Z2680 u124 124),(R Z7216 u28 28),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z518,Z4007,Z518,Z518⟩,⟨(R u93 Z1293 93),Z4933,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2047,(R (R Z6310 u16 16) u80 80),Z2047,Z2047⟩,⟨Z2884,(R (R Z7447 u16 16) u80 80),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3323,(R Z7662 u24 24),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4314,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1486 93),Z5264,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2293 u124 124),(R (R Z6791 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z184,Z3531,Z184,Z184⟩,⟨Z1029,(R Z4520 u102 102),Z1029,Z1029⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5510,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6953,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z353,Z3764,Z353,Z353⟩,⟨Z1180,(R Z4804 u102 102),Z1180,Z1180⟩,⟨Z1858,Z5739,Z1858,Z1858⟩,⟨(R u126 Z2762 126),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z543,Z4054,Z543,Z543⟩,⟨Z1347,Z4973,Z1347,Z1347⟩,⟨Z2083,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2083,Z2083⟩,⟨(R u60 Z2950 60),(R (R Z7469 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3378,(R (R Z7717 u28 28) u64 64),(R u65 Z63 65)⟩,⟨Z924,Z4354,Z924,Z924⟩,⟨(R u93 Z1527 93),Z5341,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6826 u24 24),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3579,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1057 29),Z4568,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1788 u39 39),Z5546,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z392,Z3827,Z392,Z392⟩,⟨Z1231,Z4833,Z1231,Z1231⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5986 u28 28),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2819 103),(R (R Z7414 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z564,Z4100,Z564,Z564⟩,⟨(R Z1384 u28 28),Z5007,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6510 u28 28),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u127 Z3038 127),Z7496,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3428,(R Z7753 u64 64),(R u1 Z100 1)⟩,⟨Z960,Z4400,Z960,Z960⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5404,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),Z6857,(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩⟩,⟨⟨Z285,Z3637,Z285,Z285⟩,⟨Z1122,Z4676,Z1122,Z1122⟩,⟨Z1824,Z5604,Z1824,Z1824⟩,⟨(R u60 Z2633 60),Z7153,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u14 Z460 14),Z3881,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1247,Z4864,Z1247,Z1247⟩,⟨(R u103 Z2015 103),Z6114,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7431 u16 16) u24 24) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z606,Z4209,Z606,Z606⟩,⟨Z1408,Z5208,Z1408,Z1408⟩,⟨Z2224,Z6595,Z2224,Z2224⟩,⟨(R u126 Z3195 126),(R Z7571 u24 24),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u126 Z3294 126) 127),(R Z7645 u24 24),(R u1 Z18 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z4258,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1468 29),Z5242,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2262 60),(R (R Z6764 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z161,Z3493,(R Z7822 u64 64),Z161⟩,⟨Z1016,Z4472,Z1016,Z1016⟩,⟨(R Z1653 u80 80),Z5459,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2517 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3722,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1160,Z4778,Z1160,Z1160⟩,⟨Z1846,(R Z5676 u102 102),Z1846,Z1846⟩,⟨(R u113 Z2713 113),(R Z7277 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z524,(R Z4014 u102 102),Z524,Z524⟩,⟨Z1316,Z4952,Z1316,Z1316⟩,⟨(R Z2053 u39 39),(R (R Z6318 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2889,(R (R Z7453 u16 16) u80 80),Z2889,Z2889⟩⟩⟩,⟨⟨⟨Z35,Z3333,(R Z7669 u24 24),Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z4323,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),Z5273,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2300 45),(R Z6805 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z188,Z3538,Z188,Z188⟩,⟨Z1033,Z4532,Z1033,Z1033⟩,⟨(R Z1734 u42 42),Z5517,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2551 113),(R Z6975 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z366,Z3793,Z366,Z366⟩,⟨Z1186,Z4813,Z1186,Z1186⟩,⟨Z1862,(R Z5757 u102 102),Z1862,Z1862⟩,⟨Z2773,(R (R Z7398 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z547,Z4066,Z547,Z547⟩,⟨Z1355,Z4980,Z1355,Z1355⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6359 u28 28),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u126 Z2979 126),(R (R Z7475 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3388,(R Z7730 u28 28),(R u65 Z67 65)⟩,⟨Z931,Z4374,Z931,Z931⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5352,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2395 45),Z6839,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u14 Z249 14),Z3595,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1082 93),Z4576,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1797 103),(R Z5555 u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2602 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3847,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1235,(R Z4840 u102 102),Z1235,Z1235⟩,⟨Z1943,Z6015,Z1943,Z1943⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7418 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z574,Z4190,Z574,Z574⟩,⟨Z1389,Z5016,Z1389,Z1389⟩,⟨(R (R u106 Z2188 106) u110 110),Z6542,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R Z3049 u124 124),(R Z7506 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3437,Z7769,(R u1 Z104 1)⟩,⟨Z971,Z4404,Z971,Z971⟩,⟨(R u93 Z1593 93),(R Z5422 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R Z6868 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3644,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1128,Z4734,Z1128,Z1128⟩,⟨Z1828,(R Z5619 u102 102),Z1828,Z1828⟩,⟨(R u60 Z2646 60),(R (R Z7188 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u14 Z476 14),Z3976,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1251,Z4889,Z1251,Z1251⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6187 u24 24),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2867,(R (R (R Z7435 u16 16) u28 28) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z613 u80 80),Z4215,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1412,Z5212,Z1412,Z1412⟩,⟨Z2231,Z6631,Z2231,Z2231⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z7582 u28 28),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3304 126),(R Z7652 u24 24),(R u65 Z22 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4271,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1473 29),(R Z5249 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2272 106),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z165,Z3500,(R Z7832 u64 64),Z165⟩,⟨Z1021,Z4496,Z1021,Z1021⟩,⟨(R Z1657 u80 80),Z5469,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2522,(R (R Z6941 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z340,Z3735,Z340,Z340⟩,⟨(R Z1169 u24 24),Z4788,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1850,(R Z5708 u102 102),Z1850,Z1850⟩,⟨(R Z2731 u125 125),(R (R (R Z7296 u16 16) u28 28) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z530,Z4027,Z530,Z530⟩,⟨(R Z1330 u28 28),(R Z4957 u102 102),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u103 Z2063 103),(R (R Z6327 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2893,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3341,(R Z7678 u24 24),(R u1 Z39 1)⟩,⟨Z901,Z4331,Z901,Z901⟩,⟨(R (R u93 Z1499 93) u125 125),Z5298,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2307 45),(R (R Z6818 u24 24) u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z192,Z3564,Z192,Z192⟩,⟨Z1037,Z4538,Z1037,Z1037⟩,⟨(R u106 Z1752 106),Z5526,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2555 113),Z7009,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3801,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1196,(R Z4817 u102 102),Z1196,Z1196⟩,⟨Z1866,(R Z5803 u102 102),Z1866,Z1866⟩,⟨Z2787,(R (R Z7404 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z555,Z4078,Z555,Z555⟩,⟨Z1359,Z4987,Z1359,Z1359⟩,⟨(R u106 Z2164 106),(R Z6406 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 Z2992 106),(R (R Z7481 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3397,Z7735,(R u65 Z71 65)⟩,⟨Z936,Z4379,Z936,Z936⟩,⟨(R u29 Z1555 29),Z5367,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u64 64),Z6843,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u14 Z261 14),Z3616,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1101,(R Z4602 u102 102),Z1101,Z1101⟩,⟨(R u103 Z1809 103),Z5587,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2612 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3858,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1239,Z4849,Z1239,Z1239⟩,⟨Z1948,(R Z6055 u24 24),Z1948,Z1948⟩,⟨(R u127 Z2831 127),(R (R (R (R Z7423 u16 16) u24 24) u28 28) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4196,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1394,(R Z5025 u102 102),Z1394,Z1394⟩,⟨Z2199,Z6563,Z2199,Z2199⟩,⟨(R u60 Z3066 60),Z7547,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3455,Z7776,(R u65 Z118 65)⟩,⟨Z984,Z4427,Z984,Z984⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5434 u102 102),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2499 49),Z6875,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z302,Z3651,Z302,Z302⟩,⟨Z1134,Z4739,Z1134,Z1134⟩,⟨Z1832,Z5639,Z1832,Z1832⟩,⟨Z2667,(R (R Z7192 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u106 Z495 106),Z3986,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1255 29),Z4923,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6238,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2873,(R (R (R Z7439 u16 16) u28 28) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R Z617 u80 80),(R Z4220 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1444,Z5218,Z1444,Z1444⟩,⟨(R Z2238 u111 111),(R Z6650 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),Z7613,(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R Z7657 u24 24),(R u65 Z26 65)⟩,⟨Z830,Z4294,Z830,Z830⟩,⟨(R u29 Z1479 29),Z5258,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u106 Z2279 106),(R (R Z6785 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z174,Z3512,(R Z7841 u64 64),Z174⟩,⟨Z1025,Z4516,Z1025,Z1025⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5494,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3760,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1173 u24 24),Z4800,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1854,(R Z5719 u102 102),Z1854,Z1854⟩,⟨Z2747,(R (R Z7300 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨Z536,Z4032,Z536,Z536⟩,⟨Z1341,Z4966,Z1341,Z1341⟩,⟨Z2074,(R (R Z6338 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u113 Z2933 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R (R Z7696 u28 28) u64 64),(R u1 Z43 1)⟩,⟨Z920,Z4350,Z920,Z920⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5322,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2324 109),(R Z6822 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z218 u13 13),Z3574,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1041,(R Z4554 u102 102),Z1041,Z1041⟩,⟨Z1765,Z5536,Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z7022,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z385,Z3816,Z385,Z385⟩,⟨Z1200,Z4826,Z1200,Z1200⟩,⟨Z1870,(R (R Z5971 u16 16) u80 80),Z1870,Z1870⟩,⟨(R Z2810 u39 39),(R (R Z7409 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z560,Z4084,Z560,Z560⟩,⟨Z1380,Z4998,Z1380,Z1380⟩,⟨(R u106 Z2171 106),(R (R Z6491 u24 24) u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3007 60),(R (R Z7486 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3417,Z7742,(R u1 Z90 1)⟩,⟨Z954,(R Z4386 u102 102),Z954,Z954⟩,⟨(R u29 Z1567 29),Z5377,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6850,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u14 Z265 14),Z3620,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1118 u24 24),(R Z4607 u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1820,Z5598,Z1820,Z1820⟩,⟨(R u113 Z2616 113),(R Z7111 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3864,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1243,Z4855,Z1243,Z1243⟩,⟨(R u103 Z2007 103),Z6078,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2841,(R (R (R Z7427 u16 16) u24 24) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z599,Z4202,Z599,Z599⟩,⟨Z1402,Z5197,Z1402,Z1402⟩,⟨Z2212,Z6578,Z2212,Z2212⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z7567 u24 24) u28 28),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3462,(R Z7786 u64 64),(R u65 Z128 65)⟩,⟨Z989,Z4447,Z989,Z989⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5444,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6889 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z314,Z3672,Z314,Z314⟩,⟨Z1140,Z4746,Z1140,Z1140⟩,⟨Z1836,Z5657,Z1836,Z1836⟩,⟨(R Z2676 u124 124),(R (R Z7198 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u106 Z505 106),Z3996,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1281 93),Z4927,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2043,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2043,Z2043⟩,⟨Z2879,(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4233,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1451,(R Z5226 u102 102),Z1451,Z1451⟩,⟨Z2247,(R Z6707 u64 64),Z2247,Z2247⟩,⟨(R u127 Z3255 127),(R (R Z7635 u24 24) u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R (R Z7642 u24 24) u28 28) u64 64),(R u1 Z11 1)⟩,⟨Z724,Z4239,Z724,Z724⟩,⟨(R Z1463 u124 124),Z5237,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 Z2252 60),Z6743,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z158,Z3488,Z7808,Z158⟩,⟨(R (R Z1011 u24 24) u28 28),Z4469,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1645,Z5454,Z1645,Z1645⟩,⟨(R u113 Z2514 113),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z329,Z3691,Z329,Z329⟩,⟨Z1146,Z4772,Z1146,Z1146⟩,⟨Z1843,Z5668,Z1843,Z1843⟩,⟨(R u49 Z2682 49),(R (R Z7227 u24 24) u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z519,Z4008,Z519,Z519⟩,⟨Z1304,Z4941,Z1304,Z1304⟩,⟨Z2048,(R (R Z6311 u16 16) u80 80),Z2048,Z2048⟩,⟨Z2885,(R (R Z7448 u16 16) u80 80),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,(R Z7663 u24 24),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4317,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1487 93),(R Z5268 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2297 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z185,Z3533,Z185,Z185⟩,⟨Z1030,Z4529,Z1030,Z1030⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5512 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6959 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z354,Z3765,Z354,Z354⟩,⟨Z1181,Z4807,Z1181,Z1181⟩,⟨Z1859,Z5743,Z1859,Z1859⟩,⟨Z2764,(R Z7369 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z544,Z4055,Z544,Z544⟩,⟨Z1348,Z4974,Z1348,Z1348⟩,⟨(R u45 Z2095 45),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u60 Z2961 60),(R (R Z7472 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,(R Z7721 u28 28),(R u65 Z64 65)⟩,⟨Z926,Z4355,Z926,Z926⟩,⟨(R u93 Z1528 93),(R Z5343 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6827 u24 24),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3589,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1070 93),Z4571,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,Z5547,Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z395,Z3829,Z395,Z395⟩,⟨Z1232,Z4834,Z1232,Z1232⟩,⟨Z1936,Z5995,Z1936,Z1936⟩,⟨(R u127 (R u103 Z2821 103) 127),(R (R Z7415 u16 16) u80 80),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨Z565,Z4103,Z565,Z565⟩,⟨(R Z1385 u28 28),Z5008,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6522 u28 28),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u127 Z3042 127),(R Z7500 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3432,Z7754,(R u1 Z101 1)⟩,⟨Z962,Z4401,Z962,Z962⟩,⟨(R u93 Z1590 93),Z5408,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u111 111),Z6858,(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R (R Z2484 u80 80) u110 110) u111 111)⟩⟩,⟨⟨(R Z294 u78 78),Z3639,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1124,Z4679,Z1124,Z1124⟩,⟨Z1825,(R Z5608 u102 102),Z1825,Z1825⟩,⟨(R u60 Z2637 60),(R Z7157 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u14 Z465 14),Z3915,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1248,(R Z4870 u102 102),Z1248,Z1248⟩,⟨(R u103 Z2016 103),(R Z6126 u28 28),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z7432 u16 16) u24 24) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z607,Z4210,Z607,Z607⟩,⟨Z1409,Z5209,Z1409,Z1409⟩,⟨Z2225,(R Z6599 u64 64),Z2225,Z2225⟩,⟨(R u126 Z3197 126),(R Z7572 u24 24),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3298 127),(R Z7649 u24 24),(R u65 Z19 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4260,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1469 29),Z5243,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2264 u42 42),(R Z6778 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨Z162,Z3495,Z7823,Z162⟩,⟨Z1017,Z4493,Z1017,Z1017⟩,⟨Z1654,Z5460,Z1654,Z1654⟩,⟨(R u113 Z2518 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z334,Z3724,Z334,Z334⟩,⟨Z1161,Z4779,Z1161,Z1161⟩,⟨Z1847,Z5693,Z1847,Z1847⟩,⟨(R u113 Z2714 113),Z7278,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z525,(R Z4015 u102 102),Z525,Z525⟩,⟨Z1327,Z4953,Z1327,Z1327⟩,⟨(R Z2055 u39 39),(R (R Z6322 u16 16) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2890,(R (R Z7454 u16 16) u80 80),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3335,(R Z7670 u24 24),(R u1 Z36 1)⟩,⟨Z883,Z4325,Z883,Z883⟩,⟨(R u93 Z1493 93),(R Z5279 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),(R Z6806 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z189,Z3539,Z189,Z189⟩,⟨Z1034,Z4534,Z1034,Z1034⟩,⟨Z1735,Z5521,Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R Z6976 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3794,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1190,Z4814,Z1190,Z1190⟩,⟨Z1863,Z5775,Z1863,Z1863⟩,⟨(R u126 Z2775 126),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z548,Z4068,Z548,Z548⟩,⟨Z1356,(R Z4982 u102 102),Z1356,Z1356⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6378,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u126 (R u106 Z2989 106) 126),(R (R Z7477 u16 16) u80 80),(R u126 (R u106 Z2989 106) 126),(R u126 (R u106 Z2989 106) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3392,(R (R Z7731 u28 28) u64 64),(R u65 Z68 65)⟩,⟨Z932,Z4376,Z932,Z932⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5358,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2435,Z6840,Z2435,Z2435⟩⟩,⟨⟨(R u14 Z255 14),Z3613,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1083 93),(R Z4597 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1798 103),Z5572,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2603 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z402,Z3850,Z402,Z402⟩,⟨Z1236,Z4843,Z1236,Z1236⟩,⟨Z1945,(R Z6026 u64 64),Z1945,Z1945⟩,⟨(R u127 Z2828 127),(R (R Z7419 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z580,Z4192,Z580,Z580⟩,⟨Z1390,Z5017,Z1390,Z1390⟩,⟨Z2189,Z6543,Z2189,Z2189⟩,⟨(R u60 Z3054 60),(R Z7507 u24 24),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3451,Z7770,(R u65 Z115 65)⟩,⟨Z972,Z4406,Z972,Z972⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5426,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2492 49),Z6869,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3645,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1131,Z4736,Z1131,Z1131⟩,⟨Z1829,(R Z5620 u102 102),Z1829,Z1829⟩,⟨Z2647,(R (R Z7189 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R Z483 u42 42),Z3982,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1252,Z4890,Z1252,Z1252⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6190 u28 28),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2870,(R (R (R Z7436 u16 16) u28 28) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R Z614 u80 80),Z4216,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1440,(R Z5213 u102 102),Z1440,Z1440⟩,⟨Z2235,Z6639,Z2235,Z2235⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7586 u28 28),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3305 126),(R Z7653 u24 24),(R u65 Z23 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4274,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1474 29),Z5252,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,(R (R (R Z6782 u16 16) u28 28) u80 80),Z2273,Z2273⟩⟩,⟨⟨Z166,Z3501,Z7833,Z166⟩,⟨Z1022,Z4499,Z1022,Z1022⟩,⟨(R Z1658 u80 80),(R Z5475 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2523 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3756,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1170 u24 24),Z4789,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1851,Z5711,Z1851,Z1851⟩,⟨Z2734,(R (R Z7297 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z531,Z4028,Z531,Z531⟩,⟨(R Z1333 u28 28),Z4960,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u103 Z2064 103),(R (R Z6330 u16 16) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u49 Z2895 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,(R Z7692 u28 28),(R u1 Z40 1)⟩,⟨Z906,(R Z4334 u102 102),Z906,Z906⟩,⟨Z1500,Z5299,Z1500,Z1500⟩,⟨(R u45 Z2309 45),(R Z6819 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z193,Z3566,Z193,Z193⟩,⟨Z1038,Z4539,Z1038,Z1038⟩,⟨(R u106 Z1753 106),Z5527,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2556 113),(R Z7015 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z380,Z3809,Z380,Z380⟩,⟨Z1197,Z4820,Z1197,Z1197⟩,⟨Z1867,(R Z5807 u102 102),Z1867,Z1867⟩,⟨Z2791,(R (R Z7405 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z556,Z4079,Z556,Z556⟩,⟨Z1360,Z4991,Z1360,Z1360⟩,⟨(R u106 Z2165 106),Z6423,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2999,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z87,Z3399,Z7736,Z87⟩,⟨Z941,Z4380,Z941,Z941⟩,⟨(R u29 Z1556 29),Z5368,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u16 16),(R Z6847 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u14 Z262 14),Z3617,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1114,(R Z4603 u102 102),Z1114,Z1114⟩,⟨Z1815,(R Z5589 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1240,(R Z4850 u102 102),Z1240,Z1240⟩,⟨Z1950,(R Z6058 u28 28),Z1950,Z1950⟩,⟨(R u103 Z2832 103),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4198,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1395,Z5042,Z1395,Z1395⟩,⟨Z2209,(R Z6567 u64 64),Z2209,Z2209⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7551 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3456,Z7777,(R u65 Z125 65)⟩,⟨Z985,Z4428,Z985,Z985⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5438,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6877 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z303,Z3654,Z303,Z303⟩,⟨Z1135,Z4740,Z1135,Z1135⟩,⟨Z1833,Z5643,Z1833,Z1833⟩,⟨Z2670,(R (R Z7194 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z499,Z3988,Z499,Z499⟩,⟨(R u29 Z1260 29),Z4924,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2030,Z6270,Z2030,Z2030⟩,⟨Z2875,(R (R (R Z7440 u16 16) u28 28) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4230,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1445,Z5222,Z1445,Z1445⟩,⟨(R Z2240 u111 111),(R Z6651 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3242 127),(R Z7617 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R Z7658 u24 24),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4295,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5259 u102 102),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u106 Z2281 106),(R (R Z6786 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z181,Z3527,(R Z7842 u64 64),Z181⟩,⟨Z1026,(R Z4517 u102 102),Z1026,Z1026⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5495,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6946,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3761,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1175,Z4801,Z1175,Z1175⟩,⟨Z1855,(R Z5720 u102 102),Z1855,Z1855⟩,⟨Z2750,(R (R Z7301 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z539,Z4034,Z539,Z539⟩,⟨Z1342,Z4967,Z1342,Z1342⟩,⟨Z2075,(R (R Z6339 u16 16) u80 80),Z2075,Z2075⟩,⟨(R u113 Z2934 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,(R (R Z7704 u28 28) u64 64),(R u1 Z44 1)⟩,⟨Z921,Z4351,Z921,Z921⟩,⟨(R u29 Z1505 29),Z5327,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),(R Z6823 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1042,(R Z4555 u102 102),Z1042,Z1042⟩,⟨Z1773,Z5537,Z1773,Z1773⟩,⟨(R u49 Z2578 49),(R Z7026 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z386,Z3818,Z386,Z386⟩,⟨Z1228,Z4827,Z1228,Z1228⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨(R u127 Z2815 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z561,(R Z4086 u102 102),Z561,Z561⟩,⟨(R Z1381 u28 28),Z5002,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u106 Z2176 106),(R Z6494 u28 28),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3009 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3422,Z7743,(R u1 Z91 1)⟩,⟨Z957,(R Z4388 u102 102),Z957,Z957⟩,⟨(R u93 Z1580 93),Z5378,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6851,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u14 Z267 14),Z3632,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1119 u24 24),(R Z4608 u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1821,(R Z5599 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1244,(R Z4859 u102 102),Z1244,Z1244⟩,⟨(R u103 Z2009 103),(R Z6099 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2843,(R (R (R Z7428 u16 16) u24 24) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z600,Z4206,Z600,Z600⟩,⟨Z1404,Z5202,Z1404,Z1404⟩,⟨Z2217,Z6579,Z2217,Z2217⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7568 u24 24),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3463,(R Z7790 u64 64),(R u65 Z129 65)⟩,⟨Z992,Z4450,Z992,Z992⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5445 u102 102),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z317,Z3675,Z317,Z317⟩,⟨Z1142,Z4747,Z1142,Z1142⟩,⟨Z1837,Z5658,Z1837,Z1837⟩,⟨Z2677,(R (R Z7200 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R Z506 u78 78),Z3998,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1286 93),(R Z4928 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,(R (R (R Z6303 u16 16) u24 24) u80 80),Z2044,Z2044⟩,⟨Z2881,(R (R Z7444 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4234,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1453,Z5229,Z1453,Z1453⟩,⟨(R u60 Z2248 60),(R (R Z6716 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7636 u24 24) u28 28),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R u126 Z3292 126) 127),(R Z7643 u24 24),(R u1 Z12 1)⟩,⟨(R (R Z745 u13 13) u16 16),Z4240,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1464 u124 124),(R Z5238 u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u60 Z2259 60),Z6759,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z159,Z3489,Z7809,Z159⟩,⟨(R (R Z1014 u24 24) u28 28),Z4470,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1647,(R Z5455 u102 102),Z1647,Z1647⟩,⟨(R u113 Z2515 113),(R (R (R Z6935 u16 16) u28 28) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3716,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1147,Z4773,Z1147,Z1147⟩,⟨Z1844,(R Z5674 u102 102),Z1844,Z1844⟩,⟨Z2705,(R Z7242 u28 28),Z2705,Z2705⟩⟩,⟨⟨Z521,Z4011,Z521,Z521⟩,⟨Z1307,Z4942,Z1307,Z1307⟩,⟨Z2049,(R (R Z6314 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2886,(R (R Z7451 u16 16) u80 80),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,(R (R Z7666 u24 24) u64 64),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4318,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),Z5271,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),(R Z6794 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z186,Z3534,Z186,Z186⟩,⟨Z1031,Z4530,Z1031,Z1031⟩,⟨Z1712,Z5515,Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R Z6973 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z357,Z3773,Z357,Z357⟩,⟨Z1182,Z4808,Z1182,Z1182⟩,⟨Z1860,(R Z5755 u102 102),Z1860,Z1860⟩,⟨(R u126 Z2769 126),Z7372,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z545,Z4058,Z545,Z545⟩,⟨Z1349,Z4975,Z1349,Z1349⟩,⟨(R u45 Z2096 45),Z6350,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2971 u42 42) u62 62),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z2971 u42 42) u62 62),(R (R Z2971 u42 42) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,(R (R Z7726 u28 28) u64 64),(R u65 Z65 65)⟩,⟨Z927,Z4369,Z927,Z927⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5347,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2383 45),(R (R Z6828 u24 24) u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z244,Z3591,Z244,Z244⟩,⟨(R u93 Z1076 93),Z4572,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1791 u39 39),(R Z5553 u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2590 49),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z398,Z3830,Z398,Z398⟩,⟨Z1233,Z4838,Z1233,Z1233⟩,⟨Z1937,Z6003,Z1937,Z1937⟩,⟨(R u127 Z2822 127),(R (R Z7416 u16 16) u80 80),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z567,Z4104,Z567,Z567⟩,⟨Z1386,(R Z5012 u102 102),Z1386,Z1386⟩,⟨(R (R u106 Z2185 106) u110 110),Z6535,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u127 Z3043 127),(R Z7503 u24 24),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3433,(R Z7758 u64 64),(R u1 Z102 1)⟩,⟨Z967,Z4402,Z967,Z967⟩,⟨(R u93 Z1591 93),Z5418,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u111 111),Z6863,(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z2485 u80 80) u110 110) u111 111)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3641,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1125,Z4693,Z1125,Z1125⟩,⟨Z1826,Z5612,Z1826,Z1826⟩,⟨(R u60 Z2639 60),Z7158,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u14 Z470 14),Z3974,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1249,(R Z4871 u102 102),Z1249,Z1249⟩,⟨(R u103 Z2019 103),Z6146,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z611,Z4211,Z611,Z611⟩,⟨Z1410,Z5210,Z1410,Z1410⟩,⟨Z2229,Z6603,Z2229,Z2229⟩,⟨(R u126 Z3199 126),(R (R Z7577 u24 24) u64 64),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3299 127),(R Z7650 u24 24),(R u65 Z20 65)⟩,⟨(R Z750 u13 13),Z4262,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1470 29),Z5247,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2269 106),(R (R Z6779 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨Z163,Z3496,(R Z7829 u64 64),Z163⟩,⟨Z1019,Z4494,Z1019,Z1019⟩,⟨(R Z1655 u80 80),(R Z5464 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2519 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3726,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1166,Z4780,Z1166,Z1166⟩,⟨Z1848,Z5694,Z1848,Z1848⟩,⟨(R u113 Z2719 113),(R Z7282 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z528,(R Z4016 u102 102),Z528,Z528⟩,⟨(R Z1328 u28 28),Z4954,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u103 Z2061 103),(R (R Z6323 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2891,(R (R Z7455 u16 16) u80 80),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3337,(R (R Z7672 u24 24) u64 64),(R u1 Z37 1)⟩,⟨Z894,Z4326,Z894,Z894⟩,⟨(R u93 Z1494 93),(R Z5280 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2304 45),Z6813,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z190,Z3540,Z190,Z190⟩,⟨Z1035,Z4535,Z1035,Z1035⟩,⟨(R Z1736 u42 42),Z5522,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2553 113),(R Z6977 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3799,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1193,Z4815,Z1193,Z1193⟩,⟨Z1864,Z5779,Z1864,Z1864⟩,⟨(R u126 Z2778 126),(R (R (R Z7400 u16 16) u28 28) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z550,Z4075,Z550,Z550⟩,⟨Z1357,Z4985,Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z6379,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z2990 126),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3393,Z7733,(R u65 Z69 65)⟩,⟨Z933,Z4377,Z933,Z933⟩,⟨Z1553,Z5363,Z1553,Z1553⟩,⟨Z2440,Z6841,Z2440,Z2440⟩⟩,⟨⟨(R u14 Z256 14),Z3614,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1091,(R Z4599 u102 102),Z1091,Z1091⟩,⟨Z1799,Z5573,Z1799,Z1799⟩,⟨(R u113 Z2604 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3854,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1237,Z4844,Z1237,Z1237⟩,⟨Z1946,(R (R Z6042 u16 16) u80 80),Z1946,Z1946⟩,⟨(R u103 Z2829 103),(R (R Z7421 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4194,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1391,(R Z5023 u102 102),Z1391,Z1391⟩,⟨Z2197,Z6547,Z2197,Z2197⟩,⟨(R u60 Z3055 60),(R Z7516 u28 28),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3452,Z7771,(R u65 Z116 65)⟩,⟨Z979,Z4408,Z979,Z979⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5427,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2493 49),(R Z6873 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3647,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1132,Z4737,Z1132,Z1132⟩,⟨Z1830,(R Z5621 u102 102),Z1830,Z1830⟩,⟨(R u60 Z2648 60),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z488,Z3983,Z488,Z488⟩,⟨Z1253,Z4894,Z1253,Z1253⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6191 u28 28),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2871,(R (R (R Z7437 u16 16) u28 28) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z615,(R Z4218 u102 102),Z615,Z615⟩,⟨Z1441,Z5216,Z1441,Z1441⟩,⟨(R Z2236 u111 111),Z6643,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z7587 u28 28) u64 64),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z3306 126),(R Z7655 u24 24),(R u65 Z24 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4275,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1476 29),Z5253,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2275,(R (R Z6783 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z167,Z3505,Z7834,Z167⟩,⟨Z1023,Z4514,Z1023,Z1023⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5476 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3758,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1171 u24 24),Z4793,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1852,Z5712,Z1852,Z1852⟩,⟨Z2737,(R (R Z7298 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z533,Z4030,Z533,Z533⟩,⟨Z1335,Z4961,Z1335,Z1335⟩,⟨(R u103 Z2065 103),(R (R Z6334 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u49 Z2902 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,(R Z7693 u28 28),(R u1 Z41 1)⟩,⟨Z907,Z4346,Z907,Z907⟩,⟨(R u29 Z1501 29),Z5303,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6820 u24 24),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z194,Z3569,Z194,Z194⟩,⟨Z1039,Z4540,Z1039,Z1039⟩,⟨Z1754,Z5532,Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z7017,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z382,Z3811,Z382,Z382⟩,⟨Z1198,Z4821,Z1198,Z1198⟩,⟨Z1868,Z5853,Z1868,Z1868⟩,⟨Z2794,(R (R Z7406 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z557,Z4080,Z557,Z557⟩,⟨Z1374,(R Z4993 u102 102),Z1374,Z1374⟩,⟨(R u106 Z2166 106),Z6426,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3002 60),(R (R Z7484 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨Z88,Z3412,(R Z7740 u64 64),Z88⟩,⟨Z944,Z4381,Z944,Z944⟩,⟨(R u29 Z1564 29),Z5369,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6848,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3618,Z263,Z263⟩,⟨(R Z1116 u24 24),(R Z4604 u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1818,Z5593,Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1241,Z4853,Z1241,Z1241⟩,⟨(R u103 Z2004 103),Z6062,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z593,Z4199,Z593,Z593⟩,⟨Z1396,Z5043,Z1396,Z1396⟩,⟨Z2210,Z6571,Z2210,Z2210⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z7552,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3458,(R Z7781 u64 64),(R u65 Z126 65)⟩,⟨Z986,Z4432,Z986,Z986⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5439,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6882 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z306,Z3656,Z306,Z306⟩,⟨Z1137,(R Z4742 u102 102),Z1137,Z1137⟩,⟨Z1834,Z5653,Z1834,Z1834⟩,⟨Z2673,(R (R Z7196 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u106 Z500 106),Z3990,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u29 Z1261 29),Z4925,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2041,(R (R Z6294 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2877,(R (R (R Z7441 u16 16) u28 28) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4231,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1447,Z5223,Z1447,Z1447⟩,⟨(R Z2241 u111 111),Z6666,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3244 127),Z7618,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,(R (R Z7659 u24 24) u64 64),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4296,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1484 93),Z5262,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2283 106),(R (R Z6787 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z182,Z3528,(R Z7852 u64 64),Z182⟩,⟨Z1027,(R Z4518 u102 102),Z1027,Z1027⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5499,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6947 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3762,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1177,Z4802,Z1177,Z1177⟩,⟨Z1856,(R Z5721 u102 102),Z1856,Z1856⟩,⟨(R Z2755 u62 62),(R (R Z7302 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z541,Z4035,Z541,Z541⟩,⟨Z1344,Z4968,Z1344,Z1344⟩,⟨Z2076,(R (R Z6342 u16 16) u80 80),Z2076,Z2076⟩,⟨(R Z2942 u125 125),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3363,(R Z7715 u28 28),(R u1 Z45 1)⟩,⟨Z922,Z4352,Z922,Z922⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5329,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R Z6824 u24 24),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z227 65),Z3577,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),(R Z4556 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1786 u39 39),Z5538,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),(R Z7042 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z389,Z3820,Z389,Z389⟩,⟨Z1229,(R Z4829 u102 102),Z1229,Z1229⟩,⟨(R u45 Z1879 45),Z5978,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u103 Z2816 103),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z562,(R Z4087 u102 102),Z562,Z562⟩,⟨(R Z1382 u28 28),(R Z5003 u102 102),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2177 106),(R Z6499 u28 28),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3025 u63 63),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3424,Z7748,(R u1 Z92 1)⟩,⟨Z958,Z4397,Z958,Z958⟩,⟨(R u93 Z1581 93),(R Z5385 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2478,(R Z6855 u64 64),Z2478,Z2478⟩⟩,⟨⟨Z270,Z3633,Z270,Z270⟩,⟨Z1120,Z4673,Z1120,Z1120⟩,⟨Z1822,Z5602,Z1822,Z1822⟩,⟨Z2626,(R (R Z7127 u28 28) u64 64),Z2626,Z2626⟩⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨Z1245,Z4862,Z1245,Z1245⟩,⟨(R u103 Z2010 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2846,(R (R (R Z7429 u16 16) u24 24) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z601,Z4207,Z601,Z601⟩,⟨Z1406,Z5203,Z1406,Z1406⟩,⟨Z2219,Z6587,Z2219,Z2219⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7569 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R Z7796 u64 64),(R u65 Z130 65)⟩,⟨Z993,Z4451,Z993,Z993⟩,⟨Z1637,Z5448,Z1637,Z1637⟩,⟨(R u113 Z2510 113),Z6903,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3679,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1143,Z4768,Z1143,Z1143⟩,⟨Z1838,Z5659,Z1838,Z1838⟩,⟨(R Z2678 u124 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z512,Z4002,Z512,Z512⟩,⟨(R u93 Z1287 93),Z4931,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,(R (R (R Z6306 u16 16) u28 28) u80 80),Z2045,Z2045⟩,⟨Z2882,(R (R Z7445 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4235,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1456,Z5230,Z1456,Z1456⟩,⟨Z2249,(R Z6719 u24 24),Z2249,Z2249⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7637 u24 24) u28 28),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34770 ok34770)
