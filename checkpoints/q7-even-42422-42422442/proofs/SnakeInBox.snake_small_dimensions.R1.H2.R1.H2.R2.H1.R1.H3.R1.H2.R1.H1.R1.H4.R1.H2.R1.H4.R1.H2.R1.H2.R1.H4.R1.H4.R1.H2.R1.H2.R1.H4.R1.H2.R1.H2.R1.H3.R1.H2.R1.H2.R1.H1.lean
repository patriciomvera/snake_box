import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s34724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 1044949469739221048) (lf 57349)) (node (lf 7181033515) (lf 6641602564839673528336) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162629) (lf 9371900848231422787630) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833233580) (lf 1130531063778312272) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 2885787659) (lf 963877532305375248) (lf 2885787659) (lf 2885787659)) (node (lf 97318390276241) (lf 6715371534432717832222) (lf 97318390276241) (lf 97318390276241)) (node (lf 16309199059) (lf 7896161332227578953792) (lf 16309199059) (lf 16309199059)) (node (lf 69826975260759) (lf 936856480001851400) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11879456909) (lf 1008900885470511148) (lf 11879456909) (lf 11879456909)) (node (lf 35737953558569) (lf 8265105202209998159902) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510338079) (lf 137998104690700) (lf 6510338079) (lf 6510338079)) (node (lf 3449251) (lf 1153051256509267982) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414891845003001860) (lf 954873085252239432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 7084360466799689891884) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 1130511269750145062) (lf 16443547813) (lf 16443547813)) (node (lf 3309875) (lf 8560226089090658467876) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1597575) (lf 3457393) (lf 8707800059272789360708) (lf 1597575)) (node (lf 97318390292645) (lf 783705507516235792) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 7896071253637961613364) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 140753058881640) (lf 16040943791) (lf 16040943791))) (node (node (lf 5167489029) (lf 810737553727979550) (lf 5167489029) (lf 5167489029)) (node (lf 16308936883) (lf 7895981169550786134046) (lf 16308936883) (lf 16308936883)) (node (lf 16443416773) (lf 9371900862525073948744) (lf 16443416773) (lf 16443416773)) (node (lf 9372058511608756486326) (lf 1108013059601661960) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30238650327059) (lf 95665028186147) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564843) (lf 7822203205952626606120) (lf 1564843) (lf 1564843)) (node (lf 23623114832) (lf 1130494775464869902) (lf 23623114832) (lf 23623114832)) (node (lf 3408145) (lf 936838887815544854) (lf 3408145) (lf 3408145))) (node (node (lf 30239724216359) (lf 112163273179212) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 8265006130714777223212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 138001998282822) (lf 16577847527) (lf 16577847527)) (node (lf 3375425) (lf 936845490657034278) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 9076861042636729712710) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 819734304535265296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907023) (lf 9371954894725486215220) (lf 14966907023) (lf 14966907023)) (node (lf 7718199347) (lf 140747017928712) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 810740302842593320) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741530132) (lf 7822230222052832739358) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101255881) (lf 963886876006727764) (lf 15101255881) (lf 15101255881)) (node (lf 3113068) (lf 140749300662284) (lf 3113068) (lf 3113068))) (node (node (lf 19059081228) (lf 1144013272338382900) (lf 19059081228) (lf 19059081228)) (node (lf 12953575583) (lf 9371765736944066543656) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 138004547862548) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 140750776483862) (lf 3490077) (lf 3490077))) (node (node (lf 127005875364007) (lf 1144031961552699459) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 9371954890327439704108) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474212521) (lf 138002668585016) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260743) (lf 1153055656166457382) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 783705503086960656) (lf 1153055660864077932) (lf 11208351879)) (node (lf 131403519221903) (lf 8265060158517142978576) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750363153) (lf 8265105215404137693238) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852433461) (lf 1044926379994693640) (lf 7852433461) (lf 7852433461))) (node (node (lf 11745222791) (lf 1144006675268616232) (lf 11745222791) (lf 11745222791)) (node (lf 65424633159703) (lf 864777997390446622) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 16845766664) (lf 1827027) (lf 1827027)) (node (lf 17249059008) (lf 792723703900438542) (lf 17249059008) (lf 17249059008))) (node (node (lf 123158188507280) (lf 900827140743299136) (lf 123158188507280) (lf 123158188507280)) (node (lf 141300197744817) (lf 8265105207707556298792) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258181) (lf 138005084798998) (lf 7047258181) (lf 7047258181)) (node (lf 3260711) (lf 882802294994272292) (lf 3260711) (lf 3260711))) (node (node (lf 57727112224777) (lf 7526983229984559317008) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399365) (lf 819750797209681966) (lf 14027399365) (lf 14027399365)) (node (lf 7584194667) (lf 1130533261996294212) (lf 7584194667) (lf 7584194667)) (node (lf 3408215) (lf 1044949474571255888) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155655) (lf 3178857) (lf 140753058463800) (lf 155655)) (node (lf 15772000427) (lf 7822194185559232315408) (lf 15772000427) (lf 15772000427)) (node (lf 12249124497688531386436) (lf 1008901981559586862) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130307430383788) (lf 1130537660848177232) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11476787339) (lf 1008913528579162128) (lf 11476787339) (lf 11476787339)) (node (lf 864788446912544936) (lf 7822176178857304195102) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16309182611) (lf 8265105220901695832128) (lf 16309182611) (lf 16309182611)) (node (lf 69826975031351) (lf 140750642249736) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 936845489248256140) (lf 107213927350316) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4362543157) (lf 9371954882630858309662) (lf 4362543157) (lf 4362543157)) (node (lf 1843423) (lf 85221546852364) (lf 1843423) (lf 1843423)) (node (lf 3383707) (lf 140748628738068) (lf 3383707) (lf 3383707))) (node (node (lf 99517145063557) (lf 109964249923656) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115943859833552900) (lf 7896017206044386557996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 1062940781927301158) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 9076734923155465437220) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3375481) (lf 9076843027138708570180) (lf 1597587)) (node (lf 103915728511141) (lf 7527082309176361648144) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 7527172400960118521908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 1130537662727225452) (lf 17114718383) (lf 17114718383))) (node (node (lf 112709673787531) (lf 900827138461597726) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 6641611579735509680158) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 9371954905720602493000) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597305) (lf 140753863868424) (lf 7852597305) (lf 7852597305))) (node (node (lf 47832447049751) (lf 864790088797028387) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 9371729708147047514152) (lf 1466523) (lf 1466523)) (node (lf 1843421) (lf 1062934733740933134) (lf 1843421) (lf 1843421)) (node (lf 3195157) (lf 140748628738070) (lf 3195157) (lf 3195157))) (node (node (lf 56628003266567) (lf 1008922871206674499) (lf 56628003266567) (lf 56628003266567)) (node (lf 12027736542807803314182) (lf 8265042159511796252716) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 138004279984232) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 140749300875302) (lf 3506497) (lf 3506497)))) (node (node (node (lf 107763146522757) (lf 3383707) (lf 9003074071839315427408) (lf 107763146522757)) (node (lf 61026049810471) (lf 7896071233846752313360) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071971074081079438) (lf 7896071254737473241142) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443662515) (lf 108856348950536) (lf 16443662515) (lf 16443662515))) (node (node (lf 25840603750411) (lf 900827139132686376) (lf 25840603750411) (lf 25840603750411)) (node (lf 1098981675319574692) (lf 9371756724247253647390) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843413) (lf 1008923971792142422) (lf 1843413) (lf 1843413)) (node (lf 210015244697710) (lf 9002947933666353479692) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 157236471259158) (lf 954863182198366262) (lf 157236471259158) (lf 157236471259158)) (node (lf 17114325175) (lf 7527172394363048755240) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 138005219033108) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 1107999865461932054) (lf 3440927) (lf 3440927))) (node (node (lf 8486285992611741450374) (lf 123158389456992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 7527082325669036064814) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 138004547862584) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457353) (lf 127555160834104) (lf 3457353) (lf 3457353)))) (node (node (node (lf 22541129293831) (lf 864780748316999696) (lf 22541129293831) (lf 22541129293831)) (node (lf 8781505959783715651750) (lf 8265096187314162008080) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226405969936) (lf 9371954895824997842998) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 134706483601589) (lf 107763951239176) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9346855575561) (lf 810742501865848876) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512780695877238806) (lf 7896107270340352737310) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728715) (lf 138001997414408) (lf 1728715) (lf 1728715)) (node (lf 17248813248) (lf 747675607227482126) (lf 17248813248) (lf 17248813248))) (node (node (lf 352291) (lf 963875884313002048) (lf 352291) (lf 352291)) (node (lf 17248559293) (lf 9371954888128416448552) (lf 17248559293) (lf 17248559293)) (node (lf 7315693605) (lf 96768030367780) (lf 7315693605) (lf 7315693605)) (node (lf 3457321) (lf 1062946280089419812) (lf 3457321) (lf 3457321))) (node (node (lf 97318121824421) (lf 711647913478176784) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044949476249747652) (lf 7822284274044454305838) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129722662989) (lf 1130538759554515012) (lf 62129722662989) (lf 62129722662989)) (node (lf 3490139) (lf 1108013063494090856) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 140753863868472) (lf 1106053)) (node (lf 1417261) (lf 6641611572038928285712) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 7379517383576880857140) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574823) (lf 140754334384208) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1140957195) (lf 107212048302096) (lf 1140957195) (lf 1140957195)) (node (lf 864788446778294416) (lf 9371702681051725103134) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 64327135043605) (lf 9371954901322555981888) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310323415) (lf 1107994367903711240) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3422740499) (lf 819750800632234030) (lf 3422740499) (lf 3422740499)) (node (lf 417835) (lf 7527046293573482151976) (lf 417835) (lf 417835)) (node (lf 14967038111) (lf 1130517865075179532) (lf 14967038111) (lf 14967038111)) (node (lf 3260681) (lf 114354578456596) (lf 3260681) (lf 3260681))) (node (node (lf 125906229502117) (lf 963882481382768716) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 7084369473998944649260) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 1130538757541249062) (lf 7449927719) (lf 7449927719)) (node (lf 3277113) (lf 9076861023945032040484) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1153055658179723332) (lf 1409359877)) (node (lf 130304007577741) (lf 810727105280507920) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027415751) (lf 7896125296833490157620) (lf 14027415751) (lf 14027415751)) (node (lf 62129856913489) (lf 140754334613612) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552868493) (lf 963857187447791646) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864371) (lf 7822203200455068467230) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577650899) (lf 954875278705459276) (lf 16577650899) (lf 16577650899)) (node (lf 206716105719864) (lf 7674584201973245181964) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 10256777044238822162438) (lf 954870335466537012) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056347) (lf 8264952085320225423400) (lf 2056347) (lf 2056347)) (node (lf 17248821457) (lf 137999849668628) (lf 17248821457) (lf 17248821457)) (node (lf 3162391) (lf 130853695766550) (lf 3162391) (lf 3162391))) (node (node (lf 88859811120685952352403462) (lf 1144030864524427348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512007) (lf 8265060173910305767468) (lf 13490512007) (lf 13490512007)) (node (lf 7584161895) (lf 134152231018612) (lf 7584161895) (lf 7584161895)) (node (lf 3195205) (lf 8707800042780114944038) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 1153055658985029712) (lf 2617319431)) (node (lf 1360147563759878182) (lf 7527172381168909221904) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1712209) (lf 7527172402059630149686) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 90163711868936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96216999387275) (lf 954855490918711336) (lf 96216999387275) (lf 96216999387275)) (node (lf 134153036538020) (lf 8264961087021922041886) (lf 134153036538020) (lf 134153036538020)) (node (lf 778323) (lf 137998104625160) (lf 778323) (lf 778323)) (node (lf 141304358953183) (lf 747675606019391502) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 999903581552459918) (lf 1008906383028650038) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9371810785588483047582) (lf 9371846801737359360040) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925315) (lf 16845766678) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 140753863868438) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174565) (lf 139648916504688) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532530700077023240) (lf 810743597954924590) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7315742763) (lf 138005219033144) (lf 7315742763) (lf 7315742763)) (node (lf 3490125) (lf 135251742343224) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40134926016521) (lf 918823943845543952) (lf 40134926016521) (lf 40134926016521)) (node (lf 8781505959233624260750) (lf 963849492611383312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027399313) (lf 7896107289032050409536) (lf 14027399313) (lf 14027399313)) (node (lf 134706416484532) (lf 134152230699016) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1224988445433233416) (lf 900814488306286627) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107989974220161190) (lf 7896125284738862252062) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1663131) (lf 129752774836232) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 1044931880103510030) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 1008911876090257472) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 7084333445201925619756) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 1062939682415673380) (lf 15906709733) (lf 15906709733)) (node (lf 3326251) (lf 140749300858916) (lf 3326251) (lf 3326251))) (node (node (lf 96768366002340) (lf 7084306408210998558736) (lf 96768366002340) (lf 96768366002340)) (node (lf 15772262603) (lf 9371810776238875213870) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 1044943975603830854) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408225) (lf 140753327489132) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 9002902928456405270596) (lf 1597573)) (node (lf 1351104630041640972) (lf 7527055287578597376016) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724033677) (lf 9371765743541136310324) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143666995246) (lf 1130534363923857512) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3020038157) (lf 756694358199435294) (lf 3020038157) (lf 3020038157)) (node (lf 7717969971) (lf 7084324430306089467934) (lf 7717969971) (lf 7717969971)) (node (lf 16443416787) (lf 918844282663174216) (lf 16443416787) (lf 16443416787)) (node (lf 1144050111280365750) (lf 1098992666072973320) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3556941829) (lf 963865983540641827) (lf 3556941829) (lf 3556941829)) (node (lf 1548459) (lf 6715398561528040243240) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 1130533258238197772) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 1108015258624950292) (lf 3195149) (lf 3195149))) (node (node (lf 8412490009117514285188) (lf 1008918473160097859) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167502018) (lf 8264961094718503436332) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 16845766712) (lf 16040927463) (lf 16040927463)) (node (lf 3473723) (lf 1153055656032239652) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 9076734941847163109446) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 7527091316375616405520) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730767) (lf 954862084565925940) (lf 16040730767) (lf 16040730767)) (node (lf 1657386792662171728) (lf 140754334695542) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7527046280383705464964) (lf 86868935335966) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864357) (lf 9371729702649489375262) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951430) (lf 1008918474234003532) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 96766418944012) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 1008905279020490804) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 7527091329569755938856) (lf 12685058221) (lf 12685058221)) (node (lf 843811) (lf 138001997414420) (lf 843811) (lf 843811)) (node (lf 3375389) (lf 114354578456598) (lf 3375389) (lf 3375389))) (node (node (lf 100616656707719) (lf 117658683834454) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 9371900847131911159852) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 17181311131) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342661) (lf 1153049059096592422) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764852231) (lf 734173610343907344) (lf 1153055660595642472) (lf 4764852231)) (node (lf 97318524477583) (lf 900799097828081680) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 8265060179407863906358) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852679221) (lf 140748494503944) (lf 7852679221) (lf 7852679221))) (node (node (lf 11745239183) (lf 1008898681950724136) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508519) (lf 7527136360068471586846) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 90170355646472) (lf 1810643) (lf 1810643)) (node (lf 9445881521099197104318) (lf 1044913185855029262) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15100797073) (lf 100063074869302) (lf 15100797073) (lf 15100797073)) (node (lf 21475369016) (lf 918826690477129768) (lf 21475369016) (lf 21475369016)) (node (lf 8929278100447367282850) (lf 138004279394326) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 8560036937906308562980) (lf 3326245) (lf 3326245))) (node (node (lf 57728185999399) (lf 6641539514444890226704) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 7527091332868290822190) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 936856485035114564) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 1098986073030033476) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205152082650513412) (lf 954842291477438480) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 106114751783081) (lf 1143993478645940240) (lf 106114751783081) (lf 106114751783081)) (node (lf 1728595) (lf 7896125303430559924288) (lf 1728595) (lf 1728595)) (node (lf 8523800691) (lf 127550328602632) (lf 8523800691) (lf 8523800691))) (node (node (lf 97316511015053) (lf 954870334929666092) (lf 97316511015053) (lf 97316511015053)) (node (lf 1107989974220161190) (lf 7896161313535881281566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123160135106764) (lf 135250333057032) (lf 123160135106764) (lf 123160135106764)) (node (lf 3318163) (lf 140747018272782) (lf 3318163) (lf 3318163))) (node (node (lf 55528357437477) (lf 1144019866924613667) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630403) (lf 8264925065921484406828) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 96768164585510) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 140748494667812) (lf 3359023) (lf 3359023))) (node (node (lf 127555161366692) (lf 8264898028930557345808) (lf 127555161366692) (lf 127555161366692)) (node (lf 1679437) (lf 8265060175009817395246) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 1130534361642156102) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3514795) (lf 936856480001851448) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3260771) (lf 1062963868517138488) (lf 90117)) (node (lf 90068884478223274941366282) (lf 7084324422609508073488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 8265105211006091182126) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 1062963871671484496) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2885804043) (lf 1008885487810928656) (lf 2885804043) (lf 2885804043)) (node (lf 106114751766673) (lf 7084306415907579953182) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 8265096213702441074752) (lf 14295916691) (lf 14295916691)) (node (lf 69826975260727) (lf 1044942872669356040) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14026940557) (lf 1008900880973979692) (lf 14026940557) (lf 14026940557)) (node (lf 4362543159) (lf 963857189192777758) (lf 4362543159) (lf 4362543159)) (node (lf 8523604055) (lf 738675560435449868) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 114354578178068) (lf 3482023) (lf 3482023))) (node (node (lf 99517413531813) (lf 963880284506996808) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 7379508371979579588652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 1130512369261789222) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 8707800041680603316260) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3482023) (lf 9002947964452679057476) (lf 1204363)) (node (lf 97318390292621) (lf 9371729694952907980816) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 8265006135112823734324) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 140754334580840) (lf 17114718439) (lf 17114718439))) (node (node (lf 5167751181) (lf 819744752982736926) (lf 5167751181) (lf 5167751181)) (node (lf 12282388627) (lf 8264916051025648255006) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 8265105225299742343240) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986913385) (lf 140753058463752) (lf 7986913385) (lf 7986913385))) (node (node (lf 47830836371475) (lf 95668451278894) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564827) (lf 7895990182247599030312) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 96767426281486) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 96768163627030) (lf 3457297) (lf 3457297))) (node (node (lf 30239321546759) (lf 1144026466477916236) (lf 30239321546759) (lf 30239321546759)) (node (lf 1630279) (lf 864785693971841068) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 114361021718608) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 1044931881714122790) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 1153056757825585222) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 7379562399781945344016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040648847) (lf 1144013269855240244) (lf 16040648847) (lf 16040648847)) (node (lf 13651122103080490516530) (lf 11811323912) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 17043571204107) (lf 819747502097350696) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702322573477) (lf 7896017198347805163550) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843415) (lf 1008922872280514644) (lf 1843415) (lf 1843415)) (node (lf 25502318700) (lf 140746884055052) (lf 25502318700) (lf 25502318700))) (node (node (lf 1302559) (lf 864791194952532022) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 7822284270745919422504) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 138004682096660) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 1044949469739221014) (lf 3522845) (lf 3522845))) (node (node (lf 127005338427527) (lf 123152819290147) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453641) (lf 1144008871808729132) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 127553751547960) (lf 128108541542600) (lf 128108541542600)) (node (lf 3293511) (lf 107763951239224) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 783715955024183312) (lf 1153056760375722092) (lf 13355835527)) (node (lf 96218744414351) (lf 918813496337596432) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843385361) (lf 963870383332311094) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852564565) (lf 1062940778772611080) (lf 7852564565) (lf 7852564565))) (node (node (lf 11745353871) (lf 783720896249823267) (lf 11745353871) (lf 11745353871)) (node (lf 11437233557518980268054) (lf 9371810767442782191646) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1827019) (lf 10402332680) (lf 1827019) (lf 1827019)) (node (lf 141304291655872) (lf 7674584203072756809742) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1335331) (lf 918839888039215168) (lf 1335331) (lf 1335331)) (node (lf 17248559295) (lf 963862686750916648) (lf 17248559295) (lf 17248559295)) (node (lf 7047258149) (lf 138005219033110) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 891809494249029668) (lf 3309863) (lf 3309863))) (node (node (lf 57728185999369) (lf 7822131135164449013776) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 9371765740242601426990) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722712141) (lf 1130534361507938372) (lf 62129722712141) (lf 62129722712141)) (node (lf 3424599) (lf 1107999869354557520) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286727) (lf 3211625) (lf 1108015258624950328) (lf 286727)) (node (lf 11745452171) (lf 7895981161854204739600) (lf 11745452171) (lf 11745452171)) (node (lf 12248998395249496195084) (lf 9371954891426951331886) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 1107999867945271376) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 79172353679376) (lf 13624270987) (lf 13624270987)) (node (lf 797232803100295312) (lf 7895963155152276619294) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8929188018558074372242) (lf 963875880890449984) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310421719) (lf 936857579513495560) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1543675923) (lf 1144008874291871788) (lf 1543675923) (lf 1543675923)) (node (lf 3825639465) (lf 1144001175227334686) (lf 3825639465) (lf 3825639465)) (node (lf 17114603743) (lf 137998104985612) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 11811618836) (lf 3178761) (lf 3178761))) (node (node (lf 125906229469349) (lf 1144024269602144328) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747322053) (lf 8264952087519248678956) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 1130533259983028262) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 1153035864822644772) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 1153049061109858372) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 7822230214356251344912) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 8265042163909842763828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 1108015261108060268) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552835723) (lf 918823944785068062) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 6715398556030482104350) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672326) (lf 1144024264971518024) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716105818216) (lf 140753998102536) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10256632915856606773254) (lf 864790095440904244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056371) (lf 7379508369780556333096) (lf 2056371) (lf 2056371)) (node (lf 17248821457) (lf 1130533258372415502) (lf 17248821457) (lf 17248821457)) (node (lf 3277077) (lf 11811618838) (lf 3277077) (lf 3277077))) (node (node (lf 88858040197222780681601030) (lf 1008922877850550356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 900814490990870572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 129754184507500) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 1044926379994841126) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3408255) (lf 9076861048134287851600) (lf 1105927)) (node (lf 61026049810447) (lf 8265006115321614434320) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071978771065159822) (lf 8265006136212335362102) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577880275) (lf 17180049416) (lf 16577880275) (lf 16577880275))) (node (node (lf 25840603750407) (lf 918826688060915747) (lf 25840603750407) (lf 25840603750407)) (node (lf 134153036538034) (lf 7084369466302363254814) (lf 134153036538034) (lf 134153036538034)) (node (lf 1745097) (lf 9371954913417183887446) (lf 1745097) (lf 1745097)) (node (lf 210015244697694) (lf 1153035863212032012) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 157236471259150) (lf 963870386754863158) (lf 157236471259150) (lf 157236471259150)) (node (lf 12819226783) (lf 7822320299542938452008) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 17181925396) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 140751447654422) (lf 3473695) (lf 3473695))) (node (node (lf 8486322021408760414342) (lf 1144037459110920227) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 7822230230848925761582) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541313192) (lf 138004682096696) (lf 128108541313192) (lf 128108541313192)) (node (lf 3244363) (lf 129754184122424) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40133315338247) (lf 900799095143424016) (lf 40133315338247) (lf 40133315338247)) (node (lf 8781442908838841073806) (lf 954842293356625936) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 1144014369366868022) (lf 14027432137) (lf 14027432137)) (node (lf 134705544077493) (lf 108863462883336) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 44531361898509) (lf 819749701120606252) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968418983) (lf 8265042151815214858270) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 138002668584968) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 1153012773601722382) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 963875879145463872) (lf 417827) (lf 417827)) (node (lf 17248559281) (lf 1144006672785473576) (lf 17248559281) (lf 17248559281)) (node (lf 7852564549) (lf 138000521789476) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 1071953479344177188) (lf 3162411) (lf 3162411))) (node (node (lf 128104447402149) (lf 9371657637358869921808) (lf 128104447402149) (lf 128104447402149)) (node (lf 7181279307) (lf 7896071250339426730030) (lf 7181279307) (lf 7181279307)) (node (lf 62129722662957) (lf 140750642962500) (lf 62129722662957) (lf 62129722662957)) (node (lf 3539291) (lf 140753059053672) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 140753998102584) (lf 1138821)) (node (lf 24741897609229) (lf 6715398548333900709904) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 7527091336166825705524) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856897071) (lf 1062977065811017832) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3020005387) (lf 1143993478645309456) (lf 3020005387) (lf 3020005387)) (node (lf 1466419) (lf 6420241643651337650206) (lf 1466419) (lf 1466419)) (node (lf 1531287650685304900) (lf 1144019866925006912) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140204310323383) (lf 140750776483848) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 115460667555987) (lf 864786796906020910) (lf 115460667555987) (lf 115460667555987)) (node (lf 21072592938) (lf 7822194198753371848744) (lf 21072592938) (lf 21072592938)) (node (lf 2089183) (lf 1044920335097200652) (lf 2089183) (lf 2089183)) (node (lf 3293449) (lf 140750776483860) (lf 3293449) (lf 3293449))) (node (node (lf 125906229436549) (lf 963882483530252364) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 7527091331768779194412) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 140748629696550) (lf 7986798663) (lf 7986798663)) (node (lf 3309881) (lf 1153051257985663012) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 8560226107782356140102) (lf 2483101701)) (node (lf 103915460010125) (lf 9371756716550672252944) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966988999) (lf 8265060178308352278580) (lf 14966988999) (lf 14966988999)) (node (lf 62129722695761) (lf 1130538762373087342) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112711552835717) (lf 963877533244899358) (lf 112711552835717) (lf 112711552835717)) (node (lf 29140480991253) (lf 7895990176750040891422) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967038151) (lf 8265105227498765598796) (lf 14967038151) (lf 14967038151)) (node (lf 206715971502136) (lf 1153011673955860492) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10256777044239291965446) (lf 963869287243235380) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9224227824150015983770) (lf 810740299420041256) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 11812429844) (lf 843877) (lf 843877)) (node (lf 3211543) (lf 134152230699030) (lf 3211543) (lf 3211543))) (node (node (lf 100617059377319) (lf 1144030862041055299) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503909063) (lf 918828889500385324) (lf 15503909063) (lf 15503909063)) (node (lf 7584161893) (lf 138005085290612) (lf 7584161893) (lf 7584161893)) (node (lf 3227973) (lf 9002947947960004640806) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 1153056758496673872) (lf 4764803079)) (node (lf 1360147563759878158) (lf 7822320286348798918672) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 53331750395977) (lf 8265042165009354391606) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 936838887815544840) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 954870334661230632) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 819742001116659742) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 137998238859272) (lf 778315) (lf 778315)) (node (lf 9445881521099734106334) (lf 96766552883214) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302673) (lf 1008906378532118582) (lf 1302673) (lf 1302673)) (node (lf 1581121) (lf 7822338313941447966760) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 16844783638) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 792724804888477732) (lf 3227941) (lf 3227941))) (node (node (lf 22542605918217) (lf 6198817656675055681552) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532530700077006856) (lf 9371756733043346669614) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13355938164705535279146) (lf 17181139000) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3539277) (lf 17181311032) (lf 3539277) (lf 3539277)))) (node (node (node (lf 9740061023700435124228) (lf 918813493921603600) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318524526761) (lf 9371909838938003128336) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085556937) (lf 8265042170506912530496) (lf 123709085556937) (lf 123709085556937)) (node (lf 1103514964915290292) (lf 17181310984) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1225023080250851340) (lf 900827139401121836) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135252682399922) (lf 8265060166213724373022) (lf 135252682399922) (lf 135252682399922)) (node (lf 9224371956932425629850) (lf 138004547862536) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227907) (lf 1098975075632054286) (lf 3227907) (lf 3227907))) (node (node (lf 1466531) (lf 1008913531800387648) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 7527055302971760164908) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1098968479434702884) (lf 16443580645) (lf 16443580645)) (node (lf 3375405) (lf 936838887815708708) (lf 3375405) (lf 3375405))) (node (node (lf 1044931881915957412) (lf 7379454313390888255504) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13758980235) (lf 7527172397661583638574) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 1130531063107223622) (lf 7315693645) (lf 7315693645)) (node (lf 3440993) (lf 140753461706862) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 9076689904751377694788) (lf 1138823)) (node (lf 1351139264859291684) (lf 7822203192758487072784) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 130306960662733) (lf 7379562419573154644020) (lf 130306960662733) (lf 130306960662733)) (node (lf 13503584176538450182190) (lf 1130537662458789992) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5167521805) (lf 774706000279396382) (lf 5167521805) (lf 5167521805)) (node (lf 92487031301390908245950482) (lf 7379472335485979164702) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319301) (lf 9371864833728054919240) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144050111280234678) (lf 1107999865461932040) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 5704425477) (lf 1008901980485435427) (lf 5704425477) (lf 5704425477)) (node (lf 1548443) (lf 7084333443002902364200) (lf 1548443) (lf 1548443)) (node (lf 193520556818512) (lf 1130537656284774412) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244301) (lf 140753326931988) (lf 3244301) (lf 3244301))) (node (node (lf 8412526037914533249156) (lf 1008918479804039244) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 7527136367765052981292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 107763951951940) (lf 16577798375) (lf 16577798375)) (node (lf 3506491) (lf 1153056755543883812) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 1153035867104346182) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 7822239221555506102288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040681671) (lf 8265105214304626065460) (lf 16040681671) (lf 16040681671)) (node (lf 1657386792662138960) (lf 96766418583560) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 918828891648401546) (lf 1144003926154002462) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64325255864341) (lf 7084360459103108497438) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101255893) (lf 9371954907919625748556) (lf 15101255893) (lf 15101255893)) (node (lf 25502318700) (lf 936845488912203788) (lf 25502318700) (lf 25502318700))) (node (node (lf 19059081228) (lf 1008913530995081268) (lf 19059081228) (lf 19059081228)) (node (lf 105565801316524) (lf 7896026211044618059816) (lf 105565801316524) (lf 105565801316524)) (node (lf 106994141370981130044981282) (lf 138002668584980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 17180327958) (lf 3391773) (lf 3391773))) (node (node (lf 127005875314855) (lf 117655261069379) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453701) (lf 8265105209906579554348) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047028777) (lf 17181925552) (lf 7047028777) (lf 7047028777)) (node (lf 3162439) (lf 9076861025044543668262) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 756694357259911184) (lf 1153056760107286632) (lf 2617434119)) (node (lf 131403519221927) (lf 9371846788543219826704) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750395921) (lf 918834387058524214) (lf 53331750395921) (lf 53331750395921)) (node (lf 958565) (lf 96768163627016) (lf 958565) (lf 958565))) (node (node (lf 10671480971) (lf 1008913530189774888) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508503) (lf 7822284265248361283614) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 91269867290632) (lf 1810635) (lf 1810635)) (node (lf 9408965512754617893054) (lf 1098956382188781582) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1581201) (lf 1144014371850010678) (lf 1581201) (lf 1581201)) (node (lf 2621505) (lf 9371864816135868874792) (lf 2621505) (lf 2621505)) (node (lf 1876069) (lf 129752774836246) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 8707610890496253411364) (lf 3162407) (lf 3162407))) (node (node (lf 57727112241161) (lf 6715326490739862650896) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027399367) (lf 7822239238048180518958) (lf 14027399367) (lf 14027399367)) (node (lf 16040943787) (lf 1130517868833275972) (lf 16040943787) (lf 16040943787)) (node (lf 3490133) (lf 140750643134532) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205152083120300038) (lf 954870333050617872) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318524493969) (lf 6346436652957855711262) (lf 97318524493969) (lf 97318524493969)) (node (lf 5839167571) (lf 8265060184905422045248) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 129749620293640) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456911) (lf 963864884028997667) (lf 11879456911) (lf 11879456911)) (node (lf 35737953558581) (lf 8265096195010743402526) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 138005219033096) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 1153035863346249742) (lf 3326211) (lf 3326211))) (node (node (lf 88253503491431971867082756) (lf 1144019869408149568) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 783720900679024684) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 138000521805862) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 7674728330355460833316) (lf 3408175) (lf 3408175))) (node (node (lf 1400875) (lf 756683909751963664) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 918829989012013102) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307900154029) (lf 1130538759688732742) (lf 130307900154029) (lf 130307900154029)) (node (lf 3539297) (lf 1044942872669356088) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 1098992666072973368) (lf 155653)) (node (lf 11745468587) (lf 7379472327789397770256) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 963865985285799982) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833036972) (lf 1130533262801600592) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 5033287691) (lf 1008895936393117712) (lf 5033287691) (lf 5033287691)) (node (lf 106114751733905) (lf 7379454321087469649950) (lf 106114751733905) (lf 106114751733905)) (node (lf 16309215443) (lf 954868681635692608) (lf 16309215443) (lf 16309215443)) (node (lf 69826975162455) (lf 1098986069003108360) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 114910844559501) (lf 1008913530458210348) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825655849) (lf 9371909846634584522782) (lf 3825655849) (lf 3825655849)) (node (lf 6376054815) (lf 96767426265100) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 96768029392916) (lf 3514795) (lf 3514795))) (node (node (lf 95119098552453) (lf 1008916280780783688) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 7527082324569524437036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1044926383417786406) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 8781587017975575740452) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3424627) (lf 9076734940747651481668) (lf 1335435)) (node (lf 130304007577771) (lf 7084360451406527102992) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 864790092018352180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 1071986464089030764) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81000834017446539126980612) (lf 864780749256523806) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308953267) (lf 774706004842872862) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 963880278936961096) (lf 1761367) (lf 1761367)) (node (lf 7986913337) (lf 1108015258624950280) (lf 7986913337) (lf 7986913337))) (node (node (lf 30238650327047) (lf 1144009973803499566) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056383) (lf 8264925063722461151272) (lf 2056383) (lf 2056383)) (node (lf 15101321425) (lf 1044920335231418382) (lf 15101321425) (lf 15101321425)) (node (lf 3522833) (lf 891803990382395414) (lf 3522833) (lf 3522833))) (node (node (lf 30239724199943) (lf 1144026463994478659) (lf 30239724199943) (lf 30239724199943)) (node (lf 56630687899719) (lf 9371810775139363586092) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 138002669371472) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 1098975077242667046) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 9076843033735778336848) (lf 13221601413)) (node (lf 1433647) (lf 7527136352371890192400) (lf 1433647) (lf 1433647)) (node (lf 1071978771065159878) (lf 7379562420672666271798) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577896691) (lf 91262015422472) (lf 16577896691) (lf 16577896691))) (node (node (lf 17043571204103) (lf 864783498371137576) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702859460773) (lf 8264952079822667284510) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761481) (lf 9371954912317672259668) (lf 1761481) (lf 1761481)) (node (lf 2089087) (lf 8707745985290935238668) (lf 2089087) (lf 2089087))) (node (node (lf 157232243326990) (lf 900827140072210486) (lf 157232243326990) (lf 157232243326990)) (node (lf 12819292335) (lf 8265006128515753967656) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 134150821412884) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 1062963868517138454) (lf 3359007) (lf 3359007))) (node (node (lf 6715398561535624495238) (lf 123156241973344) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259986953) (lf 7084360467899201519662) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542568) (lf 138004279394360) (lf 128108541542568) (lf 128108541542568)) (node (lf 3342663) (lf 108863462883384) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 810737552788455440) (lf 1153056760509939822) (lf 13356032135)) (node (lf 131403384938639) (lf 9371864802941729341456) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 9371909859828724056118) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852564533) (lf 140748628738056) (lf 7852564533) (lf 7852564533))) (node (node (lf 6420178585566483398790) (lf 783720904101576748) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437512781245968695334) (lf 7527172388865490616350) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 2056415) (lf 16844783624) (lf 2056415) (lf 2056415)) (node (lf 141304291655872) (lf 1153011674090078222) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 303139) (lf 954868679756480547) (lf 303139) (lf 303139)) (node (lf 12953559217) (lf 9371909852132142661672) (lf 12953559217) (lf 12953559217)) (node (lf 7852630117) (lf 17181925398) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 936845490522816548) (lf 3326247) (lf 3326247))) (node (node (lf 10920940896786378440740) (lf 7895918111459421437968) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15638012101) (lf 7379562416274619760686) (lf 15638012101) (lf 15638012101)) (node (lf 7315742797) (lf 1098986071620747332) (lf 7315742797) (lf 7315742797)) (node (lf 3359067) (lf 140751448440912) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548871) (lf 3309929) (lf 140753326932024) (lf 548871)) (node (lf 15772016811) (lf 8264916043329066860560) (lf 15772016811) (lf 15772016811)) (node (lf 12249124497688531386380) (lf 1144009971320356910) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 69826572574827) (lf 1130538760359821392) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7453250302387237781643) (lf 89619862257680) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 864788446912544912) (lf 8264898036627138740254) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 9371909865326282195008) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 1044943972181000200) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3422724115) (lf 810743593928343587) (lf 3422724115) (lf 3422724115)) (node (lf 4362543145) (lf 6715389554328785485864) (lf 4362543145) (lf 4362543145)) (node (lf 1827031) (lf 1130511268005314572) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 134152230699028) (lf 3211529) (lf 3211529))) (node (node (lf 125905424130181) (lf 954875284275494988) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907840344261) (lf 810742498443296812) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 1130534359494672422) (lf 7986864231) (lf 7986864231)) (node (lf 3178809) (lf 8707908128071660404772) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1089541) (lf 3424633) (lf 9076861041537218084932) (lf 1089541)) (node (lf 130304007577765) (lf 7896017190651223769104) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 900818889037381684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 1130538762238869612) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95117487743109) (lf 918841536971112478) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 7084333437505344225310) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856248672278) (lf 7896161338824648720460) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693418338862825528) (lf 792711609138135052) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10256777031044682629126) (lf 918833290969448500) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1400987) (lf 7527082322370501181480) (lf 1400987) (lf 1400987)) (node (lf 1843409) (lf 140747891392526) (lf 1843409) (lf 1843409)) (node (lf 3293461) (lf 108863462883350) (lf 3293461) (lf 3293461))) (node (node (lf 88859811084653856798556166) (lf 116555749425219) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 7822338316140471222316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 138004548419692) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 1062940778772758566) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1153051260938453072) (lf 1006706695)) (node (lf 61026049777679) (lf 864770300809052176) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978771065127054) (lf 864791191529979958) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577880243) (lf 747687700647411720) (lf 16577880243) (lf 16577880243))) (node (node (lf 9961376916589078724614) (lf 918826693899681832) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134152566751396) (lf 7527091324072197799966) (lf 134152566751396) (lf 134152566751396)) (node (lf 1843401) (lf 1144031961552912470) (lf 1843401) (lf 1843401)) (node (lf 210015244632158) (lf 9076861010750892507148) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 1288081172555022350) (lf 963877534855512118) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 17114325167) (lf 8265042157312772997160) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 137999849668630) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 140753058463766) (lf 3490079) (lf 3490079))) (node (node (lf 8486322024707295297670) (lf 1144037459110920259) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 7896017207143898185774) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108407095464) (lf 134150821412920) (lf 128108407095464) (lf 128108407095464)) (node (lf 3293515) (lf 130853695766584) (lf 3293515) (lf 3293515)))) (node (node (node (lf 22541129293829) (lf 900827137522073616) (lf 22541129293829) (lf 22541129293829)) (node (lf 8781505959783715651726) (lf 9371900831738748370960) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206733) (lf 7527172407557188288576) (lf 15101206733) (lf 15101206733)) (node (lf 134706416615636) (lf 114361021104136) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 44531361898505) (lf 864785690750451747) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322663) (lf 900806794409476126) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 127553751547912) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 96766553161742) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 1008911876090232867) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151792) (lf 6641611587432091074604) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564517) (lf 90170355810340) (lf 7852564517) (lf 7852564517)) (node (lf 3244331) (lf 1098975077108449316) (lf 3244331) (lf 3244331))) (node (node (lf 128104984289447) (lf 6346436645261274316816) (lf 128104984289447) (lf 128104984289447)) (node (lf 12175328511995280900106) (lf 8265006131814288850990) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7584194637) (lf 140754334285892) (lf 7584194637) (lf 7584194637)) (node (lf 3318163) (lf 1099008063262589036) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 7674737355146901635140) (lf 1204357)) (node (lf 59926403964941) (lf 7084333429808762830864) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301381) (lf 8264961099116549947444) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574767) (lf 1130533264412213352) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5167489035) (lf 1144003925214478352) (lf 5167489035) (lf 5167489035)) (node (lf 3691421747) (lf 6641602572536254922782) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650685304852) (lf 7822338331533634011208) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 140204310192311) (lf 1044949469739221000) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3556941843) (lf 900827139535339566) (lf 3556941843) (lf 3556941843)) (node (lf 1564861) (lf 8264916056523206393896) (lf 1564861) (lf 1564861)) (node (lf 1826975) (lf 1130531059214909452) (lf 1826975) (lf 1826975)) (node (lf 3326217) (lf 1098992666072973332) (lf 3326217) (lf 3326217))) (node (node (lf 6641602578041397330052) (lf 1008918473160097827) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747289221) (lf 7822239236948668891180) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 140754334040102) (lf 7986798631) (lf 7986798631)) (node (lf 3359035) (lf 1153052357497307172) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 8707800060372300988486) (lf 4630585349)) (node (lf 130304812884133) (lf 7084369458605781860368) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040730823) (lf 918833287546896436) (lf 16040730823) (lf 16040730823)) (node (lf 13577312605488510992464) (lf 1130538762775740532) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 774698310208405636) (lf 1008893184392585246) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987412501) (lf 8264925058224903012382) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650887) (lf 963882477960216652) (lf 16577650887) (lf 16577650887)) (node (lf 2089211) (lf 792724803277864972) (lf 2089211) (lf 2089211))) (node (node (lf 1302683) (lf 1008905279020367907) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 9371756729744811786280) (lf 12953559221) (lf 12953559221)) (node (lf 827459) (lf 16845766676) (lf 827459) (lf 827459)) (node (lf 3277079) (lf 135251742343190) (lf 3277079) (lf 3277079))) (node (node (lf 96218610196615) (lf 1008923970718318659) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430036103) (lf 8265096202707324796972) (lf 14430036103) (lf 14430036103)) (node (lf 7584161865) (lf 135251742646390) (lf 7584161865) (lf 7584161865)) (node (lf 3260741) (lf 1153035864956862502) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1543626759) (lf 92369916026920) (lf 9076861061328427384936) (lf 1543626759)) (node (lf 1360147563759845390) (lf 7896107262643771342864) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 62127843418185) (lf 9371846809433940754486) (lf 62127843418185) (lf 62127843418185)) (node (lf 958579) (lf 1044925280483049480) (lf 958579) (lf 958579))) (node (node (lf 9731956871) (lf 1008898681950502947) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 9371765731446508404766) (lf 31339772796967) (lf 31339772796967)) (node (lf 190221820510282) (lf 16844488712) (lf 190221820510282) (lf 190221820510282)) (node (lf 9445881521099734106302) (lf 78069083848718) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1581215) (lf 1008913531129298998) (lf 1581215) (lf 1581215)) (node (lf 21475369016) (lf 7896125290236420390952) (lf 21475369016) (lf 21475369016)) (node (lf 1990851) (lf 138001863180310) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 747687701855387684) (lf 3260709) (lf 3260709))) (node (node (lf 57727112241189) (lf 6346391609265000529936) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 7084369475098456277038) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 17181925432) (lf 16040960235) (lf 16040960235)) (node (lf 3244369) (lf 891820490170613828) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205138888510980100) (lf 918841536031588368) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106114751783085) (lf 1008885488885170192) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724066449) (lf 900825486107148352) (lf 114912724066449) (lf 114912724066449)) (node (lf 134705476960436) (lf 107756703383560) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1225023080250851336) (lf 918828892922937388) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135252212596902) (lf 918821192918990878) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101305037) (lf 138004682096648) (lf 15101305037) (lf 15101305037)) (node (lf 3260675) (lf 1107982274886811662) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 105564055928896) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 7822203208151649861676) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 140748495478820) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 1044925280483213348) (lf 3391789) (lf 3391789))) (node (node (lf 127554691580068) (lf 7527028265980833103888) (lf 127554691580068) (lf 127554691580068)) (node (lf 1925323) (lf 8265042160611307880494) (lf 1925323) (lf 1925323)) (node (lf 7315693613) (lf 1062958374113345606) (lf 7315693613) (lf 7315693613)) (node (lf 3473761) (lf 1108019660563857524) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1153030369411907652) (lf 1204359)) (node (lf 1351139264859291660) (lf 7895990169053459496976) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 121510062301325) (lf 7527136372163099492404) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718443) (lf 1108013062084804712) (lf 17114718443) (lf 17114718443))) (node (node (lf 42334217707533) (lf 774708756708950046) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282405043) (lf 7527046288075924013086) (lf 12282405043) (lf 12282405043)) (node (lf 14832804037) (lf 8265096218100487585864) (lf 14832804037) (lf 14832804037)) (node (lf 1112522164304265398) (lf 140751447654408) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5704687637) (lf 1008901980485607470) (lf 5704687637) (lf 5704687637)) (node (lf 2056381) (lf 7379481348182792060968) (lf 2056381) (lf 2056381)) (node (lf 23623114846) (lf 140747891376140) (lf 23623114846) (lf 23623114846)) (node (lf 3162383) (lf 140753998102548) (lf 3162383) (lf 3162383))) (node (node (lf 8412526040113556504708) (lf 112161125695564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 7822284272944942678060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 138001864065092) (lf 15638257863) (lf 15638257863)) (node (lf 3522875) (lf 96768163774502) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 9076843028238220197958) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 7896026197850478526480) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13624729743) (lf 963869283820683316) (lf 13624729743) (lf 13624729743)) (node (lf 1657386792527921232) (lf 140746883694600) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 918828891447050372) (lf 774711505823563816) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 7379508364282998194206) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150857) (lf 1144026463994773580) (lf 14430150857) (lf 14430150857)) (node (lf 25502318700) (lf 1062946278478807052) (lf 25502318700) (lf 25502318700))) (node (node (lf 2326548) (lf 98966986162228) (lf 2326548) (lf 2326548)) (node (lf 12953575607) (lf 8264961092519480180776) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 138004279394324) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 936856480001851414) (lf 3440925) (lf 3440925))) (node (node (lf 127004935774343) (lf 117660831318102) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259987013) (lf 963864885774172204) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 138001863180344) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211591) (lf 1153051258119880742) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 756683906732064784) (lf 9076870070726705397868) (lf 4764917767)) (node (lf 105015240155279) (lf 7822338300747308433424) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843418129) (lf 8265096208204882935862) (lf 62127843418129) (lf 62127843418129)) (node (lf 958549) (lf 91263223513096) (lf 958549) (lf 958549))) (node (node (lf 11745222795) (lf 92369916395560) (lf 11745222795) (lf 11745222795)) (node (lf 30239992635415) (lf 7896071241543333707806) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056413) (lf 137999849668616) (lf 2056413) (lf 2056413)) (node (lf 141304358772929) (lf 1107963581577740302) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1843345) (lf 1144021519950659638) (lf 1843345) (lf 1843345)) (node (lf 21475369016) (lf 8265096200508301541416) (lf 21475369016) (lf 21475369016)) (node (lf 7315726437) (lf 138004547862550) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 1153012775078117412) (lf 3211559) (lf 3211559))) (node (node (lf 31338833158153) (lf 7084261372214724771856) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035271) (lf 7896026214343152943150) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 1130531062973005892) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539285) (lf 1044943977013116998) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740205152083120300036) (lf 963849490866135056) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 106114751783057) (lf 6420223629252828135454) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839151123) (lf 918839884616663104) (lf 5839151123) (lf 5839151123)) (node (lf 8523800631) (lf 17180327944) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940559) (lf 963864889196724268) (lf 14026940559) (lf 14026940559)) (node (lf 31339772813353) (lf 954849989938020382) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338135) (lf 17181138952) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 1153049057485979662) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044227608610) (lf 918844288233209928) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1728707) (lf 9371729710346070769708) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 91269867438118) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 1153029267752779812) (lf 3457327) (lf 3457327))) (node (node (lf 3154485291) (lf 9371702673355143708688) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921869) (lf 9371864819434403758126) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307497500845) (lf 140750777180230) (lf 130307497500845) (lf 130307497500845)) (node (lf 3162467) (lf 140750642249784) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 140751447654456) (lf 90119)) (node (lf 11611234443) (lf 7527046280379342618640) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 9371909855430677545006) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 1130534362313244752) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9597722763) (lf 1008885487811190800) (lf 9597722763) (lf 9597722763)) (node (lf 7084346957107568115856) (lf 7527028273677414498334) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430134419) (lf 9371900858127027437632) (lf 14430134419) (lf 14430134419)) (node (lf 69826975162423) (lf 1107993268392067080) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14027202705) (lf 94568939651116) (lf 14027202705) (lf 14027202705)) (node (lf 35737953542185) (lf 1008893185466564638) (lf 35737953542185) (lf 35737953542185)) (node (lf 8523603999) (lf 138000521592844) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 936838887815544852) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 109958679560259) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 7822230229749414133804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 1130531060959739942) (lf 7449944167) (lf 7449944167)) (node (lf 3359031) (lf 9002947946860493013028) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1153035866970128452) (lf 1597579)) (node (lf 130303739125925) (lf 7379508356586416799760) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 9371810779537410097204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 1130534364192292972) (lf 16040911023) (lf 16040911023))) (node (node (lf 95117487743115) (lf 900806791725080606) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308920467) (lf 9371720695450234617886) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003799) (lf 1008916275210747976) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986815033) (lf 140753326931976) (lf 7986815033) (lf 7986815033))) (node (node (lf 47830836371463) (lf 819754099167117364) (lf 47830836371463) (lf 47830836371463)) (node (lf 1466539) (lf 783718701655769128) (lf 1466539) (lf 1466539)) (node (lf 15101305041) (lf 1130531059349127182) (lf 15101305041) (lf 15101305041)) (node (lf 3178773) (lf 936839987327189014) (lf 3178773) (lf 3178773))) (node (node (lf 56628540203047) (lf 1144026468625399884) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664485213765386246) (lf 7527172396562072010796) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781959) (lf 127555161251944) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 1107982276497424422) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 1153049061915164752) (lf 13221798021)) (node (lf 25841409253391) (lf 7822284257551779889168) (lf 25841409253391) (lf 25841409253391)) (node (lf 999913480043151502) (lf 7822284278442500816950) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443662547) (lf 11811340296) (lf 16443662547) (lf 16443662547))) (node (node (lf 25840603766799) (lf 900812295390167080) (lf 25840603766799) (lf 25840603766799)) (node (lf 103366241173668) (lf 810734801861902366) (lf 103366241173668) (lf 103366241173668)) (node (lf 15101239497) (lf 1144030862041284692) (lf 15101239497) (lf 15101239497)) (node (lf 1720444884563640414) (lf 1153029266142167052) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1288081172555022350) (lf 918834384642531382) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12819292319) (lf 864783494948585512) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 138005084798996) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 1098992666072973334) (lf 3408159) (lf 3408159))) (node (node (lf 8486322024707362447522) (lf 123152819290179) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874309) (lf 7379508373079091216430) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 129752774836280) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424585) (lf 114361021104184) (lf 3424585) (lf 3424585)))) (node (node (node (lf 108862792384647) (lf 819744752043212816) (lf 1153056760912593012) (lf 108862792384647)) (node (lf 7010555477762724118670) (lf 7896161305839299887120) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396644407632368042000) (lf 1008906379606097974) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7852433461) (lf 11811618824) (lf 7852433461) (lf 7852433461))) (node (node (lf 1187857) (lf 878297596391964716) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968695318) (lf 7822320294045380313118) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1826971) (lf 138001863180296) (lf 1826971) (lf 1826971)) (node (lf 141304291655872) (lf 792724803412082702) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 319523) (lf 963875879145439267) (lf 319523) (lf 319523)) (node (lf 141300197728433) (lf 1008898683024703528) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693637) (lf 747687708499165220) (lf 7315693637) (lf 7315693637)) (node (lf 3424553) (lf 1044931881579905060) (lf 3424553) (lf 3424553))) (node (node (lf 10920940896786378424328) (lf 8264852992934283558928) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15638077641) (lf 7527136368864564609070) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 1130537660042870852) (lf 7584194661) (lf 7584194661)) (node (lf 3391835) (lf 1099005864239333480) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 140753461166136) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 774698308261478416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 7084369478396991160372) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929839) (lf 140751448268880) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1155085) (lf 79172353941520) (lf 1155085) (lf 1155085)) (node (lf 864788446912512144) (lf 756691606333358110) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 64327135158293) (lf 1008911877164236864) (lf 64327135158293) (lf 64327135158293)) (node (lf 135805995245751) (lf 1098987168514752520) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5570207763) (lf 810743601377476654) (lf 5570207763) (lf 5570207763)) (node (lf 11511056563710617616424) (lf 7084324435803647606824) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 17114587351) (lf 1130512367516958732) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 17181310996) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499013) (lf 963882476215304227) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 9371756731943835041836) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 1130537658029604902) (lf 7449927751) (lf 7449927751)) (node (lf 3211577) (lf 1153049058962374692) (lf 3211577) (lf 3211577)))) (node (node (node (lf 872488965) (lf 3449251) (lf 1153051260133146692) (lf 872488965)) (node (lf 103915728511117) (lf 8264952072126085890064) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 9371846808334429126708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946257) (lf 140753327317100) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112709673787525) (lf 954870333990141982) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579221) (lf 7527055295275178770462) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134471) (lf 8265096220299510841420) (lf 14430134471) (lf 14430134471)) (node (lf 206716105818168) (lf 792723703766220812) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 10256777044239291965458) (lf 954862087988478004) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2056363) (lf 7822230227550390878248) (lf 2056363) (lf 2056363)) (node (lf 2105569) (lf 140754333843470) (lf 2105569) (lf 2105569)) (node (lf 3326229) (lf 114361021104150) (lf 3326229) (lf 3326229))) (node (node (lf 88859811120682653817520134) (lf 116561319690324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430052551) (lf 7896125292435443646508) (lf 14430052551) (lf 14430052551)) (node (lf 1908841) (lf 130853696135278) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 140748628885542) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 3473791) (lf 9076897076931306881104) (lf 1543577607)) (node (lf 1360112928808026126) (lf 9371810759746200797200) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1071978770662473870) (lf 9371810780636921724982) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16309182643) (lf 96768029392904) (lf 16309182643) (lf 16309182643))) (node (node (lf 9961448974183116652550) (lf 918841537642201128) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1098981675319574692) (lf 7896026205547059920926) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123159665344712) (lf 1144037459111051360) (lf 123159665344712) (lf 123159665344712)) (node (lf 141304358953199) (lf 1153051256375050252) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12819095695) (lf 1008906378532012067) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 900812291967615016) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 11812429846) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 1108015258624950294) (lf 3178789) (lf 3178789))) (node (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 12101532530700077023300) (lf 8264952088618760306734) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449976939) (lf 138005084799032) (lf 7449976939) (lf 7449976939)) (node (lf 3457357) (lf 134152230699064) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133315338245) (lf 918813493921341456) (lf 40133315338245) (lf 40133315338245)) (node (lf 8781505959783715618958) (lf 8265105194513416765456) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 7822320312737077985344) (lf 14027432081) (lf 14027432081)) (node (lf 134706416615604) (lf 127555160834056) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 44531361882121) (lf 864785697394393132) (lf 44531361882121) (lf 44531361882121)) (node (lf 104465887019174) (lf 9371846796239801221150) (lf 104465887019174) (lf 104465887019174)) (node (lf 2056395) (lf 138004279394312) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 936845489046421518) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 1008911880586788928) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 6715398563727063498796) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1044925283906158628) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 1107982276363206692) (lf 3309867) (lf 3309867))) (node (node (lf 128104984289445) (lf 6420223621556246741008) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679563) (lf 864786793483468846) (lf 1679563) (lf 1679563)) (node (lf 7584194605) (lf 1130517868967493702) (lf 7584194605) (lf 7584194605)) (node (lf 3375457) (lf 1108015262517346412) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 8560181070686570725444) (lf 1335429)) (node (lf 59926403915789) (lf 7379481334988652527632) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 819754095744565300) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324271) (lf 1071984265065775208) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1140957189) (lf 1143993478645571600) (lf 1140957189) (lf 1140957189)) (node (lf 3691405331) (lf 6715389548831227346974) (lf 3691405331) (lf 3691405331)) (node (lf 14295916741) (lf 8265060189303468556360) (lf 14295916741) (lf 14295916741)) (node (lf 1144050111280365782) (lf 1062963868517138440) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 5704425491) (lf 918829992434565166) (lf 5704425491) (lf 5704425491)) (node (lf 1548467) (lf 6641611585233067819048) (lf 1548467) (lf 1548467)) (node (lf 17114587295) (lf 1062934733606715404) (lf 17114587295) (lf 17114587295)) (node (lf 3178765) (lf 140751447654420) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113757855906) (lf 1008918477656555596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125907840311429) (lf 7896026213243641315372) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 11812429880) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 9076897052742051069988) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 9002947965552190685254) (lf 1409392645)) (node (lf 130303739076749) (lf 7379517363785671557136) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027382927) (lf 8265096207105371308084) (lf 14027382927) (lf 14027382927)) (node (lf 1657386792662171752) (lf 140754334679156) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 918813498284261508) (lf 89620801781790) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 783713204097630238) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 9371909871923351961676) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 1153012773467504652) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 1008905283517022260) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 7379517376979811090472) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 16844783636) (lf 843843) (lf 843843)) (node (lf 3293463) (lf 17181310998) (lf 3293463) (lf 3293463))) (node (node (lf 127005338443943) (lf 1008923977362178134) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 954857686519414828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161833) (lf 138005219508342) (lf 7584161833) (lf 7584161833)) (node (lf 3293509) (lf 8707908129171172032550) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 98966985793588) (lf 1153051262549065832) (lf 2617368583)) (node (lf 97318524510351) (lf 8265042144118633463824) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388905489) (lf 7896125297933001785398) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679253) (lf 1062939679260966920) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671497359) (lf 1008898686447255592) (lf 10671497359) (lf 10671497359)) (node (lf 31339772698647) (lf 7379562407478526738462) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 16844505096) (lf 1827037) (lf 1827037)) (node (lf 9445881521099733975230) (lf 936826793187524622) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1843359) (lf 100066497790006) (lf 1843359) (lf 1843359)) (node (lf 21475369016) (lf 8265060171711282511912) (lf 21475369016) (lf 21475369016)) (node (lf 1990819) (lf 138001997414422) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 7674593222366639472676) (lf 3309861) (lf 3309861))) (node (node (lf 31338833174537) (lf 6420178585559972954128) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512069) (lf 7379517380278345973806) (lf 13490512069) (lf 13490512069)) (node (lf 15906726059) (lf 1130512371275055172) (lf 15906726059) (lf 15906726059)) (node (lf 3391829) (lf 1044942877501489220) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605864921497911300) (lf 954842291477176336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318524526737) (lf 9371954874934276915216) (lf 97318524526737) (lf 97318524526737)) (node (lf 1008921229187940496) (lf 9371846814931498893376) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023543) (lf 114354578456584) (lf 2023543) (lf 2023543))) (node (node (lf 9731956877) (lf 918841537910636588) (lf 9731956877) (lf 9731956877)) (node (lf 135252682399910) (lf 9371864810638310735902) (lf 135252682399910) (lf 135252682399910)) (node (lf 14832804045) (lf 138005084798984) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 140749300678670) (lf 3293443) (lf 3293443))) (node (node (lf 29140078370853) (lf 105560633008192) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 7895990184446622285868) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 140754334023716) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 1062939679261130788) (lf 3457325) (lf 3457325))) (node (node (lf 127555161366694) (lf 7822176171160722800656) (lf 127555161366694) (lf 127555161366694)) (node (lf 1663115) (lf 7896125293534955274286) (lf 1663115) (lf 1663115)) (node (lf 7315497005) (lf 1130533262130511942) (lf 7315497005) (lf 7315497005)) (node (lf 3490145) (lf 140753864360052) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 8560226106682844512324) (lf 1335431)) (node (lf 1351139264859242508) (lf 8264925050528321617936) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 130306155323533) (lf 7822284277342989189172) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485231) (lf 1130538761970434152) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3020005381) (lf 783715955963707422) (lf 3020005381) (lf 3020005381)) (node (lf 12148170899) (lf 7822194193255813709854) (lf 12148170899) (lf 12148170899)) (node (lf 16443482325) (lf 954873079682203720) (lf 16443482325) (lf 16443482325)) (node (lf 1144050110474928310) (lf 1062977062656868360) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10182981059645083369476) (lf 1008913530592428078) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564851) (lf 7527055300772736909352) (lf 1564851) (lf 1564851)) (node (lf 193520556818512) (lf 747682759824424974) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244303) (lf 96768029392918) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 112157702848579) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 7896071249239915102252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 108863463579718) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 891809494383247398) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 1153049061244076102) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 8264961079325340647440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040681615) (lf 1008905280094470196) (lf 16040681615) (lf 16040681615)) (node (lf 7986913395) (lf 96766552817672) (lf 7986913395) (lf 7986913395))) (node (node (lf 918828891648401540) (lf 783718705078321192) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11363716797751741530148) (lf 7527082316872943042590) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1761493) (lf 8265105231896812109908) (lf 1761493) (lf 1761493)) (node (lf 3113076) (lf 1098975075497836556) (lf 3113076) (lf 3113076))) (node (node (lf 2326540) (lf 107214464221236) (lf 2326540) (lf 2326540)) (node (lf 12953575599) (lf 819747498674798632) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 129752774836244) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 936857579513495574) (lf 3473693) (lf 3473693))) (node (node (lf 100617059360903) (lf 1144031964036055126) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 1008900882047959084) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608430249) (lf 138001997414456) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227975) (lf 1153052357631524902) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 774708755769425936) (lf 9076897092324469669996) (lf 4765048839)) (node (lf 131404458762415) (lf 7896125277042280857616) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192777) (lf 954863184077553718) (lf 62128917192777) (lf 62128917192777)) (node (lf 958517) (lf 891803990382395400) (lf 958517) (lf 958517))) (node (node (lf 10671480967) (lf 107213658914856) (lf 10671480967) (lf 10671480967)) (node (lf 65424633258007) (lf 8265006123018195828766) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810587) (lf 11812429832) (lf 1810587) (lf 1810587)) (node (lf 17249059040) (lf 140747017994254) (lf 17249059040) (lf 17249059040))) (node (node (lf 1843393) (lf 900825483422752832) (lf 1843393) (lf 1843393)) (node (lf 12953575601) (lf 954855487496159272) (lf 12953575601) (lf 12953575601)) (node (lf 7852597349) (lf 138004682096662) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 96768029556772) (lf 3227943) (lf 3227943))) (node (node (lf 57728185999397) (lf 7379409277394614468624) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012103) (lf 8264961095818015064110) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 1062957274601717828) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 140750777352262) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1006739467) (lf 963849490866397200) (lf 1006739467) (lf 1006739467)) (node (lf 106114751766697) (lf 6641584558137745408030) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150867) (lf 9371864829330008408128) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 891820483057057800) (lf 7986667575) (lf 7986667575))) (node (node (lf 114910844559503) (lf 1008900880973791267) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825655861) (lf 9371900839435329765406) (lf 3825655861) (lf 3825655861)) (node (lf 8523620447) (lf 17181925384) (lf 8523620447) (lf 8523620447)) (node (lf 3416479) (lf 9076861011850404134926) (lf 3416479) (lf 3416479))) (node (node (lf 88255274378863047984037892) (lf 954873077803057219) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 6715425585324827770924) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 137999849816102) (lf 16443547845) (lf 16443547845)) (node (lf 3277107) (lf 7674737337554715590692) (lf 3277107) (lf 3277107))) (node (node (lf 3154468875) (lf 6420241635954756255760) (lf 3154468875) (lf 3154468875)) (node (lf 59928551710733) (lf 8265096203806836424750) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307833233612) (lf 140754334302278) (lf 130307833233612) (lf 130307833233612)) (node (lf 3195235) (lf 140750776483896) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p34724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x842bf84a1073d47168d98078a38720d43858078845f08bc1118332a383433c3de51bf8fda1d8a8ded16f0f5d45962d086cf22ca46ee2a7862aa373455c8dbd135101146d60f68f64a3671c543cf87c522ad46c615d811ea35f1b3c7c551ad86e20e9a8d5c6450afe15628d1d1a1234604c2845c377211500160278131000a01e28d4c03500f1469e1709194a34b00cc0178eb0a347463c3e051a18b2612a41d5519f80f20bde3f6871285eb0bd418f82f6a33b15cc2e4512b82ca44aa8cdc66d054218128cac16723294666413871ea32f059c0eb81ad229e01e28cac58b00b606ba8c9c16702160b5c0d7919182621d848c7c8190e690b460c482cd85a20c5c166518d89fe1b2c8c5d0770291433603290cca1b30d3486c467587c615d42e1419582da010c0ca46718a02448a304c3ef088d181633a85410ce114fe304853f0c09027604e9189a1ea17dc8c3c21d230b21043bbc8230eed022e2268445011603928c1c1fd04a546062c1819ca2ff021c05a517d8c8a19ba0e6c347069607328bdc34505dd45e62ab802aa2ef14f48bac53f0c5545ce3cf880ea2e315ec85f516f906a1eec8ab417f82ca00e410b817ea2db19148b2516b810e039205cc08701711a7e85683330c9a0aa234dc69b0a921a7a89dc313227620e28b4c16f0b52073279fc33f1e7d459e429879d86261eb43ce4789905e1e228b2c5a10d9e1a628b1c087016d458609c80b6a2bf05c4103802aa28f014c8a3515d85b206ba8adc01f0ab145662cb915786e20ea28aac29d0665454e0b785a50ab145460d7914fa10e1c2a8a6c65f0cba28aa8a5c0770ea31d448a4c8370e19451e1b883a900ee45163dd88350e15450e249883f0fb320bc3ec51418ab21adc32584f2a27f0f942e1513d8b32171289dc8490f2920ee26386e88dff20ec37f91398fe21472416c83f0d5e1c06380882c870b0dbc1c251378e9e44d641a87baa267137c2788426a26305940bf46478d6e191a897c36f0ac20f1c1c2512d8e361d4a323c64709e544ae15b8563007a0602894c20501120392893c51102a1449628b834f0db102ee05d8013017d448e7a1851ca24313dc1c58426a23f1ad428786950dad43d62fb86c09e93147c7a1c35b1e831fdc3fc87a89e5f142c7974f3f840a09d41364f3d8bda420a797c6b50dba3cb61a186d89e4f12b4781c7e30e911bc600786f10ddd3b7628f8ed98d9a3b5e42387ee9dab0d3436d4ed18aea0e623acc57703d6171a396c56302fd002e027800b00a63cb40778f3f1e8214b41b586e8801703bc034806b009e0144026804b0eb23cbc7938ed702de16ac88b81c91e8607a47908f3906f2012c3538f49096a0edc1eb8f3d00163c0a37cc6f90e591d660278051009a3b442d5804f009a012c87a8759222e10dc76a4759a1ea16ac027804d009609643ac81b3223a3b5676c8edd1da944761ee85ca9dbb0de43538edd07b6446e25a83b68eb316ac0b781cb03da3b643ac8ed4a1eb013c029804d21e9446628c8160a22f05bc2cf81ed0391002e15b809b0015098e044826301c944561528332a22713dc2155111853a0bc2887c21105191b6e35a86da8f2320643c8510d895e13ca883c377220d442e1bb816d008e00aa884c47f09e50b1616182c50665441e1d0846b073d441627b84f2a20720dc3945101866a058287fc583008e0e723dbc7ed0f6d3b4621b8ed09db720dc3a847598d4e1aa476e8edb0c8a12d434e46fd8dfa1d62397c6fd0e5d023609c808ca18f039c0b04745a18e1d1276bced704b23c9a87ec4f507de11b421350fb830a00aa879c43721e5438e8718744a1f3182c13647098e8a1c2487bc7ef0a3d43d679684371da543ce21a826ca1e31ad40e685a50b521b6a877c16f039943b632e90eb8dfe20ec35f50e990761bfc873c7f10a41439631480e304d9438e42487eea1c3368c21b8d9ea1bf153c33750dd840a09b286dd0c90a3d436635a85130c521b6286bc16f0b56073238dc8270e351cae395811ea1ab15842b3863ca1a720643954813904e204a868c6450cd9433e41b87b0a19b16ac0e547df90921f7a865c73b0fe11dd641e8774a19341fc3f850c7909220e23f1c7010fc5003613c836c8017003400580010ade0e140c090c58f6e1fb43ab50c3866e42aa36ac6b50da943063d88837101542fe2ea8600a17b1e0c417883ea177081413450b98b36170a2e6c2050bfa061c11d45cb8b9614f42e650b784720ccc0ba8293057d42d63828842a167023c2ef90aa9043168434c47038e062082858c847107142be83f90a6a15b05c40b98332a157081411f50a98b6e18ea853c65f0d7d4296381872301e5428e3d1873b907a1cea850d09106ad1dae19c820504e6060c84f841f04751bb6376876b0405427e0c18339047142761bd837d09e5426e23d84aca103420431e50998bde087284bc5ef0d81425614e9093840a0ce41995091a0fe1e8a847c23f211b060c147508b8afe0e7a844c74f210f20d43ad508590a61eae1ab87078e0e1eaa3fec6ed0ffa14ea3bec8230ef91de64248778a10718e43609081903e41fe41e883aa0fb0d6c0a5907b8f4241e64248744a0ef21443a6c7f90e99211e4248846a0eb0ce411d507386b641c642388490f4141be1ad906d81321d063d4813f0e0b1c143a047218e7620f4390506b8a020522834c3f50889) (ReplayFast.packedGroup 6 0xe761bb839c87330ddc1cc44418a261102107c171041d1eee03087baa23f0d2488f51258d6a449286bc06521ad43fe1bb90fea32310641ce4243864e0c84178423d847a0c64121509589b6112a7c5c07f019d3e262ea85fe9f0f15ec8f24f85868a42523b2c79f0ec91c4e0ec87129f070fbc2154f818b4246927b9c5a10baa1562729d1b70b79175e27484b88007000c72985d703c63dca7bfc245019d3dee28a8f5787de11122ebcf731ca6175c1dc800307963dec1e28f571efd1f5e24987f1107a1f5a7abc37700061aa43538f871f12471c25a85a7076d3c8607d80e49077428c1aa45d780063e042eb84b51f121a9c7b9480f82ce09340d6438786de0e1a2ebc5d7101e394a2ebcf730bae47b4729480f809e3c820d7c167035d175e7c085d71e411c4e0b3858b23d1175e38987ed0f261d8c38a879f101e0de400186a90d4e3e1c7c48f8b0b4e19148c891af05a63e148ca85871eae01941db83d71ef615842de862d1f0615e441d420f8bae083a7c0cf811efd46be00186a91f0e3e2c32291a58d9e1a5a7c0ce5300a63e043cf87152349464e0748076a323000c354869d0c8a3e1a8b9c57921a13e063e280031ecb16248ab4f07806201e2771c0dd00553b562c491b8902f1c548b985bc888318a476a439f888213ca05fc05b2325000e7b98e53017e3e047838063000615cc7c3839f0d4a3e221cfcf810ae23e0c2a08f731e42205c7ab82d71dc6075c02880bf0b3a12d434b86c523ae059c2c8824d0b9e06bc1cf861a800702fc7c0859d00060ee42e14f079ee63e0405f8f071f0e1a9488d8f889e0f02fc00183b91f02167476ec5730b853ac627f8edc902f3e0405f80651ee6167400183b922363e247b281ed233a1a947c3475b867a0bca226c3ef09e5112622484e308991ca6067871d906a1c72377c827102d0e9e029810b05c212a48c891d8817f02fc729439f8eca1e7c40e40bf9efe46bc7ab8f211f02000c1df8f7b0aea0ddc7b981d723a2017c0b38371077247bc3ae875b106e20d437787290e160e9c039839f008a3c1c758810b017d46be7c0859f00060ee47b281ed0b9215d47bd83bf1ca51e56424879506251cd639a88190e210e9e24684a11e0e3e1c08591b080073e0400183a700ca394c0258f571ee63c848ff85950b223e248d78f84a3bf16748ef51af8b3a0f7c25a85c30a8246bc34b51ff83ae0b5c0b3859d035e1d6c41a870b00f200d48ef8f7a874f000c1d38f80a3fb151c2e251fb86720b3a8d1c6450d2d1cc639882568f6b15c42ea86028e571c543cf87c523590e9e7298f7f1e420e9c1f284cb1ef647447b9837100963c1c085872b1f1212a416d91a28e573c1c7b991fb23f21ed47c388190576124439551fb9e0e47e47c3856b09220e1a8fcc57321a10e9e7bf85cb039e3c847298f730096474403c87130fda1d8c1d391ef85ae4762001c0031ca543360b790cc8f7f0cdc11c47b186ee0e7a398c0cf23321efa1d4c7b1106e017c1d44069906a1cc2001cf8100d2000a8f4c2d7035d47961bb804523dd47361228618a3970fbc225407b82ce01ea8d2c05323d917e62e785f88e3f20dc37780bf8122003a034c0bf00d21c7a40dc10b026101a605f8069039e3d948ae91c91f0a167c0b781cf039209147bf91e523d2163c40d8f82817f02fc028804d23963d5a05fd1d1017e46947bf51cb9eca1eec77151a5a39601e23ddc259222d02fe07391cd0f7600b401a91a51ef63d942118231017d47ce2a5854d0055473602991cd1f123e0c8fc8f571e4246861b882e1234247648dfd1bf0f851eee8e68f8900a61eec8f951f9a39a3e242c980531eca445c8e4824523d23e1440dc7c30b9e1fb440d861b0d8a3e2c8fbc36b0a5e1b9a8fac05300f147ce2c99156a3e30de42b8804507b247be211839ca39b47348f751df8aea477a8f5c50d09e547368f58f5700a247348f651c3a2b21eee8e187baa3d747ac8f7cf7f22370de42cd83df223547ae02991eb23db474403c51eb80a61c543cf87c51eca47a68e48f8504af163c8ab420f84ae0894044820ea3cf144c36d42ed85d60bb419951b58a66451a41dc66f10760aac1a9830e874f46d47ab40039f02000c1d347ff906e1ffc29d483b907619b28f2c571039e17120e5c16f0395478e2ce91e187b215d42e440038006073c8aec3df0b951c7e7ab81d71ee5000e0018f7287531ef48ac40039efe014c1b881cf03ae3d5c7b2816f0b3e07248e48259048a3e14771858f07521eec3df8835104e1c2c38f80cf000601d203ec16700a201ee2ca915c800301ec000807ca3bf0f642e151d386de00d41c343a79f02474c1d351dd8e761d1a8edc20d066545268a487b0a3a73c84027807b23971c2c41a87310b3a0de41ef83b7096a3e2479091cb05b63dca8e5c59d06f20f7c1db8f21009e1294098810b1e0d0e9e7bf8f8100a6474403b87130fda1d8c8e582d323b23d5c2cf87150f3e1f141b88f2123423e248e9858f1f0a3e2c36791db036617142a083a6a3b70dc4315854f074f0e9c2528696a3b3059c2cb81aea397014c8e880770e2a1e7c3e291cb22b23d5a8ebd1af1f0947562c99146a3a747448a351cb8b3e05bc8e551d180623c1a8a8c16705ae454403d51cf86e2059c2cb81af07560b4c252869ca39b1c543cf87c522b1472e8da81caa393096c88b51c78022)) (q (ReplayFast.packedGroup 6 0x1440f78f9100664574082872924ba06b41268eff086e410491f91c2a4bb3a94019875d0ec63b6c17b8079077248fc92e9040a47f3a9491f83bf008a40b292ecea5006638b4715852d08ee10cc218841d083213cc81684af0ade201c898801b0022084405a515d8e524174752904b22ba07bc0f68f9120163eec019859124ba0ee41e4902d008a15d43d88f19091a3d3c08582b7249e047c8698760a4bb41748ae81ed1f761644752805103de3e44019900b0e5249b2887d10f02f545768258ea524c23eec3dd8eff01da497475287bb1dfe01342cf872920ba498c816803500ee1c2c89a825722ba4102931c57507ca1722930d05d0b223a94028900b0e524974930926320820f64816803524db01e4935c70b24cf421c9278f4ea4c71ca441e8f4ea4c3067c8058f4f05ea0b5c59b525d9d4a0f0c9319040a4b715d481652598b2201440769145849a01dc8a781ac8e533a948a2925920aa496c3948ecd0086497292dc011002a004c930925b20594986752910b24b9496e1dc81cf1d4a0efc820859d0b8e402c2bb81dd1f211ca67f7925920aa00b40088ea50e52498288bc4371dfd1ca675287bb222e3bfc122804d00fe03a403a87290e1549669338ea4a28b417475292591d9a4514934925b1f220ee4752900b03ae1d647dd525ba4b63a92931cea523c6447481683c920954516752802f228a41049318eff009a03a403a870d0e161c6438e92691d4a03a403f804d24d63e440e98fbb1fde01947bf9116a4d71674752802f039e15dc0cc8211014a0fe4935902d0806412c1ee85c6a4d70f641ce52639d4a49ac9319054a4d7018c0e78ea503b63eec7f7825924cb16ac0e451459d4a451477f926524d34154933c1e32015499675292639fde1eec930cfbb24bf075c8055145805e03a48a252599d4a496492ecf9124b70774805523f9d4a0ee41e183bf247d45160269144a4b3402c92bc1cf1d4a078c7f7905524ab08ac922514584ae451403a52538dd61c5c05251c187f2455c8e08384a4a300fc15b8180a49f016c16b81aea49b16040cd524b853a0d141795249867242aa923c0b1085149162bb8198a48711fc8f552418f721bf40c051d1a3a21d3a91fd04b205a15d43f5523d8b32170a91dc59f0aee072c0e4819b1f0a066291cc583033548de8b386c8a46b1c6c37952338b060662918c22b033148be28691caa45b0dac831522ba1a61d52914c22b0169489e20c8476a44b0ee41eb83db205a412c31890f0885f162c0ed81ac885310a426d842ea44746bc1f784d70889488613285a521dd208e1328822a2a3454441b521f868e0bca095c10b025548761b58160a4371fbc28e5219867a0db290bc51d0f2e1fc290ac6311ed5484e14e82c6a42316a40e4520f841a1562906c1cd2411482e27384f1088d482628a8150a40f1664902c5710b89480e2b9913ca403100489751ff8ae647be2cd85c4a3db0fbc21251e986920cca8f2c73b0279476602d8712a3af048c3784e53a2ae18c47294f818c8a3e028e8d13522b1473e2ae86330b7920de01d8836a37f15ac1c351b98a2a0d1c0a851b1a362033a41ec2d7107946de2cd91a2a363466437951af87de109a8d5c07f0de146962bd8f82a343145c0a843f387e602328cbd18f001d46462018384a2a34304878513fa1e2158401f880b219e0e1a878c5610b7921262d183b6907b45648df9180906f100c8974827904e456241ac4e109d2111a417d07f212d209e3e287650359209612d88238b4a0722401c4d710052066869800e902316ac1db48078b3a0eda402c0c90de1200e26d84469003017c8e747f980a2465a3fbc1d722a11fb60b790f08fd70ddc8c847e986ee46aa3f3c05f23411cb602f91ee82cb059439647ad8aea44fa0bec16502f905ee0b2817a830305940c0438386de0e0a1c4c36f071106c60b381b08357059c0d543ab86e20eaa0d6c1670359173613985cc875b0dc41d6478b8f5a1e2a3a1c7ad0e851c963d687248f331fe43cc47db8ff21fda3e8c7f90fb51e7e3fc87d08deb1e7c37a46fb8f3e1bea38ac79f0e291e063f687808def1fb437b47c38fda1f0a39bc7ed0e6d1f3e41187ce8f93208c3e4476990461da2391c8230e45190e41786428f8f20bc3e34783905e1e0a3b3c82f0ecd1e5e41e87968ee320f43b845d39092174a3cdc8490f351e1e42487868edf20643b743ed904e0fb23b6c8270ed91f5641387d48e3320dc38c46eb906a1baa321c8250c85174e40885d28a77201c29d47e5900a14ea3e6c8030a751f2e400853a89ab1fac26a479b8fca13523ccc7e909a91e5e3f384d487db1f2c1f647818f9a0fb2189c79b06251dfe3cc83128ee31e5c189429b8f020a6a3b7c77f0535080e3b782028edb1db410146f58ee2080a007c6f5001d1bce379800e8dd71bac00746f78dee003a37dc6fb001d46562a7860084af016412b518180be47620e6c16f039915a60b6918082ff15a40bf515980be4562893c135224d44ae0ef912a9e5b1ad47964ed186ee3b423acc59f0eb1098e0308262822704dc08946518d6e1942369c6b50da51b5e35a86d68db31ad436c41c982de07220e3c16f038d06760b6819c833705b40cd419782da065a0ccc16d033107160b781c487370ddc1cd43a186ee0e822eec6b90bb90ede1bc83b6855305cc154448b86fa122a0a8c13502a1) (q (ReplayFast.packedGroup 6 0x3e423fccea51e3200c43948fbb2016075c77f804d01da01cc38591350e1a1c64108822b1d9a01fc05283f9080640b487f83b922b20f5c82045358e2614d42998f191d4a402c3948fbb03ae00c40b38eff009a3fbc71680790ff21c343858245048e3b6c843828f051a06bc10882d502f63e4411581831d9a01fc07486f1022a1e54512905f8f420d6a0bdc2b702f538b67f78f190e26156c752900b0e523eec0eb80311dfe095c1dc905f20aa166471685c70e1a1c2c0f78edb210e3e4491282b7048a443a82fc3b90ab615842b1855f205a3e44831905e8e273c64752900b0e523eec0eb80311dfe01348e4904b223a4154389807300f203a41e58ecd205a14b48c947138e523eec88e90551d4a402c77f804d0e16421c3898f4ea23b47248258fef1e323a9480587291f76075c0188eff1c5a1c343858edb210e475c12292249c5b3a940268257223a01e40748ecd247e38b2912c7291f763a940eb8eff009a095c0d685971c5947267f791c920aa3a9478c80310e523eec80581d71dfe013407680730e16421c3868edb23ae09140d582d71e9d475e147828d03de08448988f90a3933a9478c80310e523eec80581d71dfe013407680730e16421c3868edb0b1644ac21781af1f223fbc122828f051a0bfc18181831449464e1f092269eff160c7bf51178022066a886c649055141760e48f8503951f863f084aa8e531ca47f74f658b06011c1d04e2b805e451a394ceff0e52095c12d85a5039e072403280111d4a49a482083711e9e073c752804d1eca402c0ee8f9124ae3b34017807f01d214e603a870d0e1644d438e9157235a033429c91d68e53095c2d28eff0e5241548e481ed00ca41047b28e2b0e1a3b6c89e8ea50ab615dc2b98f91006649dc0c04f659d4a0ee41df925b0b8d1ca612b8eff1d4a1ca471583cd078a412c716c435208138ae752804d08323b347158f91006601e2715cea503d208ac02181990b0646a4816472984ae096c2d28ea51dfe013438591351c563e440f487289c571c3476d900b22563c62394c1c900ca41041e28f6484af095c7a740ff84b203fa20cc02f009a464a1eec00b0001095e7158ea508323b340178729009e01e47168f911d4a013c71584191d9a41741ee90550b0e1ca438682f7219e203412b904b24c2205c41b90410ab6157c816905f008e489425087b084af095c7f7506389423dfe02387b084af1c2c38e9135210e38b47c88ea5009e38ac20c8ecd0e5241748318eff04ae01fc074914520823eec88685ab03d23dfc0e450638e1644d4715905d07ba41542c3843722ae4102716cea5009e38ac20c8ecd20ba0f7482a85870e52158c40b904b1c5a41048d987291c563a9420c8ecd009e00bc03c4817805e161c0778631102e01da716cea508323b3488b83dd20aa3a940278e2b08323b34017872900ee1c343858edb0e3a05941088fef20c610dc77f807f019e0914083836b051938ae1ee90551e9e38ac7c8856324d538ae75283b907ba41541e6904b078a41041e5902d1c5a38ac2c190ff008e103c20a87b1092e10cc279526b88323b341ee90551d4a0f3482583c5208249ac0178729009e01cc75283dd20aa0f2c81683c520820f3482583b908323b3401787291c5a38ac386870b1db6421c0c0910d24ea49e421884b2a4f3105424e83990afe49de78c82bd20bd44361ee905520ba3a940328063221949d675283dd20aa0f1482083cd20960ee482e8811086e44367dd92791dfd12ce259910ca4d73a9488bc0e9222d10661ee90550e523a9493583b9079a0f141e5904b208240b402284190fd643fc1cd855b0afe3e44246905f00663c647a782bd021648ae9158180a4d73a94935804f1e9d49ae1ee905524d63e442b192750e523a9403c870d1db6060480582b71e3149ae93a87291d4a49ac77f804d00f249ac77f92771fdd49ae07b804324d549de752804d00860f7482a905d0e16421c93b8fbb24f3093421747eb87aa1faa93bc3dd20aa08ac0f481990b02402c354905ea4eb3a94936c0311e3149ae8bf822b1fdd394e2c38e5287bb0f747f752678ade0e1489883f9042202e28b7d16f0e9d48ee2ba83e30fd701143f5443d83d648ea1cfc43d073d498e15c926ca23b01cc75243dd8e52417488e8ecd07ba07bc0f68f9120163eec2c88ea5005e498c78c926724d601ca933c2b724ce3a94017874f013205ea939c56f070945162c8802f01d24512936c56d03010f761ee85caa38b0efc8ab43dda38a3e441ee83b91d4a4474766802f24c61ca482e80ef00ee1c34867919124e640b28c8c56f23214716752911d1d9a00bc394926d24ea16142ce904124c6471475243dda09649b4752911d1d9a00bc931872920ba0f74820858f238949d62bb85c4a4e70f6482092718b1e4982937c3e30b8d498601780ef228d0fc61f885dca4bb16742e35255853a0bca8aec40301f627d207fc0ff051544767529261223a00b401992551f2144768ae9261020a498c394905d1d4a44747dd859124de1c2c03c83b9247e41042ce84370b8e3bfc2bb824d1f2249740d6526fa0ba16448ae92630e52421c89a81ad049a3bfc21b9041247e455a88ed15d24c2498c394905d1d4a1eec77f926d00f21c2c89a8257223a4102936c3b90b95498e7528051009a3eec3dd8efea45748ac08f5261a0ba07b47dd85911d4a) (ReplayFast.packedGroup 6 0xca40c4931d07960efc6d38d9f0b3a4674165531d99be00b4989c3850f721c5404c8075261f013c6a74b1189be13c41bf842d1a0a36ac20385670e2600b418d832d047e4c7466f930f1b2e4c4c5c281891622078c0eb8da71af2167c8ce8ba7070a1ee438a83df07ce367c6d1805301de01d28cec3b923394c4e6999313023a2e9c5d683cb077e12fc6d388071b3d4c3e699837f09be13b46d884a3261d4c761bf80490e254c6e0278072a6330ee40005317880e0f2c1c253158eae0bdc1ee5313823a132c5d65311870a452403b530f89222eb2978c50125e14c2e027881a91ef12d4179471391ee1c4a937c379089d239e09c813524dd1c4e389831b065a08fc27881370646137c09c81351b5634146d78d692616085c215842d06ee00ac0b782691af2239c1268d2324df11bc072471386360cb411f84f1026e137c09c8dab1a0a23dc6b48217261610ac2168377005605bc2a28d7924de073c389817f1b3e1d3c2cb805f210e06b409a889d087211bc69180c710bd49be0b78d790a9a151445e81d524de369a985cd69042e04dc09c930f080a101c6d18d9b06ee00ac0b785451af20e741f18cdf03e6074c45e48f79a0a36ac18d832d047e13c409b84df027205b48859311005610b46cd81cf06f2101c2b3803b1b3e23dc04c9313070a1ee466f871526154c4e1df8cdea62304dc09c819902da150c015530f826e04e447a88f700551c4e27884df261e1c4c1ce530f87b207ca986c3bf228d4c2e029807691cf04dc09c88e711ca00aa984c0a3027d4c1e0d981f6a60b1e243d245d98d7217642795303841609b2980c37706f6109297fc4ff25fb4aa476b851ca5f713f427f8c8c8ce7152429e8672a5f34ba497bd0cb0a394bd697492f3a196147a392c52101e61c943fd52f182964bbe871851ca5db211c83c92c30296182c060844ea5d714342eb844ea5d3026409f52e789fe1404571503387de10b274ad01f1d2a0efc81952e587920f1c75152e3a04e3a241e6902a9f1b395c7c681db1eb509be2c0819c836b06d40f8426b84de0c8413552e183660bd296fc69505e53046184830318214b7640f863aa5b718147fb52d983664b5e1218268a5ab0d3436c52b58cbe17bc35e883f10821e0c3bb92b4a5a70d5c968d0710d954b3e3bc824ea59b16a40e3409d83fa0272965c3b50c114b2603081c4a58f07f42f880a304394b1630a92c38a0e1b32960c5b71fd50fde3c182be811b0fdc04652bf8afa06628ddc54923754af633e829522ce1b2a95dc64b091520b641686bea1f3030487c47738f2a1dcc10d52b98a263cb20cbc57d032d4ade0d0824e828342d40a052b582ee086c18882bea567185436452b186320c5418b81b304d21b3c17852af852a0bfc15f52ad83fa20e442087790eee1c0c128821b03aa18da955c8410eee4a9a954c4ff0f9d4a9e0fe821ca54b199c83152a3836a00aa950c3f701a6023294fc1bf22f54a7637b87e4a537140c93052998ca61afa94bc84520594a5633386be9e7b185479e528b83060a7c16340ad815a4a2a949c20504ee0364314834d04d94a4640282f4a51f060c163528d8c2a1b32945c0a700554a260c181f0a50f0a7416544e389c610aa1fdc3fb09254a162bd87b0a5071e644215281a1421afa93fc67705e949f628387cea4f70d5c3cfd0910d8110263cf8408a4f316dc358509b8a0a04a433f909aa0c7418c35f414d8a0a04a433f814d05ce49de3c48748a4eb071c86b8623089149b62d281c6a4d7120c089526983a63e8a3eec7430fb920ce3838832a4c319ec365525f8afa066a92dc5b70c79495e84086baa47f177c360522d83060b22913c3b30ab1489632982caa443068417251d780c200aa72fc5411cbd472622e8f3ca3871f6c28d51bf8bde425c8c9d18504351dfe14a81a10efe1df4128511d8d9641dc0a54785811e05d411c42c18cce047416087850f061c1441f81410d86023c887c5df047d42f637a853aa0c742f41605055a15e212a825c32704754106190823a881b134c206502d8cba1afa805c33f04d93fbe24c84f29f771a2436547cf8cfa1b2a205c7cf08153e46380883e8f9f1f3c39f4f4fa14e2e323cfc79f10853c962c081969e3308e410485fe9d9b191c3374ea58af219bc72fc54f0bfd392633b82f29c8b06cc13348238aee065a3fcc7230e951d463a887f900be017472247f98ea2397c02d8e488ea3013c02880531e4914ce92887510001095e752926d04ae14cc22190411d4a10e482583c31fde3b3429987bb1f76208c3fc82571d4a110c8e190409047095c29988231d493b3629982571d4a3b34411c05310453b36299825710463a949368ea520aa0f142c491b31d993bfe03092209d9b1fe403c8ea4885f158c019870d0e163b6c8438165030210bc0fe8ecc87bb0f7403c4ecd8b16014421781af052a094c716c77d0efd208e2219040858b12448df408980260224162819a8ff314cc12b81cf100a1fe47dd480580c2208a3fcd25f1d491ca616b830e8e2710d421545338e523eec7528eff009a3c64018900b03ae14cc073807303563d3a29ac043033106ae3858069210e1c340b3924f05ae042c29b81ab100a04aa299c533245a3fba299cf191d4a402c3948fbb03ae00c477f804d0e2614cc29a904b01da01cc386870b1db6421c0d68fef048a0a3410887f902f6)))) (q (q (ReplayFast.packedGroup 6 0x18c8e38d291a7e03b40188f21039e4c6c0d58dc69e4315dc18d83290596066a40bc0071a2e010c0b681370272442c01583791bbe0eec6fa43d988a213c427383d900c244aa29bc04309e2137c09c80bd24661092000c1e300010f660038d17008605b422884f1026e139c09c802b06f2111c0038d170272010c22884df09e204dc885842501ee4582003c451011e14dc69483d91e42205c6c48061000e07a43dd4f2187b233c422884f109be023c21583b9079243fc6ef481799e2453c1ec8cf101de14dc694845109e2137c047842b026e04e440b8e131e42001c88581ef22ba377a790c051033e018c992481799e203bc017805100ee1c3486783d908a213c426f808f085620dc6ef90ff085f132c7b243d999e200bc07785371ae20f6470983cd03c2158c7908d8900a2205c21780769e4314dc694808f027204d4030800704b23c823ddc25900c2209499743d98a6e34a404783d91b121eec03083a687b335c499c8ddf263e0cb4047831b048233c40e983d8a63f4cdc67843d999e201442ba802f01de14dc694845109e2137c047842b00ee1c2c89a83d9073a4c7c00880fb000d0f661ec91591be94ce6678802f01de14dc69483c9232236ac3dc87bb0e2a3624028853983a601da29bccf101821144278808f09ce14dc29c83a72257019422345398182114427884e70896371c29b802f01d601fc99b8539039e07a40f684191ae2384c3868edb225634fa29cc25b009a49946fa8d5b06e214e229bcd890a6e453e0eb8dc68a6f4cdc20c914f0a6d4cde1e183cd079237d470991df1bbd14de03f804d1b12356c0b3802f08321c3499b81af0a6e1bc40858d3ea66f0b5c6e353358a0e052a999c5a7076d4cc62ae81db0b794cbe27884e724ca1112996d07b06b149960329264a65704d40b0532986a60582993c3c324e14c966c48d5b1bea371c701859707861fda991c5712479206640c811ea64315c42e3471f874e341438f8d2301d2337a38fc04b00c6018466f8d9f1af2353c2cb816706e200bc6998d970216075c927871f0eb94c7e52880a314094c5606c8108a36b01dc38690cf236a0e12986c1eb0b894476283911ca1e70f84879519d8ae2171c2a385fea1bf437c30051738b1e451a896d12d0149422684481ac9a0700cc0178d02a1e712841cc4b118baa454a33acd9b1b460f762bd930c874f0e9c6d383dd263a337a1eec3a71b4e19d48de8b11005a341400383dd0772337c1e583cd078a366c6d18d9f008e105c6b4839921e606043ab82f723390f761d38da70cea00b4682800719be0f748b98d96a37b15842b18d9b008e35a28b9c70d1db6433c01691bd1b3615841c3848d22e61a9c6da51738d5245cc6d851bd808e35a48958d32962319d4003857b0afa012233ac13702724c540158543027204dc98a802b06f2367c58883a71b4e001c9898d9b077a337c02985890ac2341401d8675091a46f41c3467596220e9c6d380072626366c09c8137262a00ac66f91791a0a19b46d88675263b078c6cb467586f2367c1de8cdf007634cc33a82c4a62b001c58893131b360e9c6d38d05065a0c6c0b68239262a0f2c66f53159b4e05b46b4816f1af207540f988c7117a0264051885b08ea23328bcc137027215548bc53138af60f84986c417073943ce2508d33057a36c2588c007027204dc879802b0a8a2c42879cda3074e369c68284f109be0ddc1bc8d9b084e0f1c20183e912f90e9e68284f1026e137c09c83a721e600ac1bb8d9b261a368c213840319be03bc43a8109018234141bb8d9b080636e409a88ad0a5e4bc44cd530d874e1d4c4038006a3e7077403c50f3800e15c4588c32d063605b42a982390c011d4e09b813923e50e9e66f83a7039e001c27884e70ea62c441ef92050b321112588ccdf000e0e9c3a981cf0ae2171c27884e70b3216742224753839e15c41f385c70e27365c2cf81d71af119d63dc871507b90e9e1d38d9b005a341419683230cea16142cc859f0b3a09a46cf8cdf0e264c3238dc3b907be0f9c6cf92711b4519d61d38d9b005a001c2b88d051a6619d42ea875307720f7c1f38d9f1b4644cc66f804900a603bc201860300ee063c0c2870d165a433c08e83828ceb34cc1d38d9b005a001c2b88d051b5e19d466f88071b4603bc1e492711b3e0f7c2e4871b03d635e2403c57107ce170a33ac049074f001c2b880471ad2337c33a83e5074e170a3a9c5710b851c6e02888072236353c2528db502164c6c170873502610e9e6998cdf0b3e16742cd8d79074e367a389c139026a039c07480e51a45001e3898b111b36011c6b48cdf000e19d60ee8d96800f1c4c6d58d051622366c0238d69042e337c016817f0ea61d5c38d82f70cea369c8798da3080a03bc1e680a5000e01da879cda71ad205fc3ab82f719be46746cf83c521e519d60238d691b5634140bf875705ee34cc66f802d2626467433a8d9f0b3e166c6bc83a79b6a0e9c6a7531387ca34146d58d69042e34cc18d832d047e13c426f83290856368c7688405094236c416782bd1709467621b8d4f1a4603a498d50f3a62a05fa588cd051b561c4c18d832d047e13c426f837f0ace101c2168b11042e35a466f802d233a4c4c196832306520f2c1df83c91b4e367c6d18823086a446c21b81eb21e636bc6da82f91a46365c6bc824d05b22f628ceccdf0636) (ReplayFast.packedGroup 6 0x3b6c939913107f23422026c5710792368c20f85fe805b00040038011074e01146cd802d077e0f246cf8da30b3a201a016c011074e34cc0218d69008a366c01680ff1b2e4c3c026919f0ead108e2cb8826809b15bc9284001800e000402683b91f0e356a026c04d1b4d05960b680430055013600086fd009a05940038d9b1b4615ec3f54165809a000407f800702720594008804b1b46107c69480bd01ce084411b853282cb013437e842302ca013437e8379000203fc196832304d235e46d18daf00a220f402181f307b610dc6928b1c907b001c20f80ff026e04e4694802b017a039c0b682110a6720f46b441658dfa00040268165084710d46d1416586f23c84021832d0646059413681f924c905961d190e0809b000437e8d6f009a01140b2804301fe35a46cd91bd1a6614cc6cb416581fe001c07380ed1b36348c2218daf0b0e18c4878880b219e3b6c2118d6d017501366b786fd06f2000407f80071e4205946e1804d1ace35f403b4d67826e04e40258051005605b46b3404d800235bc0b28dc30dfa0de479080ff02ea07cc6c48077009a35c26e1c0070272039c05a8d6d218a108a6b8cd7100ed36260038d7d8e1a433c2114d71826e04e402580510056347c07b885a82cb1bf41bc8f211ade000407f8139017a458410880e71ae205943ab82f700ee014402680f71a3d35c60038139017a08dc6b44d6f80020f5400346fd800203fc0038d9f00a61bf41ea80770e1a433c76d8d6d0a7e108e1fc841f0846368c8978d9a9adb03fc0038211046e05946b443d582720f5237ec053000e04e407386fd005a00d405b84231b351bf607380ff000e04e46b680b71a5202d41fc84231b46084411b8d9b225e35a43dc86fd02c935b6073858901fe010c6b48d6d008a366c8de8589238135b605d821122de0592684c21101790f5601683d49a07367c0b78061228e04dc09c802d006a00ac1bb8d9a87ab00d40198d9b1ad2108c11b80bc80030f546cf83a700961c7c07f8da7078a16247158589078a46cc0008d088e2715841c244198baa1b3c31543d588320e9c032871300c6004407f8007086a0f546818d7887ab0f541ee4d039b5e340c1d3804b0e3e34fc3b182f700ee356e6d383cb1b3534fe2c881ad1a4b09346914713874e018c032804b01fe001c20c84350e2636bc6cd8d791a46369c68283cb22891c4e1ea871288330c8c1d38063065a019413380ff000e35e46918da71a0a353c6d1802f079a496420c8daf0e1617542d19087234e36d431586cf1b7133b686d86c08e27105c87f40ff800e03fc66f871319c74c746d3471399be1c4c0e7857109e2139c90385c9100e0f7c22247bb808634fa301c46b0b9503fe07f80068adb380c6718d7119d903fe0e784f109be03fc692857d0ada08b40218047084e180c66d87bb1ab5180e8fe860299b736246768cdb03b2338a6adc4f101fe34940e7856d0022139c6fa4d2581fe073c27884e719b21eec6ad8ce31ae234946764d5b81fe073c66c87bb09e2139c6ad8d251b85356e07f81cf19b21eec27884e71ade34966ad83df088d33666b68cd919b607446714d138d2a0be207fc10701fe04d4296816106d633f207fc1cf1afa15b411680430022073c14582450522384c6c480ff104a344c1b58dd29a27078c6898d251c2e03a403f804d1b8e0ee41ed87311be1371e27884e71b8e113a6c4cd891bbd384e1f385ca9afb073c70183e71ab635b66b681dd03ae359a6b6cd7d03a635b2701cd6f1b87370c0f08d6c9adf078c6b74ddf9b86076c6be4dc7839e0c8c19481e303ae36146d5c5ab219a019447b83b69b13078c0eb8d849ae3077c0f18cd89adf33b40ee8d6e9ab7167c9904d3f8afa08dc0cc4d29883e4582301c5710c05345e09b81390aa2154c015456d845a4afa0d5c56d057a48aa003cdab000e380c09a8107035533c604c88e48fef15fc87943d9865a0c6c09c80b70176010c11d41ab8a5a05841b58e2e800f371c6ef8377000e345c0228e131e4236246788e250fee34a402680ed07b235c40198d5b1a7e06ac0394f21826e04e40b780650055377e6ef8e138fee139c2788451088d377e1ec8d711bbe15bc70980e719e20f247128d3f0a66371a712c1cf0fee0f646b8845109e2139c0e98dab1b1201946fa4e1388a2137c27884251bbe1fdc69483d91ae2001c68b832d0636139c29b9161042208ec0088cf101da0f24026883d039e074c6c48df5904a112a41ec56f0082452c89847f787b235c40038d1708a204e409a8dab01f214dc108883d00c61fdc0728ddf048a098412c80410ade38946c4859119e2074c0289089226120f60038d171b5603e41ec8d7108a2205c67880611b12074c6fa8cf10786356c41e8dc6902f13c42738139026a039413084448fef001c68b804506ee11446d580f90a6e0f646b88137027204d403180e500561d4c130825904e638946c491e11c26075431888dc8a6f13c426f8139017602d4022842487b3001c68b845109e204dc26f813900860f64885853687b30f6422884f109ce111c0038d17008604e46d580f9245114de21287f701790f660318cf10096001c68b845107b214dc3fbc22b1b550f6669480ed1ab6205c1ec8d891e42384c2c587f71b8d3c860f78daa902f0f646c480071a2e010c1dc8817009633c41e183cd079237d47098ddf1ab6)) (q (ReplayFast.packedGroup 6 0x423c166533997322eec99c8aa2a6af35f40b05355864e0c64196920ea6a70c9c18c82c8a4df0dec93753519fe23f4c2f78303173138be48089050ab127267b88fd31fb63fac717804103be49024e2c9c5139215629a7c5ef176142468488d288bbb0fd42ee534d960e4584579534b853e00aa9a4c339212642b41508558a68f093c16e8144a68b1ed497453438bee1b04421870526114d0632982cea4571a4c91544ad88f212b299fc08f267b1cec09f533b84d24c8c13653398252052299bc4df09e214dc2155331869a1ad4349868d241f42b49078332a65f010c8bf5325a14240b2991c06103954c8625f8c88a1bb0d3486e531f85420cca98ec0c702954c3e0948144a56b150429e869ca25744ac16752738dfa2d5a938c1910479499e3258558a4a306847d4524386220942919c38b084948c628b834f0db548b63128558a4571a342ac522998460d6c3d1907f205a132c61b479f8f3e0d6a90fc20907e147f62358428a0db41b41ae51f1811e04fa8f0c5050295475e1ac87a323ab1cec37e51c588d644828e0c46b1f0546f630f83f0a36b37d487a51b38f460d6a8d2c0432461468614e8d04a33f04a48cec505029146668cc865d099633128cccc91232337d435f51798bda11748409160a2df0a746e3516989d210928b0c5ed0d81457639d92e8a2b7062c0fc5151a5d22f028a7c60b04a1452e84b9147a16a4ba28a2d07f0d8144ae1938240a1e717bc7f850e18ef21e82862c29d243d42360c181f8a113143422540898272022202fc3c100bd1cc62c593308e53075c394405980b21cc27ddc3c722a13e2e02b91449ae30fbc6b84f8780a647127b9c34925bd3d96018931a9e4f0c2c95a4f21867248b20bdc03d02f5394e01c9190853705ac14d476f82d61dba101c16904051bd60b486f48ddb05a4376476d82d21db21f6c37307d91e061b987809c2f09cc70b4e458a0e1b2a6d1c5091b45200627a88009c5f010493942c5807e0b126bec5151af938ae0239232902301944084569808e15a2712c3431e5a3dcc36b4e17869a18940db90ba9c27116428f4e0386b2428c98445318a6211da6fac8451be31c1c1ad4ddfa0fe489435f4dc7836645ea6e1c5031f7536be27484a29b470fbc236844a9b13141c83c884702920b6c3654d7d8696038c0a844b78b4e12dc1db4d7989fe14726b8d1a5084d35be14f883c9adb1ba486c4d67853a341429982651ab71ba48924d4f89fa147269fc29d06723e1484682c69a673c9c0a44d2986020d723fcc14b0ff203d240cc07f006e2062692c51d1a473b5c3654d17868a3912684c517069e1b5a682c34705dd340e1938317030608ea41ec26904da021c8eb48278672412c164480187de11b421547eb827e1ed63a188450d811d7e03091688e37130c63846758cea112a384c70902951bf604d813e8ceb45ac03184448a670d3c8d0442385aa093a210c413084213ca20cc2d305ae0b6c7738ef50b52072a1f1c0410ade0e1a1eec4f707de490a0b2c137027205921eac52b0dbd017e02f8e5281fb11ac30440018002337a05ec0410ade44c2026c02122b500b623585fe800300b400080ff000e01346cf80bd01fa368c1ea84231b5e0f8c1d383dd08310f8e00383e307aa00b40268d9f017a03f427884e71f0e366c29980f7088d14ce07f8007027202dc05a83f9042208dc6b4856f0ce9108e00383d507c603f46d1802d009a367c05e805301fe04e42c79271228e455c68280e701da1ef47c380b51a46433c76d8d9b046e499c6b443d5805e0f5468243e381fa368c003802d009a367c05e800101fe0f946cd803507c6166c20c875287c70f8c00083e51b3600d407e8007005a01346cf80bd09e2139c2998423088a007c01080070ae203fc2ea85590c8a17fc3008db107f2084411b856b1ad219d61c290c52261108e000853307c60f946cd803501fa001c016804d1b3e02f402980ff09e2139c8bc842300ee1c2c8439135100235e4223802d01fe01340038d9f017a03f421186751b5e163c6814675827204d413280f701c9108e6d18d9f00a613c4273813501ce03b4691916b088a091413284231af114ce07e804d09e2139c22280ff009a367c003802d017a03f46d1800107ca366c01a84190a6636d42c983e3228e04d407380ed1a4609948b545338a6636d220ccdb5083203b469180610a6735e43f38d4e883347546da43e380020f946cd803501fa368c003802d009a367c05e80530ae203fc278832d0636137c1d3871f1a0a109c010801f00ee1c6c201870d0e1636bc86790870baa16643da83850ab2481411c856b03d636c46cb8d790c8a01ec6da43dd8b3236e427884e70832038422340fd80020f9c0038001005a0f746cd8035009a367c05e805301fe03f41fc841f0e3e46d207ec007009a000427884e70a5a11dc07e9323089d0f761f183dc817b0ee41df83c30ce9013629983b9009a018c6918379005a3c846bc8051000203fc00393231b5e34fc126875f233202f438f8f8b1a0902f61dc83791e4204e48f88d9b0792368c20f919d017a08dc0f84533809a018c6918379005a3c846bc8051000203fc00383df264636bc8a28d3f1a0a1d8c1ea82f724b201dc6d180e71a5101361bc802d1e4235e4028800101fe001c09b8139074e00ac68b83d523e205b46cd8d690ade013403c870d219e) (q (ReplayFast.packedGroup 6 0x370c094918aa87b319c568941b18d150ee5928b67151a506c5b4543982aa50d29e0d273216a4f028e8c46323a148de16c8247246d38963228e24a86f3be416b8edea86b34fc9d5c0e7051d145628a93aaa8673ebc73281dd1eb950c6371942f860a3ebaa16c06124114ace96492089acf1b2c6ef884a9a7f039c13f81611ace09fc0c1833901ce34fc909941d1922039c6258bed2566323a69fc13504fe1ad469f936e9acf09fc6b390c6a857182c36c4d67a342359a96ec5af03e9359ea0e827f17da312c64780e71ace4ace959908f1095359e13f818303ea16bca0e8c9101ce1ba4892860b191e0aac6b38c73211e118c96e542981ce3e149cd813900021c7c01585df01660f62a13c33d05dd50962738332a8470a741775077840a099c85d80c10c1641dc99a54218322209aa0fd26d259a1b52a0ec353123d506e30a91d520ef41dc96154198a064a32a0bc4050d81505614982c6a82739640ea8ea2a8232c0457d86fd07ba2bca9a0d3410d7d503e34a86daa81b1e841ae54038f0e211c722940305c9502e37e92e9176150268f287a2a80f3b040748ef6a80b47748ea52b38cfa4aca8ccd1990d91500e55a81a11519500671582cca7ff4fd49fec0e91cf94ce65dd85052671177610685dca7f716d435953f98c1609529fbc6770db54fd677c92c91f5d4fce0639346a7e31d1c9c95379a6f21bf29f7cc0919922c1c65c939323ba1bf29f6c50520f94fae9d28b24a7d3110499d85a904d14f9e0c482c6a7cb19dc22053e397fe068462e536f869e145c9b753e18402183c12953df867209049eec327058d4f6e0d98d04a7b32c940638a8ca7af4f4c55153d5a296333a9e9d14b160d4f468a58c66a79f3b8c13653cd875e11226b7c31f064e35ba724ce491c894f2e7bf93c989b213a421653c79a0a05829e2c29f24d54f0e10c817505994d2e0b9934aa7832d9c8b08b56a77b2cf46c48a8ca777070485d50f9a58643e499a53b381ce4d5a9cbc08f0fd54dae83f873b027e1b0404785df2491247e073891f02c1138e26b84e2923f35f448f5151863e0b1a48fd397123e356e9b38c08923f356c1ad87a30e761e8442386e501ce4e5c1468fd326d6454430a891f0d924eb416d8f36a11f41fc39d83391bbe04fc35f86c1064e023c329908ea72f0d6c3d180e726db4dd41ad87a320fe4a6439d8339064e4eea48fc35b0f4241e48ea87a30e764ecc1ad87a1108e0a741a38d05033e05bc17986770b521b2c36484fb0a06182c0a880c100c24b3c0e48bbb0d1e247a9b2c6b904120cca9a3d0790ef24d1c3ca51d58a0e4c72870c839108a36243d54d5b9ab64e5c14e8f7321c20d6c3d1873b26da4eba870c29d1a0a47540cf85330c1603049b290e126cd4e5e1ad87a31ab61cec9cb93aca76317bc0fe821aa72f039c146937b8dd20c0c7e94d5ba6ee356a9b4d37b1811423e2ef908e9ab7431c28b834f27620d3c28b80e71ab64da430582ab0d8a0e349de8c0917ea118c1ad87a70e461c0c07a863b00e216bc9cb8b24a77b356c30593bca77f4de409e53bd86b61e843d187790e7641fc12981fb0672039c94c93bb859a060c147935fa47e4d7a870c25521c20d6a9dcc5130db14db63d087a320f21cec9db51d5853a48c468286930d1a067c0b7853326da030448f906f16f1247e967835b0f421e8c3bc907f1bbe475412786bf0d820c645d886530bbe0fc4166818b123d4296852874aa76f4ecc9c993b5a5d22eea9d9d2e915454ec60608150a75f4ba45bc53ada5d22e629d5c15126e3037c9b853a9825214149d3c35520f605229c6c7870ef20684180938ca74b2a349c98b60a7471bf457953a1811e444a9cfcddf24530a4c3ca5199862209241724d67871a48a48cc8d67273b2e848a58c8e9dc70384771539b826e0a7c8495251a72204f26b3cd6702c10ba6127831105d1359e19c896f12e61ad409a8517069e494414e8d671a0a0ccc29982f30412037c349922b03921ba42e08f210db21fa4221843907d1494692886291ab54946625834f0a2e356c9b4861d0c4649443748d08a4a325bc4b986cf24a2060c0fa85c10ab20a843228f20a4a32fb45a2828f24a14e660c782cca72f060c0fa53959dda4b247ce5393818e47829b6cd0526da072293ad2c924e91e2e910878b10894e4685a86bea71f1ddc39f537f861a4dfa9c6d2210622093a9c5c6fd18b14e2637e8bf89f9b3f347ce82490f29247e717855903fa247a9c3c35b1bbe1e8a9c2cddf0e8d4b3e1ad81fd259e1e829c1c66d05954dfe1818b3ca6fb0c9c1345379a1460d6a919c4f724654d4683d835a871b48a48cc93570dd20e34289835b0db21e8c18f83151bbd0e36374937926fa0d6c3d1907f26fe45849c1828d071a4d429c1c33906b61e8c6ef85a10542131434e53818baa08ea9bfc35b0f4641fc81684cb19854df6374829d26fa4ddc1468df522c20e347f885ef205a27262658bb4871b0ee429f90bf0ab615f41c6857113914dde14e9376a6fb0d6c3d1873b26ea4daa9bdc0c7160d4de63748d0902c14dde1ad87a326eb0ce46ef537389ee42729b8c0db00554dbe3f6936d80c214ca9b1d07f0e7648fc9b1536ba5d22efa9b4ceff02a14d9e8a58b78a6cb2efc60481fd06b643841285363a6be4d861938ddea6bf47c411f535d853a377a9adc1fb06654d6628986d6a11f) (ReplayFast.packedGroup 6 0xc7c19c928f00da0cf47cf90d7068250ec0e3926d259a4b242cf836320c93e9e3b686f29f3f3e7c944806d068250ec7cf83631f473f4c7d481d71ce53e7e1af806c99c718a413844198a0e462c961406d8832431c6be806c883301b4671827508313b4e33d8c6099c73b4c0368f9f038206fc19c827506da05bc36f86b50c523e14a148f3f0e3e150c46d80c1011e171467180f09f3f3b4c036833904ea0db41028ee70dbd3cd666584bf19893b9e31484410b524cea745c3bd1d153b4e19c806d04ea0db485d86290dbd253e9c8813e82fb21143614089a80e39ca036c17d283a039c0368ed31dce02240dd816106720a7409a93651e42060ca0e896f12e607e44a782f2811301b40738161283a01b40be8ed31dce060c0444ee781ce3b9c0b0942d053a3bbe79a81c89dcf2fb45a281c72592167c77380c724122b7a769d41d00da3b4c62580e723420582769c17d251250740368bed02fa50747208b448da33e8c0f18e5a80db05f420c806c811307e42cf942d21dd01b6036817d02aa0222364ce3f1d5a03bc77744db89ae136c2274089a4ca0ce41b68ed3053a0bcc33b85a90392018404486c9156a377c4258e4518161b3c3688c090b6e45e47958bf88d930ce41b68ed3053a0bcc04485a90392018493286c90b8a0ce4a1246c98cee0a7477380c71bbe212c7cf850d0d2a0b2c58486530d921afc30588431e561c149d14f9f818e0b2c3228f810d2e1b449b48f2b0b6e45e45794ee79c7e3b9c77640898cee0a7404493d9151a1a5488e8b689e47338c66f4ef599c236640f18da89da749940cf81c724da4b34964859f1da62c945ef83051fa219fc9758c029da73b4c79180c715a24bac1828b010cfe3f42769cb3d27b23b4c9ca82db1de93cd62d482f29e6338fc71d80eb1cd93cae1f7844e9e4738fc9ca8ee783c63bc2036c17d251201b24a7c6450ae6156220cc18306720b1c1938d03213e0b762ef939680db508c03642499cb63b9c0748eb481134e149f5406d82fa01b45ef8b25060a399c7ce81db03a63f247af81911e560b848f78fd080db055419c836d0112092459e8ad1018e10649de8ad1167a012c03182dd1cce3e747e28fcb00da01c40ed8c5322b23f243de83e707ca433c7e38fc30ace10041c242dd967a0b7472d81e303ba3e8c7a98191129e31a42898e47a27a1714721c59b0db5253e06391d5223a1d1c35290ea85bb031c4a9894f0672075c0788e471c86023c04b8091021608fc37883270e66377c9f8813084933f047209413151a018c1248d971b323e7479582dd05c204a488e8fd116c22da43678fcd278220e41ee902d16b909261248e5b1e463e7c16d8129223a3e9c5b08b690d9e14349e083ef088a11ac5a685cb078a3e8a124c2d705aa0b640a2911d1e6a1d1c5b486cf0ee20924798408982aa0ce40738089167a2b44063841924b64ef67738e3f03ae3bb292dd12922d608fa20cc5df0d8220e442090790e064e4c6308c67098a496c2318c52811305547208fc10672039c54680891b2e3664776912922d60ccc11c8eb905260b0c04d814d1f9e2d5c5b0865d07ba2d72044c419151a0ce4073912901ca45ac09c8239047e06442ef86c11072210c83c93bd0e0a4e940a28b6924e60b5c35a83dd01122d7432e8fa4a46f0b5491b54139dda3b4c16b8ee688333bb420c8ed29f834f640638ad11c8306841828f9c9a7f143422246d5a82639920becd3f286a05f436a829d1f8250e41b582f30b520724030829d067239042e29425832215cc1644cfd99fa34b2720c29d067250f4a128e4106664da411085b71d4640240ee8f8ea87b15b41158e4119fb33f40748d1ca84b375471181e319fd4f8e2d4806103913f0614e819f06722c945b38fc127b22a34a0d8b690d6a0dac88f93eb0e961df412a824f0c1607eca128f2c9f832d9c0cf833906d63f045b49125256720142994fc1853a18546ef877b04aa3bf606091b88dab34fc0be9265286a071c93692cd2592167c77e8fc128961b54832d06525d65102832ce41287a4da40638b0925d61854580868920c93f06a1d836b0da93bf60be8d3f256539067208efd03c63be26b3d3fd1d8505f6a11817d287234fca258d6717be319c2db943d27c63ee42e5942f0ae63f04265865d18b94f8e2db917918b22f7c56880c712a2255419c93e32726318428986d90dae168430e868b0ab206442fe82cd27be15cc0478f8f2012077407853e38e8e1d2c83f8ddf0e0640b41498c5d0ee2132c1248c5308c618ea6b3c3391ace4fdc60483050b6e3ebc80485cb285e15cc80884cb0cba4f8aa17c5c5227a166c36a53f7834250ba6b3d3f71812302c55a867d0a0e0c142db8d672026402415094378b361a629fbd443285d4a5e09e8743252d474630593f682fb34fca1c943b0d6a2a345b38b3d164a4f6446b88db06720844155944b278251349d281450a261b6436b860b0c46187434585590ab606440be8d9304aa0f743bd90ed16b905f616b94371ef210e4221817d200e47447ff544d96ce1d1c3a5907f1bbe1c0c816829316ba1dc426585cb169a118c2da8fb9049218eaa25c36b2869512623194478b6a18eaa22d43d17bd3cee24584f28e43182c95c40f1827e1c840784d218a0e3cec0a482d90e9a21447224d1f9a42347c1995443834250f2a20cbdf1806302c55a943f8a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x27262f78e30923f0764732406d81ce058416189c906d6247c19a806d27ae436403682c3068a0a749ea92690cea50c2a35c5f7197151a62bb85730599247e036891f13920b0c1b590d902aa01b415593d127ae4f5433e850724fa44744258851108e031439d907f0e9a05240909431120623fc09e813f205a20629ead3d51781519e30580c104d5153e2a785470d3951963728fd2a8c715e4300419383260b32a30c5a90d39517e0b8816f04d1517628786daa54707847334199858e50f40cc408d9dc6099c04692a2a79f15f430051db98ce333c7e08b0693932724036891f923e4e728b7c6b923b527268b7829d28be2722313c6210c4e15628b7c2c3067e0cd41b686df0c5245ba914c5470c0145be161833f066a0db44e486df0d6a4ba49c8934522961ce4329865d0bee330c65c922903f60b2c220826906520a842d483dd0d393f064238fc120f2211c99a82df018245bc3ca5331908e4b0a8b7c1fb04d9272603682c3139245bc19f833506da0a7448286df058e50f40cc80430e3e4cc42205269853a2a8c33a9269059527260aa806d17320b0c19f833506da4f5c36f945d059a0b2c15089c903164f3c30f86251c5d4f3e03682c3067e0cd41b693d70dbe51745cc89c905a20b2c14f8327120224149e749c9977e2c542db83051f923f3c2e5865d1391517603682c3067e0cd435a8653129e1afc0478ebb10721c7c83c933907ba18a422086450d2219b4a1e832728ba4cea9edc29d27b5517e19a9225272148a619a92290595517619f86b50ca61afc41c90792672143c36d83dd0c8a19b40c5942485bf141c72282df02914c7e35b931ea6074e4458a5109a21209b28bfd17f016a006c10593032213099c2d281ca9e6313dc8844ebb8132026c5d846c99e621b2407480ed1d75516e24384f2a8b3143479554578ef251561279453833e0bbaa28c19f229d513e165943d0c8e19b296fd39325be2eeaa26c65d1de5489e225844907ea489aa21c997133600aa29ad43d0a6a0b1a724c8390d7d19d64238e48883f107c33a543d858e1604165541d8cee12e210ec21d280f461436153f185920ccc0ba81fb04354f4e2f686c2a787501c5bc53b5908e391275ec36b1d7946660cf82f08fc715f485f42c3a83a0b0a0d2c1a7034a4a72256c8470f0e46643ca42c3858601b42568bed17424ba404c81fd0e7e1ddc9e144ad80da356c19a82c302aa4f4c0368d5b02aa50f49eb80c706d64fc419a82c3177e0b2c194829d17321ad4289944d0e8e1d2439d907f0fc6502c816944307de2ed49da84f70a0a19fc09484ad09e551365cc9339028a510c421870528160f745da865d1f9e3bcc16d82d71fea512e3af8fa4a88745848168bb128830f745da543d82aa01b46ad93f106860cd4161836d287a4f4e165829d23364f4aa1ec0e700da0a2c16682cb03160a8428986d90c3a188c71753f180da356c0aa93f0a87307f43ca94318e724ba2161c2c3286150d68b5801122fd50c6329806d123e4e445d0542d8b6a18f2a15c69524a9504e83c87790296094c27d942a8eb70a743ad4e6186be3ae2321c5a90d310b0e0aa865300da398416194130c8550a614e8f72a827194c9c8519b818e07f404c92e90e721cfc9a387772132319a321d3f100da0cd45518643053a3dcc8cd464380da2a8c0638bbf11fe240c1a1865317321afc41c883f108641e43bc93470e0a4ce40a2814b27c20c440ff813d027e143c092810b09a2025c37d836b11fe240c32986d90dae182c30e86230cee191412a8e2f0c86069c2ad853aa7e301b471fd40727ae07f404c92e90e721cfc83c877723aa426466742c380da194c7308e3f066a504c35a834327ae0b0c14e8f732722466e0368bbb1bbe4fc2161c06d0ca639849eb9391018e194c0368b990d7e20e44219079268e1c1499c81fb027e502c047871f06660f74161919b284b15cc0fc541380da194c7309391280f2f04551941b177d4e469c892e8a4d320e494c4e5da3aa108e3a3874b0ee21df42114e3f82aa01b43298e6101ce0a2c71f80c11cba4f44a029268a7a34f445cc540583420c149ca4e5d867a3972756c74302f938fe073806d05163ab419a86531cc24f5c06392131c7e49a459e51ef813203c2730d391275d397614e942327c60bca71fce3f1dda07747704e4d9cba39340ef8e609ddf02645514ead82aa3ab42c0806d0332004c008804323de0b0c77794229d5b039c2c0806d0332004c00880e5008607141458eaca77b2de49d793a381324e5e39f8777043d4b769d68c69280a2b42934cb15151a4ba40fe93470e7147be073833d06820714072835f1d5b09247568b2516f2026475c81d71c753ab612491ef03422c549ec80991d5947be59e8ad1018e4ef2721c5991c8534ce33f847b0a0a34ca8d0c20504e608ea8c5c19f25b945668b5801122c5396e72d8f6724d239ba72dce5b03b607847a941c3811a189c01581c304e145460748e66a08341041b64e5b9c9e075472d4fd181363b0a7e6c5a50c553f1628986d90dae18749154f9f8b3e1712036c06d1f3e0cfc1a590c69f83182c9614f9f80da3e7c1a1834f218d3e7e036831f06724a3c7e0941d1f3e32440368b450dc6431c1a38c4b259a0c1433e90129f833f040c1806d067245427e0d41d1f3e2fb40368b451f820d1c62581a128613f068638f9f80da) (ReplayFast.packedGroup 6 0x1fe458a52dd867e0dac7e08b151dd635f45464fc180da4e545984eeb967a42cc7e092dd16d139261608b3d00da2cc414a81c51c923bac5a282fb06ae1cf43d087a316ba1e5439d907f03f649cc09f86bf0d821fe604787f89dd70dac7758155167a01b459882950e7a2d7454693d91b2e36649e083dd029a2d829a6c11d02791fe632985df0ff14a961aa90af0f451cf608e92a485830b049d9873ca6074e545d050638e7641fc83142c1838a0dac39e833f05824f4410290b320f2211c8ed8c6921f2055456851db867e4b72160c1c506d61cf4981815505fa01b416093d71b2e366432f90a727223f3c4a788390c0a3aec83c83dd26710b0617e8295067e081485982c123b64b7610292dca3b741e48ed8d971b324d345848cc5233e332c1ee8cbb272f1bf485a9160a69b211c7e08dc315f65044580874307ba21149a653958cbe4e429b3c65d27214d7e41c90a6a6070dac036930302aa2b12981c33f00da30fc8a58b8b040a42cc7e08c4125bb3b9c31490baa1671ce441c9063827e42cc360473d8e7a039c0b0828f20c51e2e3c590a6a0c701b43909063182a312c1ac906f0f421e8c5cc873b20fe49de09e813f0d7e1b0415a808f0bbe1e540fd823ea0c701b43908eed052a51949b78f9d034230245f6936706b21e843d187950e7641fc0fd935e9ddb01b43908c23179e0d640d087a3272a1cec0608eed027d1cf60e2836b0e7a418c0aa8d971b3201b460a8bdf15a2197c8538fcf1072210c30290790e0a4e4c9c5923987ba3182831c155038a1cf41b5836320c61b7c289909103423e74886d2cd24da1b6a848cc090cbe16dc7e78fc90ae6391a831c06d20c5415682a927ca0c72f3c56280c728091cf603683050e791fe66d78241038f0e541c9819a838b418c0e3806d166207143fc5063838e3bae0368b3105fe2cf20e3ceeb01ce05846be81c69fa3449413085329e7b3b0c0ca8f789dd7071c19f836d04ea071473087f90fd13ba604c939725d11fa603687e89cc33984732c06d182a319c5cc93ad0bde05dc9d14e6180da0bf43f4cb8b229630fa3bfc06d0efe2f3a0e3c06d038e039c14787e89cbb01b461183550f464fd473e873b01d204fa690c04724711dfe5bc81772779071e0e281c700da30543bf87f98cbe40423bfc06d0e7b0c2c60a43f78e7641fc09e82bb0d7d0a1e03887f8838f071c182865f050d0b9e094850505ce49dc0a4428782aa01b45e781a1158a031c9fa41c7838a0c1480841c58ca6071498181c50ca6071c5cc80991d5a17bc63341c7838a071c143806d0e42194c39e829507ee2e8484886be8e7b01b469042878ca643640aa93d7050e0bf414a873d07ef05dc1fb92e88e7b0a1c14a8bc1287e374c6ea9063129e399408e94411d750a1e0368c3f171602642f78eac838f0714329806d01ce39243bf82870e42071c7ce873d275a20ec625473d80da06845e782950e7939260368b31162a2c9459e829528711dfe0e280e705161dfa39ecb79275e05dc1fbc3f70e791dfe0e2806d06da0d0c1a081c71c921dfc7ce81a1179e2de40bb80991ebe06547304e49a5ba2f7a3bfc06d05fa2f3c5628b8b1882031c0fe8e5c838b039c0e281611afa1dfa716c5730cdd1dfe0e280e7051e1dfa0e3c1c70a9214f43374e25a5022fb2690d28118451dfe0e2806d0efe347e03687e98e423f4a3bfcb31168a2cf417d8fd28e431c8460a830718951c8617e8301184509261838fd2838b0714112c33f04ea0db20e2c15504920db432981c503f608945928a8d27b21c84a1d422583f6194c690941f03f6194c68f822515a2031c390d4131c910896111822504420824103817103f6039c0d0872101820394031824f0a261dec36b86d90e76191431184390fd2013421485731c9a0fa403886fd192d1c8671287210efd38960d0806d158a031c7754d1f8ca601b45e78d1f17bd348603694451a4206847128ac516122c1c30a877e9c4b031c832824f052a38b2690cbcf1a3f0a5489d86be838b09241b68f3d1fa209042bc81c511ae236ca1d85131c4a1b5a0e2c5790bbe01b407f81c50d6a0ccc324c6490cdd071603680e7288a347c0e28d21034251dc063906505fa35fc774833301ca008c886506580da3104a0d8c3e9a43194c5e78c0b156a0bf414a86bf1f5e20e469082e12805347ea22806d003a443419990651a3e06849649432a0cb2f3c17e8dd49fa3023c329894e9a3f5114036801d221a347c86b92cd038e49b42cf90649e7b01b4073822b0b024934023822d0026005400881c501ca443479e8fd10d6a0ccc26f84f108593f46a1d806d288a3f4468fc1a128ee031c68f5477958a0bf47d74fd1979e0bf46ea8cfd99fa0cca79ec1c500da3cf435a833309ce45f436b4f3da87601b4a228fd10342347c9b480c715e62c2422e8f3c9fa32f3c5fc82fd1fa10926329806d06420d0c1a0835f287651cc2ef9445049208e4a3ac08f1d5b3ab409f424981ce1eec926801300220714072824921ca068417e8bcea8e708fc11d8043249951c60128017016d4ed602182c69da74ed47698c68a76b19f433f8ccaa45b02645d05151a76a1e82872ceb91ddb4544776434b8696439230fc61f245951be22783af08ed51b66c48738a863141c0a44daf89ee36bc21652698ae619b42a485c49ccb3324161d14b177501b60368d7d0585)) (q (ReplayFast.packedGroup 6 0x1b04856833310860a94382813f011e42ac11c857d0336006430f826905da1102774c5df215639960478e649d8318a486e4da7927624dc2db91791866369c2fd85fd245611026d3c6b5040a51cc855823b0166066c2bb8fc91b4e3f9c19986a505463fa4367883c9d7301b461f830b214e197c41f88430f061c1409f808f0e3e42da481c6df050d1dfe0bb8ec1032a3dc2143c1c703460cf4777827521b2068c9eb87e9048a0a1c3bf890302ee3ba2481cbc11df2447412c927e8eff01b43bf80991e7a05dc3f4477f818601b45df8b8b120623fc5e0877f27fa04fa143ceb9050e07747748bc10ba241e499a4eb99d723cd69748743108a429c3f44eb9818603140368bbf1716240c47f8bc10ba23ae43bf86750c1a04f4149811502323e9c3ca4eef838e068c19e836d062e0c6419b8fd3034643649eb8eef050e07747748bc10cea1742774d2e91dd21ce42f79079266a333a143c28720f21742777c0c104da182c75cc5d126624f52730d0a715891fe68538c408edb41e44238675064e43e22e8c06d0e7220e4974813d0d7e0aec5c542b1840a418c425874721f10a1e143933523de2f02143ceef01e1071e0aa81a3067a071c1b585d1050e0ac418587f90ed924768088e2d20111db61b5911f160e4da466493ef2726141432f87470e7641fc09f934d0ed90ac62e88c0905621fe632f85b7202240242b9942e85630c2c2e8428783460cf40e3836b0ba2039c145821105621fe4143891d1612185432f85b7201e40449019008923b0b049a686fd1ba63754a0d8cbb198a429c1ee8839199641e49c94287960e333c9b4850723aa1d1c39d907f0dfa04fc9a68cb9011e330c27b923f050d1fe648d891d156a30246058dd51ba61fe49c4934d17fe0f746018d1fa14e42c494d47f98e721dfc83c80c326690ac60d1833d038e0dac2e880e7051608441588f350ff23ae23b6c08f19861b0c27b85df050f3e0c8e08451050e329a158c91b123a2ad46048c0b0562141c04b80910eda1dfe39c8743108e19d442292c305261b0435f86110c1a1e542f38659217917460368bcf158a419488f8c3b27261d1c39d86fd027e30cc047806d223e30ec9c9874720fe24dc49d902d0d821afc61b85df0ca63f141c98dae838f05540e3806d0ba238fc35a87e90616197c6cb8fcf0c0a253c8538ebb1072210c1ee90790e0a4eda2e8cb790efe17bc60441c783460cf419b8d1f1cc2071c2e84ecd8616197c7e48fcf1d4b15cc2e285490cdd071e036830b1b2e144c732808f0cbe3f3c30281c71d4a15e41f784f71d993996160813e8ba317446cb8d990ff204f409f934d011e3bb47328b09160e5044a0c884b20fe1b0435f85df056a08fc0fd87709ddb1d1c3a6907f0d821afc2ef82b5047e07ec18947f98e721d0c83c8845252a39945848eed160d174679a87f9011e174279acb09160e3bb409e934d05762bec35f8839108e506425f8b009ddb1ce43a18847108a506494a8b01097e2bea2e8c5d11d7304f49a682bb0d7e20e483c8e65a726475479a45d18e721d0c2e89079108a4e4c94a8f348ff304fc39c9079018e47543fc8cce9cc3068c68f833d066e0db436f830b0a2642423b6c13d022a0abc15d86bf107241e4423879502964b0c062860d1f4d174639c87430cea2114193910f0d810ac66058507123a246c09f894f0e721d0c32c8665056241e442388450f2a052c72292c30d821744041876d0b1a1f2a68fc33d00da2f3c61f8ac520ca1ad42db91791866144c68f8d971f922364721813f0b8a023c2fe8e498aee08f268fc0c70ff2023c38f806d0b6e45e46198d1f0e8e1d2c83f87c90d821afc81685df0ca630dc2658daf18560dfc038846307a5347e289806d0d6a031c9c98c3b0d2a0f7417a86db0c0a30dc402944c91b301b439c874320f221149c9902d18760f7461b47f9827e03c439c873f0e86075c3bc8723108a095407987218c5e1b0219dc5df08510b063a18845214d08be8ea8229a15e1d1a0e3c0e7047e08f4103924d0022039487241c5987640b425f8c36834707140d193b32755068e0d181c501ce05846be8b3d168a01b459882fb052a236446a8b2506aa1e843d187950e7641fc0ff8201027a045408c946526de1afc7ce86590cca06920e2c1a300da2cc40e2833706ca2c5404c8b670bde3ab477482bd05723c2a0d1c1c701ce05846be81a2838f071419b8e65038a0c5418c81a3066e0da41b287f900da039c5c580991cc23ae40ca917f1ebe00448848e6703c2074c7e48f9d0b3e4c8a0d1c1c500da0b0419d80e702c208a4147821100da1c8411781a318960d543d1873b20fe4e2c09f934d0d821afc0478c5d0bbe194c6d781c70479068e117806d0e420a54371936f1f3a059c0d181a1123a2fb41aa87a10f461e5439d907f027a04fc3608115023202442e88fa6845f01b47768c148453071403682c106761c8468f82291c9208bc62583550f461cec83f8e5d827a3de4712c2bd0d7d08be0e282c1062a01b419d8d1f1c9208a418e831b062e08bc3908ec31ef24ffc0d08bed1c4a0d5415e94089c9301b43908c15179e068472e47f985fa3f4a160c1c5066e0d941b48fd300da055473282fd179e2e2c8cd8ac4838b01b40e282c116622cf414a8e4925ba2d1417d83550e7a1e843d18b5d0f2a1cec83f81fb24e64ba409f86bf0d82) (q (ReplayFast.packedGroup 6 0x9d41a540f3866e09fc1b64069834604bc0a6806901e50b0685b823f0f06177c41f86bc838b145c09a86b509363fda079c15504fe01b40798ac5179e305406382c1027e023c77686470c9207ec9f9842310720712324c71f00da2f3c0638c1506860cdc35a823f0666177c2fe86c10c9220e483c8779233e05140a58c3b05ae13ec1ee8255186e182c32e86db28963bca160c06d158a1ce43a19079108a07168cf81c481e7055419b827f01e62f7c157c65f214e0a5417f8839107e210c3ca87830e0a07ec3c240f3a2fe0d0c19b86b5058204fc047871f0cbe429c41c883f20f21e0c15780f327150abe14a82ff0f2a07ec85b40f395a231749c9923881e3177c11e4069825e0d0c0a6827f05a60d4c0368155055e24ec49b8ac5179e30fc06393971866191c187878f0f1a1e4c881806905ee03c4047809701e607ec1938f7328ae30ec39c8839272604f48168747023e04343b840f384fe1c7c19b83430d6a0ccc11f82a50bfa17ec86340f1818e04fc07887390e7e41e43919393028a03cc23180048c8f01b461f939718662f3c56283430d6a365c28988d907de04fc047849b1f9e197461b84f7099630ac23185b51f8e3f2472187ad100e10b2157c12f029a0554832917f1cc20fdc9cb8747058204fc09e82bb055e1afc41c864703f61e52323c33706861ad413f808f0e3e42b411f82390666061c152851325be2bcc2ff85d50db61a543238bf8a5bf17ec35a8513218e4dcc4d550c78a26156491586230db541960aa812f029a431c1938f73065a09fc73082c1027e023c9cb86b500da144c8328bf90cbe126c7e75065811e01b432f90a71f9e20e483c849b15e6191e9c99064893718141f784f709e6191c24d866f0af210b2863c12f218e053296ec19f27f1431e1a186b504fe0cdc0368d9706660a94160813f011e08e40c3866f0cbe3f3a730d17f18122c1c66190a7107241e49c984bf19911fe60598238825f04bc86344ada0c61e8a097c12f029a1fe42568b688c9f193c24382a88f0b04fc3c282be8ff31fe4097814d01ce39840b08a8d056309d419f833705611fe63fc90c79cc2431a96bd2d718460c0c60a52d786120bfc62552a5854a0bc293fc27303660d1483b509589ae4252939c27303660d1485d5209a2fe320a832c09b19653bb604d8c32811b0a9c0464e619afa04ba1f8c205036e09942ac85fb07e10a9e35b82a70665302e2aa802905512c260118015016d1fe6097814d095b0cdc36f800c845f41e442390f8825f4824a1d9209029a039c097816100da08bc3a3907f0ff108be13f8b0918164e4c665806d18821b7c8bf82c11b7236ec66286fd07ba32ea097c06d025e2f3c853917f10722ffc423929b097e300a097c0e7045e4ca4097422f80da4194562412f825e08bc56f412f84fe0cdc03686df0582486409f813d288a023c77691d51cc20bfc097883882672d1403690bd166104be14a84ac801304cc004812ea413055479ac06d241231046488f35254948268f7806d06b61e843d1884720fe482494d81c4a41342f48f7c06d1846429c8bf88391906211c94d9320a3371cec9a6517fa69a42d494a50a386b6428c9a6517988724822887c3f70f4543961fb91b2a1bf20e439c813d056a1afa256c67d0959424618483589dd341e44239335258603047744f3586123242774c60b04e1003619f800c9d770d24a074e3f83760bd26adc59d0ab11d063a0835a929f166c17a4905a54e1db69c793088ba30d140d982790ba21d344288e45258619dc30592d68ba309e499a80c1031b356c68b414d829a424479a8aa3031a2e642e88d6d1e6a4244551818d1732174435a814d00da2e2c14a8ee904f242bc32f82ff0e8e253c39e9339011e3aec5da871f07b917460368b8b052a2f04a1f8bbb0eda362439e85d08edb01b49af8b8a829b424479a818d16f22a8c063806d17162e6414a82ff029a1cf45dd85d1897e2ed20c6d09101ce4ca48488f351dd22e8471f8ba104f20cf4480890500da2e2c2e8865f214e253c421808f1d761c1438f934d031a2ed2135d2e11b8e1b3c9be418d89ee1ad40d98513088218a41f784f30d261a34134826b09064d547718393031a01222e8cbbf00da2e2c3b685d09c7f3cd45bc833d21222a8c0368b8b27861ad432f90af214e253c3a388431d764b7c9c9870506522eec9a694409ab70c9c6e3476d9c7e4f5c6ad939d04f20d143b693d4a123055484850dd83fa093c3b8819f05263412848c06d21224c0c85ed0af236542466118fe9a0de2e2a7f3c2a31b8d3f06241848105513bbe7e78eef1f953e9e0cf82509e7b045408c86fa82fb1e740be4eef8af2437a0d1c1c7034608a61148ee99f822c52114c15500da2cc45468ee904ea0dac5928b6728362da488f822927493ba6546833711b6235c0368b31067a3ba410282b116d21ad49e090a710861c1409f808f0e3e42ac19985fd0bf60a9430f93bb0ab13ba60368b31214e20e442190790e0a4fac9a684bf16b9071e0aa81c69d7306fc1334da78476240e021857703350a1e151926a838f0a1c1b5806d038e1fa4185865f1f9e3c947af8177177e16dc7528fc88ba320e494a873900da452c2e8813d027e502c35f86c1176a023c32982bd0bbe36bc2b48f5e838f0a1c1b58369038e068c19e820512061ad475c806d1b4e3ba435a820501fe) (ReplayFast.packedGroup 6 0x19dc3fc8a3f05fa0a543c547f980d227e453a8a2f06861b5c34685b7061628bc32f891c8453056c1144773a7624e3c09e42e383fa46fa156c46f235d08a610e8069145e27e40aa830b04510a2e2f880a3043d08a603489e714ea29dc14582ad056208a2145c06914ea28bc1458275045328bc4fc8a0d02ee08a2145c06913ce29d4441888714ee0a2c50f82110c2a4b0c42588510e7641fc3a6813f027a458499a807f0232045405280cb24690ab60348a7514ee287c30a89f90b6e3fcc7f5913d0b3245d2114c5ef055908760ad821c81e31cec83f813f0d82023c078421d8452144c796861d21b201a453a8a1f043a28fc517834301e628340fe82950bde1e543b9873910721b0c15e813c843b22244428a2f06861b5c91580f3141a07f432f90970bde0b8c420821d0eee05f49d842e38cbe17bc808857920190b0694690b122c108a60ad8228848f41e43c38795028a091c1714229845201a453b8a2f147e05544f3943f14de45fc25f8a68845308a40349219062e0cdc0ad82c08d8f06cc06c8266862742c436042c1867a29dc53a8a0d212e20e433a815513cd08a6034828514ee05544f3850704fe283413c8a1f03fa29d430a8a2f045228fc14a83130f3a1dc43a688530ef61b1c160825084530a1413f827900d205544f38a77141a287c0fe8a750c2a0cf4961884b109e08a43be829328a609423f4c571217d1e3e2c0866e87e3197c1f8478584c60bb2357c3ef08d61092026c6af009a1562172c0e91d95071e3198fe48187359c77c406981ce0b940b08069039e071c0619125069e4acc7d48fd3039e07440ec8f711fd61dfe2bb942e8047008c00e80e48d7b427493384f28c8f3eac0e98e78809b013401380e4838f030c0738069039e071c1478fd102c1184615483328c1b143c96a4189831207c21a5c64d0551071e03481cf038d09260d08305248648820f3c2fb0267428494a40c38186092409981e716d109260618133038e2da20f3c06d188232441838ccf06ba45fc3d187a7198a1cec83f8769011a132c65485b900e2079a061c06d04920d2c61f864700da2b14036941b179e141c49c89350562308c83e835b018a030c3d087a320f2211c39d907f02923914961813f027a1afc360810b0c7e183430880970bce4a72323c06d069604d461f813301ce4e5c61981551afa308c1ad87a320fe1afc3d08847187e2f3c14794191b7630ec1ee83f086970b9407381611afa01a417280e702660a3ca32830723dd0a4627b91c0849301b41a582491fd106567928197032a15a46d74249869604cc073835305220924034434b86961fa21f8c65d186d0e366b88600855b40340cb8f7882fb084c15c82ad02f90d2e099806d01ce01a41728291174248b43bf42e580d2071c099c1cf02650b06170814880cf0ed4033424f8b4e4502114c1fd0ee10716286946f211105363a3874b0ee21df41499199049d01ae03585ed269d01aea358bbe80d301b4034806b166242f45a2406b80d2039c0358160825f0a541aa930505c901ae0a6812f00d60814139834a834706143fc4133825e4364035c06900d604ca095c4391f0501ae03480e700d60582046ce25027901ae03486e9025e01ac18a80690d8a01b4073808d0256308c1c6806d1856145c36c8c3f08c645e47f2412b825e01a4035808d0f0a0c5428b86d90c1604ac63d91c9191d04ae036865f1cca0712046c12f00d21b1403680e7011a308c61f838d06b608a4615406f8e7641fc1fb8e5c80d701a407381610d7a068c0a6806d00d61e3c323406b825e1af40d18069029a20b4036806b182a24e449a835b0f421e8c39d907f027e04f435f86c1011e024404b86530bbe08fc11e81fb064e081c3ca82970cba30dc08f8daf24d61c9c885804b0dd501ae0368bcf00da24ec09a86b5069e42b4035835b0f421e8c3bc873b20fe04fc360808f0bbe08f40c383f1058101ae03680e70d8a0e3461582d3127224d40a1835b0f461cec7398f371e1e04fc037806b021604ac0489196905b1af40d1814d0f1f0d6c3d1907f0e7649dc3d0478d8612197c416478586b6443c7e9473f8afa17fa35ec06901ce058403481a3025e053403686bd25ae312c0368c23052a0d3c09a86b50cbe429c41c883f10861e543c1870503f647c485b46bd8dd201b46118d090d1a197c7fb866f030e5092357c025003e0392324c3490a26431c30e86da8b63184c2d8863a8c8f4de4619449b8cfe1aba160c53301820b02211c311052651521f8c6cf243e48aa160d23125ba0bd20d1c06901ce068c0b042298f4e1c0c2318228834704bc03486c500da039c0d18c23187e0e341ad8c2b0f4e118c38186e9045344943059446834701a4374808d825e145c09a80690d6a01b48bf865f214e210c42287050e0e04fc09e808f011a1bf41ad8c7a811b126c8088309056e323c6418f99099607bc63985b520b101a60a6806904ea04bc1a18337034602345468eeb029a04bc03481a3045202362118343066e09d4036808d127624dc5628c15187e42cc9cb90791866467c2e68c3b088218a43458f3f07e242ea046c42306860cdc13a82050d6a023432f90a710861c149c5813f011e1c7c17f82c0811b173470b82050d6a01b485388430e0a04fc047871f215608e485683330bf60614605808d0ab1108e314927283470534034812f040a)))) (q (q (ReplayFast.packedGroup 6 0xb6435a830f06a61b847114d6183de1adc2c186a51c36355e250866c9aab07bc6c38051039e08ac68a802f00e603a40778d271c0210dc21c85ac9a9b1a9c002494d8d72253269cc5a327564eb2698c1ef0d4e33ba632c6b90c5a33cc4a6c22d279d1f0e21a8cf4800b01ec0f7832b064a0bbc0e786b70d6a00143e180bf19f51f0e35b86b50f86364405fc5a7017d1f0e02886a10b4e387c6b191d90ec60bdc3a88de90f860ee47bf84a127651d461e591a88d430de435c86b70d6a05b42ac85810d4202fc9d946a18d6e1ad470f80bf896a1a82002c07b03de0cac19282ef039e1adc35a80bf275600149e18d8127461a849d284a518ca1cb61e283cb1bad00163a886b70d6a001434c8cfa800b1cb4002894c8e5b1adc35a86991ac5001616b80050e5a47646f940058d6e1ad43b08763231e0bdc0028079094a00d43508de8929b1adc35a86991b2102fe3a8807b03de0cac19282ef039e1ad42c280bf1b0e33746c18d91078a253438591350756129434d494d878a01e40188d30817f1d4403d81ef039e02fc2d08e1f19f6358c6fd83c523b21d8c17b87c380f200c46a440bf8ea201ec0f7832b064a0bbc35a85ad017e0b5c66b8d590d36355c1e2853d0b0a1adc25283ab0f7a433c3548d610cda12842468d550ac2474a05fc58503de073c0d787630f8625342528d4d1aae02fc69c4d4d839e0eac63283c51ab202fc69e4c65839e335c05f8cd4929b1ad434d407b86560c9417781cf09ca13ac0fb93b7129a16142cc859d097201ec9e08e3880f71d44192832b05de36646d0832f064a09a435a807b1a9a363416d84a92776319430a8c6280f701ec3b187c3271235429ddcbdd0cf62f8a4aecded077e33fa4a6c16d06560c9417781f70aee4edc35c86b72756156427284eb06f212e4195832505de25749dd8d81129a4f0e67d8dfb077e37a24a6c6b5129a0b641708d529b0333746c183bf1b0125761bc832b064a0bbc0e783b90fce4f046ca84e509d60de425c86b51c720b644a6c95d0cf625329e0c6b5277b14bc36f47e79afe354c6df87e71ba14eee27284eb06f212e4195832505de1ad44a2898313161a246e88d9105ae358a9dbc6b70d6a50da9d9c6a91c694ebe6ea86a71c714eb621a8ddaa7571ae435b816d06ee160c2ac53a58b12162c6c153a39be637741df8ceea73b149c259538f88b217b4676538b8bde17dc531538980ba12a41d64247852a0d5412387a0a7071854758537d88ca4dce0638708a6d314047a453618bde33b2384c5010e114d3e2808cec9ca30d14728533b86060d52882c3ef22094ce6194832305dd4cb6a1981d703a2396229cc0330a714b4602092629eef140c7add2d106b539ee280851f1dae391252cce7b14b2114c5314e7b88c2116c64c4e579eb6395c73d81d11cc53d6e7bb81dd03ae3d6a7bbcf7703a63eb2691c4ff1a454ca622f846514a1410619b9040a647041c0808428a6430ce40c1912a9ccf399c28d53058fe21cec83f813f0d820cee047833aa60704f48ee8148a5db1afc35283589adf0a843138d6ea37b17bc3cf51678c723f5e38187f485fb0c2417e4fd583fa459c9464e6b9fae1122310ce6b07960f147ea420d841a46f22eec6210bb94b8619680010bbe0c6c11f52df8066000a41ed45f10794b7628392ec854f04dc15352d58fe2353a76cc4ff1db21472959c4ff0a022a42952c31505e543fe87f851c907720ec09f529da65a4cd293bc8472551175e2cd85d6a4eb13fc28084fd160949ae2728446a4cf12841655243818e4bc291cc4ff0a0227aa916c33d245948d639d813f011e0ce49b0823e9fd33fa44eb522d909e0bca8f8c50125f1236627284ef0895138627088d8a3df006c00880b49eab3d5428f45ab8b5615627eecb91287e2e7a7ebd089076d3f0e73581e307963f0a735cfd7077e3f72734ce6f1cd20ef473550bfa17e128a8f4c53d076d470e8e188509a47348c28f51c989fe3d228e0c7ab0a412a0633e8a809ddb3bb4290444589ca13bc22251bf864e0a7499d5199831e01228cbcf7f045610a28bac0990e4945062438e24a1ff45143f84489891220b22bfd0ff073215fc1664fa19f8e39b40eb8fa0a21f15cc2bb82c8a21713fc8915103a5d22a9a692c4ff1a4943e6a278f3b853e0cac1508f3aa1d713f489150b7a16e2752871cf430a4141f60b6907ca17f43fc16650b7a61227824b4d19f12d102be057802aa1670d241774fe99426467c50e40e580c23fa2009c013002203927f7c49f1fdd42c61a494228baf175c222507d82de07c2832c73b26113fa6289927524220d2436d457b8af60e627e8c3490d1a4a927bac315058d3d660948e549eab438c0a44e558a024bbc0a44e51a4561b6a726c6b5053a47a2323c6471caa39440ea81e11c99395632381e303b23932728ce5103b63d52323ce550c8e07440ee8e4c9cab3dd47ac81d71ca93bb699e87f09dd71484733d0eb0fe139960c88573104d1b4673286d11f3939967328e6f03b2399a732c1db03ae3f22730c3b70a92122a72ec65d0d75389614f81129acf0184a114c0b8a9214f4336491d8a0241f23d5c7ab0ff52366274844e909f0b2c322882da87a4e0a3fcc84720f2081413b834521f11e2e1f780b108de444a17ed085253508a605185f11209087611490d9043a144c0ad806913f2287c51783430dae) (ReplayFast.packedGroup 6 0x100446788cb16b60e145ac85e10ab21ebc3178585210e38643fe91530b42361c70f8683230107be0d6807507aa00140f784010c662d620f7c589035a159c03c803f00ea0f541b880bf000a1ae435b86b502da0bc48d281ef1a2218b4203803b1c0e233c4658b5b0f5e17842ac87fd0b4219e470642f180ea36920f7c5670b1216f440590cf240200ec68841ad80ea0f5435c81ad0e7e38120d6c07900ea0f542b08b2d05e206b459c81ef1c292ce635c873e835b00142018b53092206b470d42f180ea0f542b08b2d00f20014178840316a612446d9894d1c510bc603c80750ac22cb42d783a3017e0014178849107d22d2a596c6b70b0219b22b0c07507aa137427584a30b021582396cb5b0cf62d522b0c6b90d6a17fc71891f71b590eae2c4863321e10bc60028e290f76346a0cec65d16a500ee01d819c83df15dc0028d19234a36b20d6cdcf000a233c35c86b7064a0cac0b685770ab2167c2cd82f11b1e38d416c8b3880f301e403a8d3b07560f5405f800509ba13ac251858103de06b469e43ab800a10042018d410f7634020f7c6b516922d6c25e8b55236e19ec6a441ad8d7216240d68d011f7618cc2ff8d40835b00148d28d3480f301d41ea8d3b00f21adc33680751a760e8c05f80050d721adc18e832b02da351c1658c1103360064021855919aa0fa468093270b32350a03cc005063a137419584eb0afa1604a1e8d411a8e128c2008b530cce2cb203ac075035a017c3548dd480eb1cb40f78e1f1bba06b435b83250d6a0cac2b0853d0afa1a5c34c8e15094a35641778cef00ba02fc01a80751dea01e203ac0751676386203ac03500ba15ac05f858f07561ef43e290cf0e2a0e1403a83f9080e039c68a8b2f845602ea2b0c72d03de387c0d68dc51bba194c00286b90d6e0c7426e832b09d605b416584a31a7a066c15d849100322cbc2ac8cef0b52075c6c341ad835a1cb43558f910d7d06b635a8c650ac206b2632c0bf0d6e31942c08cfb00be19b42468ded1a9600fc1c387b90e2a33fc029875099f716042c4872d017e1adc66b8dd11b7a34dc01f866d091a0e1c3d7913519f61d846a984a500ba0eaa67dcd7f03b6339266bc1e303b233742c086b719f619b425f876098cb017c71b4c119696199c5954b3b8d721ad412d8fcc8e5b20740f78e2303de1ad4396481d8cee017c9d7480986560b2a3f3ce15129a36a2396cda90a560dac37241ef87ce07ba03ec1d700f91b8689a8f868b57017c6ff44258d6a1b7a1eac00509de137421387bb084902fe05f83b903df00142e540bf83de02fc1dc8005063a0cac1ea93a283df02fc1dc800503de34847bf85ab03df1cb467483bd19cd02fe0f780bf0772162c7bf80051a4216ae18e832b24cd162e35b86b50b161b846f4458b8d4e36f21eac7e71a4106b61ea8dec817f05b435b86b906f202fc2ac85a30b0a09bc0f783c7079633ac66e8cf5086e334c126805719c231944a68cf30b9e186440e8765035a06c60ec8ce4817f07bc1e383cb077233ac025c5810afa15841b78325065610dc2d5804b00ca335c66e8cf319ee334c2c5843519ea173c12681b119f60bbc05f41b182ce18fc170853b0eca06c22d5c53d076e160467b84b50d4633ea0f7c0f903de33ba07cc16d0aee03e20f7c3b903d3371400286b7064a1ad41958d591b56361c17781d705ae2d0405f8e1f0d4a19ec70d8b3b0b0212fc33640bf8d6e1ad405f400583de16ac00281e903d605b413785810e5636a23c7c04f0ea11cae6cc86a91b6516ae00281e91b41160e01a920084df1ae435b83790b5507be00281e919c200140f481eb03de36a203cc72b00f107be00281ef275616a42c186a90d4e09bc71a4583800a07a46cc41ef83de00140f4878f1b66014c0e786b70b021d4438690cf0cda12342c1478f800a07a46ce47618d6e1ad43b041ef8d5207ba3b0c5a90d2d1b862d384b50d2d160e2b083cb23a5157e6088c4505fe306a07cc6b90d6e0de46ad40b9808608ac07c80b884df160c35b8d5683df4f046ea407b805e03bc03b405f8d6a0f52002c1cf064a0cac177807b03de00146728d7f1b8a01442c5826f1ba21d8402f8dbd0abe1adc35a90f1129a20843708dc88abf203417b875080bf33940f78dc50ec2014435c84ef0662139426e816d06ee160c1278dbf1daa4eac2d08dcb09ca05b41bb84dd0d7213bc1988583049e36fc0238ce503de37143b081cf0d6e017c6e7880903061e3a02fc58b0abe017c2de8dc10c5a4c4c6e448098ad20c7419584a1109d1d861e583c51b7a36fc2d393aa84df00146728d7f00a2354c03d81ef1b8a073c18e832b234e1d8c17b826f0ec20ee41e58dbd0ad21f9e9338f7e8ec33c1c69b426f80f607bc0028dc51afe073c6a991a7210e20242c58ce5045a09bc6e483cd239d09be03d81ef000a37146bf81cf1aa6469c3ae90cf19ca08b41158dc91a1609bc6de876107723dfc25086a31b9d1d862ae8d7f1aa6469c84388090cee162c3f385bd1a721b863168dca84df00bc2ae9316833b101c1c2400580f607bc0e786b90d6e05b400286771a6235346c3805100fa1d743b182f71ac237741b7803500f201cc9d183c906f2380437082ab0ec206740c38d550ab106762ca816704de067470d855b0afa18fc70a87ff0b9e10d470c47618086345407484371a4d1b8603e87610f22)) (q (ReplayFast.packedGroup 6 0xec217804b863a00ec7bf84a1000a2024690403f8076131425f8f7e8077001401d8451007e012c932806500f200fc07c8da902da00fc025826f0b021caa025c0751b3a00ec02f80bf009600fc07c80751b5218cc2c190cf101606b203ac05f007e03e4025803b017e01d46ee8d87006a159c2008051070a1ee438a80b900ee075c6e240b9807e03e4025803b08a20f5407680ef1a4e02e468a407580ea162c01f40758076017c319804b017e160c867880b0e6201d40f18d7e80eb017c01d8633080211441ea800516b1017e01f80f906f2012c01d845107aa02fc35c86b702da017c0758de11c2a00d42018d1900ea389c2d185590b0238a40828d8b03b601446d680b91a5603b403b870d219e0b146a0410581d600fc03a8e27000a01944128dac80eb03ac6d680eb007600fc0828d8b000a4994305845100e90416075803b00be37842018d19007e03e470a804b006a11441ea80bf03b6496469580b91b5903ae02f803b08a20f5400287bb03de03ac2018d0681d700ec22883d50209017e01d845107aa06c401f80f9007611441ea80eb009600d401d845107aa44bc3dc87151672017c0ce804a80bf012c01d845107aa017c0f181ef1b91017e01f80f9009605b46d48dad03b615f41378d7a807f00ec22883d5007e017c0f48df680bf00fc6eb805f1be600ec228804b07d20f5405f800508022d240f18dbe80bf012c01f8dd7006a00ec05f80050aee017c6fb856708020e143d98813049e0844130913d1bf1098631785f8849f00fc6eb803b00be37dc200804b006a02fc2b383850f5e421c2bb80050d721adc0b69245003215642cd859f1bf6360c03e8dbe80bf00ec22883d51671012e025803f00bd012e01f804b19d107a60f78da0809700ec22883d5009633cc0f78ce083633784082c1ef1b3903ae70a81ef1b5101e6412807584b22362025c04b06f21ae435b816d19de33d42d185590b0233dc3548ce4809700ec05f80050c5e33bc673858719c2012c6688fbb106e1ecc3ea807519a606c466e825924c901d631780ea809700ec305845107aa02e446c403b807e00ec0258cef00bf03e4674404b80ea017c01d807501f20f6c0f4403b807601d4025803f0f8633a2025c0750096017e01f85aa809700ec03a843507b616bc05f8005064a0cac6e581e3009636ac1778d5f166e0b6c350404b8b4e1a9c719403b80ea017c2ae85af017e18b42c3803b1b3a338477a85bd101a0bdc3c78d50807701d4082858700be18b405f80050096093c86783db0076078c5a7403b80be157405f8dbd006a00ec38980791a15093e2c3862d0b9e157405f8005101620542de873103c6093c6bf404b80be157405f8ce50096202c2de86a90d4e335c67b404b99ce017c2ae80bf000a433c01d8cd100964692127d1cd24c906b63988d7a820b017c01f8dd71b4233a401a85870c5a157405f8dbf03c643c440590cf00761c4c687807987f20414597404b87b6012a02fc03f00be37dc4a68da080bf03e43f38079129a017c718419d8f1e357203cc3790d7213bc19884e509ba05b46d6857d049e20746db4075807e37bc07c8e0100f201d47044079807e37bc07c8e0106f21ae4277833109ca13740b68581049e38343538dc080eb1aa46e0403f80ea00fc03c819d1c0237040f18cea833b01d41d1844500f201d41d186b90b3213bc27286b50c56111c1308da480f301e403a83d50746001435c84ef0d6e139435a816d070e06742bb85990ab2006492281ad0c56111c402826101c636b419286b50802269c83b88ac835b1ae42ff419d80f2001417884010806067470a87bb1a2906760ce838700f20bc4200803f00ea0f541d1800509de13940f781ad07563852178c38700f201d41ea84691b522ce470a8567017e2cec6c382f101720ea468a446980ea0f541d180bf08d20fa464c4469870e067459d807507aa2ce401f86330757362c0ed8cf2833b01d41c383a309de13942238005100a35ec0ce803e87530ea401d419d83b6338203cc07507aa1ae403c8ddd0aee06742ff8de0833b01e46ee80751bb60e8c35c84ef09ca1ad40ce862f1bc636742cc862b04c2111a0cec19d070f0e8c03a8444833b01e46ee857700ea376c1ea86b90d6e05b42cc8559033a343420289a0833b001403c8ddd0aee0672178c3a309de49aa075c40501d611a20f7c6b90afa08b43034079807e36f40f18ce6807f01d401f83d50d7201e439f8de080f301d401f8ddb017e001403c8ddd0c662d3c03c807507460fa20d6c805088d01e601f807507aa02fc00286b90d6e05b42bb81ad00f237a42cd8559119e17b446f41ad87461ae435b88c90ab216642224079800a01d401f85771bb60f5403c84051a1a06768d28d9c80f31ad439684c10dbe37b201fc07507aa0dc405f80050d721adc35a816d00f200fc0d6856703de15dc0ce8401119e232c5ad83850ab21ebc2c285990b362d6431785e11c6619e43fe419d83de15dc0d6856700f200fc03a83d5017e00140ce82f1091a0e1c3dc871523ea33aa178c6b70cd9067626e84eb09463824248819d0bda2d7a0f7c1ad00f200fc03a83d5017e001426e84eb03de160425182f10b120eac704849116a617b489f43aba40243041d542f19c02386c200849116a507be0d6856700f200fc03a83d506e202fc00286b90d6e1ad40b681ef1c02) (q (ReplayFast.packedGroup 6 0x170c80f4027805a0de41bb80270042405c1e68e7e804f00b41e083c306ee3a0c010c02d0772152c2a185c2803300b40d8826111b602e405f810700320ee42a5854306f20ddc2e48fc28033006401480270042510c46d83b90aa2152c2a18555138a171c2ff85ed0b723a7a05fc0190052009c01081ad288502e60d88261017226ac01680bf033a0aac2a185550cde0bc205fc3b90a96150c1bc8377020e02fa178c37706fa0b72162c7b50279098605c81b113560ddc1be8261058a266c16ec4f709450b1613081b10aa2152c2a18555058a45844e242c5836215442a585430aaa210c42287050e0e1bf498488891c5e056c4b9835926760c244aa893b04df0ce49434261836215442a585430052008400c8555004e194c33786bf0556210c422819d0e0a1c1c0ad846f12e6510c99d930912aa38bc127c29d06724a3a0d8c4510172093c29087f10e7604fc047907f0d82177c1bb86bf0ca636bc0d8887b25d223e41bd842d09ae1fd4381872310f61b042ef86bf0ca6114401689af04c2234c99090a7126109862dc80710c7603d430580c124dd093e0d8802d077211da06bc0d70df901e683f80790d8106c6083802d0772152c2a1837906ee170c02f40ef82d205ac3b840b988a202e4075c52121da1fc205cc0b922fe00b42a8854b0a8615540ce893b0206041c23789c5003200a40138021288615442a585430aaa0ddc2f685ff01d63b1408280a31c5d03ae2a1854b07720de41bb80bf8b8e017a05cd17f08a200b41c080eb0fe214840ce846f133500b6077824f036226ac8bf819d017e11c401681b101de093c4d580eb105602e405f854306f215541bb8261092213141f4866d136e3d1c2d7903709521aaa130c0ef049e06c494b89aa849f02e40f7c52d0a5e148c2948e0f1c2242720d8c4cb017d04161408183047903be05c8521020a03bc05f83770fe21cec83f813f0d82023c2ef91fc820b00b408287f10e7641fc09f84070d81041605c852081df02e4290802d017e1fc4075826081af026c205402d8172035c0168eec80f3177c91a402d811e02e401680d7017e093c07780a31dd602e406b80ef020a197c05c8377005a409c03c80d70a4207bc3f840ef817201e406b80bf036203ba127c3770a860de41bd8555224210a4911866d0bbe182c81186c10cba21044d787031ff21aa431a41efa0fe1b042ef86e9121224fc1b59234805b02fc0f78471005907be05c8eed01ad07a639d90e6805b02e406b80bf005a11ac43a8891020b4e3c8b085ed09a61022016c08f005a026c082402d817e15442a1802c820b02fc23580b900f2035c08280bf0363132c27c410586f60ddc21680efa1d20ddc1be86bf205a194c251898c81af02e405f807901ae11c40ce917f099626aa06bc0bf017201e426585430aaa0ddc4d5866d0cba408a03cc37700f214bc81340b9817e03bc26680d70362114405c90ed020906c607c80d7020a132c26689aa820b13142a18555091a19b441587f106ee19748188de71bca14bc0f740d781ae03e43f884c50209035e0d887f1105607a406b41b18e7641fc2288377027e023c36085df085240b413040ef817e11441bb80ef049e06c405c80d70fe21cec83f813f0d82023c2ef842904c3132c4c640d788a20de41bd851d020a13ec28084bd115e111c06b89af08ca21ea0d8c451098e06c44c640b99356266c27b80b8849f03bc05f80eb0fe220ac0f4c48d0a86155433684cd08a20ddc81688430e0a04fc04781e9017244cc26e84c503df19748bf845106f2008400c8377020a24ec4db83e90b5e1aac33b867b0cfe0b344e78955087a0d248884105820a14720f4c0290042006401394431a9e13144c941b189ea02e20d6c5510a96150c2aa8889272e27120cec88900da24ea082c4fd0a0213ec228837906f622cc22380d7137a119444040f98e7641fca0b813e81df100c20087ea81d71cec83f813d09221afa05fc019004e02fc4be80ef01d621b405b809b0dfa1cec3a187f1108a353c36089850a5e0ddc76384010a5a3b2a075c0ef017e25f407585510a8626242ff85ed271e458400389851072210c382930911e604144c5852901f1041642394191b8624544a287f902b222a207cc6b50a164272077c0bf12fa03ac4c184c3130a14743f8873b20fe04f409f86bf0d820ffc3cb848f097e2602075c0bf12fa0de41bd84fb01d603e44c184c3130a140407740f989f60de41bd850501df22a422380d713124e5c43640eb817e25f408284510a421fc483f9161131102fe07580ef08a203e4454852d017e261207cc50108da2612077c4fb06f20ddc05c84f5130a14044548f7b0c12035c30580c110da2624232908306761c92075c0ef08a203ac29689850a3a399c07c87f109ee1cec4c0849102790416296898481f30ddc1be851d1cce1fc4329873b027a1244251898081d703ac077c377017213d44c293050a3903ae075898500f314ac293807881d711441bb85211cce1fc4329873b20fe04fc360808f0bbe36bc32e8980817f14843fd870702aa0d6c4b040b986f60ddc98082dd084d01e61bb8deb1bda149484e4075809e00cc8f9405980fe03a402c405f8c4239a2025c5bb0b6a2a3a01fc03f16ce16d45a6403f8b6e16ec653403b80da27e2002c03b009600fc0028d2109de0cc418e84e509ba017c1c590f880bf) (ReplayFast.packedGroup 6 0x11440844833a14e24ca313c6b5069e42b22ddc35910661ac21a0d15106b1095e44e8901120e189c47a401f84ae007c18a891484af007c19e85450aae05b412b907d0cde0d044758927118605dc7b64341a0fa007c19f834306822504498890a868315142ab866f003e0d0c19e854d0d3241f412b833f068205b42dd88e5121e22fc0bb867d1f2d16ee2a285570cde24fc44c88bd1182141c2dd493f82de06847d24931924a24c4470493d8bde117c676493182de05b40d081771ea520760fe913a84af007c40e82570bbe0d0c19e8341127624f432f89410a0e0c4c3e742578aae0d0c19e854d0d3223dc2f7893104ad24f632f89269277197c45049318cbe250433e8926925b197c49645bb83fa4af200fc01f1262056c2a28553002e009405a86010b7524c649885450aae007c337881d1b6524c600f831d122b05cc0b682c68d9b1b34317851e921317bc4ab48f99d7e085c7b6401f91f2007c19a907d122a24c419a907d122a005c0128908922b15142ab866f02de05b445e881d12292426484893b02b602d2484c16f02da085c484493b82de05b475a8e3b03a63aba498c5ef11b9007e0b881730666056c00f492f8cbe197449749159eda3e940e98e709213393c7af81d71ea523e600090ad0aa6151430083691fe1007e00b801f004a02d41d348f78cbe24f2479c5530a8a05c40b694710bfe090246fc2fb06b9236e1ad88d98f46234e39d907f0fb9233e0b78173284d232e4bd82fb12b523264b489429167375485648af9142031c487481d8cbe23a233cc6950881130604c88bc86571a4440e42b194ee19f451f4165a716281c2f68a0e80330064970832b067e4e6c102833506524ed433c836d05960b1c0c1920302ca13040b6858322da36d479188ad0c520ca409a833505622a445a08b65270a467a456c4e709da12e2158c13505622a02313c501271d0066313833f0656424c19a90ad040a22b483a819100860062456c627046e0b3432985df28e9189e1958f85067e424c1028335213e08e40c786270f66037488448a980da295a313c335040a08e419f832b249215f498f90ad0c4e3cfc03085248983018c032826683bf130445481df254522a6727889183c63d7a195c3350656001416348898036004405b40fd8a1a0ebc07e4885a6a24c72440c46f1f0521ee3148f3e90eb1a44345855890db140498e483d89fe1bfc94a4581840a09b413b82672156160411c4837a8120d6240ec50f0da507be08e81ee846b188c30e855880f70f2403d4227844e08d4199481980d2221240bc8172415097e12f828f068618aa409c03507920144988480d859a38ac6d7480b9072210c83c87050296202609e8819027d1eee28387ba8fcf1ce441c87dd827e1b0404787c38bbe20023ddd079108e4cd436680c10c16368a3dcc69d1c9a1a5a00cc0191add1ed600c8e508f6700649a5473f8032431a324c0190c91189e00c86268c3f006430f41c38032070a398c019244d145600c85148e5b00647e2472b80323b8a38ac01926e11c4e00c93488d73006490746a180324d52341c019245519e600c883c82cb00640b2462d80322c42056c0190159188600c915e8c0f00648a9455980321562015c019005517e636f80688b7b13fc87f4075a78201d22ddc0051ad6341c10b8dac8ac730bc8bf8ca080f7394c8a4807a8a73014429c407580ea37542b193b71c721a942fc8e368ac7375400286b7063a1ad41958e230d524ebc71b86990a7a16f203ac60700ea37fc4088325065623da03ac0190c0e05bc35c86b700ea388c2cf85590c4207b46dd40759baa00146bb8cff03ba00cc1e285631aca01d43868edb0b760602310cdd5000a35dc67f81dd063a0cac2b98575221e38dc4ae82b91655181e192832b05dd17e600286b7063a0cac1638e2c8b7b0b1c8be45bb800a35dc15b8d4a8b570d6c83d91d48b1711947a44087803208fc11d808721f5161e2b3823a8b0700641a28205053a3e149cd813925c24ed40158d671d710c661a1945c815f0c9c18c82c68153006405480ae8b0300642be8b108acf00640b283a68ac300647e8861e8abb19dc8f3455588ca47022a8c7ab1af1152e232852084db081413b826c8a870d2436c452b89fe4a32293c4652705149619f82752175135e27f80b889a71b540e981e11f7113061b58f671cde07747e4449586d607e2247d15d0fe111a686d90a6888b140411790f6887b03043924387865e0e1a1dece89077a3a4a217c3132585102e07d80f7074d101e203840b20b61a94804440b8d461aa48094407a022419c3539058877b0ef475143ff887214ca1f4c0c107ab023c08443ab868603ca1d4ced71a9d0e1e002823a86fb4b94971437b85f64ea21bcd2f326990dde22c93688677296422c932885e341943f842e78a2618ac2244261861a0d520f7d34d0fba12520f4c335250d06c614a82ff0cfe0b9a0d6d027080e3b2a0cec1e9261102fe8cd87f08173116c28f402d84ea430a013c50f09e500862808f54803300b400c802106f20dec1be81ef0a5e148c29483bb1bfa37fc279402186ee14bc29185291bda37ac84e4019805a0ee42a5854306f2009c00c83c907760f1c2e18e8c8033009c00c802d06f20ddc05c80211d2902e61e58e8a8053060c19c93dd213d009e1bb8019004e0de480a802d0772152c2a18e81078a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130216cc25d02fa079c037816f02e222344ba89d1116e0d7c13a8ee90e7223da0e8c06f04e609e4477897b09fe24020bec25d03ce01bc0e8886906d60d94498827502f907460f382d9013a01bc0e8827304f223bc4528501120107460f382d9013a14640b0806f0aa615140b7801702da00941b58365126209d42728d751b26180405a81d109810b66037897504bf0dac86c425d9afa01ba0f3c06f013a05ce28c835326ad0276037809d06d64d5c297809d9032057c037809d04e6079c0b982d904ba05b46ba85530a9a15142ab87130cde202c32f8f9884bb057c03785530a9a15140b6825f04ba05644ba8da30bfe258c2f68f9282e701bc139815f02e50b660b7816d28660744126c1d31cf9079e0b7824d1b2a05cc0e98cfe82e70564462409d82be05644778975229621a2037c17306d601bc0af881880df02740b9827f06d6154c2a6806f0c56137442b84e503ce249447081a112b5079e0f382d905ae46340aa889f116d13961b58dd31165079e43389110a4e255a0b9c06f09ba05cc4a1895b1222255c1ad81590f422544423852a82e701bc14784dd013a1394372932b1032189c0b991910ca63c84885835b0f4641fc44a89d1128245842c588cb03ce268c27e8dd511d1189e037897b12ea21a4293891289cb01bc0ac8157117501be037815709ba01bc0ac815f10d225d4452939712c61f9c83c84c3119101be272806f0dd22062037c4e5013a1f74313833909ba1ba4684880b00de22bc25f854d0aae1a72037c16d12ea21a4232806f21cd1f760b084e5813a05bc0b6836b06ca09fc49888190c4e336442d84e5117d137646784dc89cb23749be889889bb13740b78173278d13760ab816f02e642cc2a9854d0c56155c2a2804d013a056445d83651b4623ca0d2c4dd09be42b204ec5530a9a15140b78557134e0134146836b06be0d944d5809d10c605f449888b3215a22546ca81a5119e219a0bec85f002e05b40128d751ba602d468e891502fa219204ec28d06ca0d7c1b58017004a027427290ad016a33c468e44e591ca154c2a286011392248a04ec9a70aae15142a9854d009a0a341b5835f06ca26ac063889d013a1f744d78931215a139403a846b0c56472a4d7c89d002e009405a80991a3926ae6968d2f2159269e0aa828c91670dac1af836511652406232936091470ce472644c1917a13042f78ece913f05bc45188991202227a369d26d259a1b4a4d0c5b900e20f4a4cdc10b00aa1baa4c9c05500fe46c20d5c10b0355120624091048b03042c16d8130870f04dc05692e0863b0c741a286b70b02023c13b83871323177c3f5498d8c1624ea113c005044d262e27f92608f1f078c3c746c7868a1b1a4c4c5c122b5089619b8224865f0c841974387863a0e1a4c2c5fb243d260e0028d6a849b00146bb417d842e05f20d2c24d246d059e0b381a49303073ca0241c38a9a070a097c2fb025d1cc6286873092fb0d34773497386523cea4b4c31f237d257611691968d8f09ec363473f86921cfa4a6c5711cc91cb606f80668d430d24396432f865e1a824a5c46f07ba482c09c8137076a02a40158395226524ee1f7846f211124de2308465169d24ce76b929a8f571eac28e493182e205cc35a8343066524be7eb8e12925b0d3419940f781ee08e2495c93106b1249e01c912d226124262b78812920318540d08fbe91fb421496248e991d226fa455c09b115523de974890691d71cec3f88e1291d30f744d848bb922621a44ba88a5283625ea455c86d018e4292450c8c511ba226446b83771199202e405892a90af05bc19b836b06be36546c990ac9067199432c853a9017056449b88af1016249c99d87a30f5241fc3ed8d4f097e20ca405c8ab02b224dc457848d101619c449d480b90ae058c92886bf1072211483c87072676249c45588a10a02052c83580550216202a457c159125e22bc49b86bf1086211488587db0e0e25046a7851d267624cc280892712022282457c92f06124a02455c16f02e63412438c08f21f90566261815911751f7648b88ab018e21c20acc8af0fba056493d8359237a17b43d188d311e905663ee88af1372241c836888d02b222dc28293a7250249ec09488f7129a24223eec8af0fba4a04329890b11ed1f76457817102da4a0441d927b06b2023c2ef85ed0f46090439d907f06721f7449648af86060c3418488eb115e08444ae835302de05b40f8815d051922be475816f02da252c0f888e9050223f4499886502ae22bc9f688a09297230447e88bc91d7252c475896911fa23024b4c16f02da09cc0f848eb82de23a647490b111d5252e4a591bd20de22324b0c8dd2296216a4a5c94b12bb46f446e494b82de05b413d81f0921705cc0b691fa91fb0ce448a48bb8a9a155c34b88bb02de0bd245dc17302da23f44df895b12ba4cec94087a10f46194c32f90790e7625048cf88bb059e0ce448592e902b2225247ec17302da252c1ac87a10f46211c39d907f253649ec940813f214e177c329808f12660b3c40083391322028c47e494b8606252c33d8f7692bb0c0c4ad49318f4241e4423893092ab205430c494d82de05cc0b68f75284525168648d4e921324244754627826a189a49fc1291a6524c699a94672585243e3dd87a092030d1c0b781731a25230e280835910761e843d4808f20f21f6c0a5851f0182) (ReplayFast.packedGroup 6 0x18be1a4868d0db5187e14a82ff0e790e861cd861f110e01b449c83a10c5e2664313897107de0d3c28b81350d6a0d6c3cf917f0f46177c4d4873b09ee441409f8483011e10b4330c39502c518be1cd862712e2187c9bc88868c3f054c1d0c39b0c4e25c435a88b5074214144da861f264a4a044d4865f127201b4443854d0c5e266226ac4d512e10e861b983750f3620e43d0839b0c4e25c41ac92ed0c3e0e844da46278736189c4da837506e6055445a85050f3620e40ad888700da429c49c46278736189c25f89a88c4f0e6c8bf8627127119261d783ef08d634fa31cc6e900d117ae28985ea8c5f0e6c4e3823512e1189e036815b110d12f61ee84bd00e90e7e1cf84b88c3f0e6c181830912a650a449c45f7869e50aa2aac6b50aaa0d643d487db0a42116c29c83dd133d17ae37486d68813116420445c79e86152a2c5c37506e6140490b45838a421f1c3f94561869e449a2acc37306ea485a2a2c945214d0e861ba8371074111fe2da86aa881711fc0f3840b22090e6e1cd84cd099215122a9cc0b080d0e6e1cd84c90a7114563dd87e6873716d41cd852d0a5e154c23185150b6a14b4297855308c6158426485588ac30dbc1b88217207e40742cc87ac8ab30fbc297852d0a5213341b7855923da40ac2b8859d0b8515662978529099a01d48ef8f7f1c4212cc408815d0c8e07d442e455386de0dc481d902723be411a2a6c3dd03ce102e06a840a85b3368c42482d887371324266815d073615342a243a187421f822a6c45701ad151626b897e8737135c43c439987360e6400891e88a73135c4d6440986de0dcc204451582ba21ca0f7c66103dd10262f6840922c1035e1b7837301ad13961f785df2465137632e919089ab0dd41b98df109a9135e1b783750cba450c81644d3866a4552260c06d1495075e8048ea303ae3ee2201c40320560efc81f440387960f1480e440189ae0f8e86586fc87430dcc1ba8796873b0d1496c438784e6345a1bec6e10e150d9620b857a803f010400f436189fe140457f42e7842a1d0216cc46d0c1109764548c2a84af1ea43ed87a1108e13fc366879e846b17b43cf42178a1211b47ab4017802e0e1a0f3c0171295078600b823483ab005c43a41d3802e160a043c017010d02a600b80a883a3005c2b041ad802e1ed20d5c0170d79069600b873e82e3005c324416f802e187a0b6c0170e61058e00b851482b3005c35040cf802e1caa05ac0170e2902b600b868280df005c0564051802e1562015c0170055007e1f1856f2481005e00b816f003e05b42698e5a807b00f40d5401f802e41f40288153003e23140378961117901ee22c938280a3226400f88c502b219c446b401f802e05c40b6801f00a20cdc0478991047501be00b816d06b603c43d14051802e05c40b687bf003d00be7c6802f1f6e074c74f402f83c2075473140258146241200bc0250aa61514272806f020e040407d802f050a0a0413d80170c020094073816f02da10a402880b5133a258c47a891706b61e843bc80cf1f7a01ec7c940cf83fa17ac3178251019e085c72c88131ef9033e7598e3d12123b1a05ac42902da02d40e8807b080a1004763407b9e023a9c767902f00ae01ea00bc0170a8a033c1ce84cb0741033e012802f04f603ec08081070a8a005c06781631f0613dc1eb87b082c7009401782810aa6151430040cf8aa61534173860880a33b2c0018efb204e413403f856f042e06b4493402f804a041c03784e50a9a151400b802f00a20e742e388c7019b4b8c1be904707963a72028c4e500de0094083810111ba00bc02888cd01f6039c0b783b909ba235c22c8fb51d963bec74e853900ae01fc7c5870d0e163b6c38e817f019a18e4280892e80a323342a2801702da000c7598455080611644638f7d11ae131c1d0402f89ca237401280fb0202041c037854d0a8a05bc0b683ef034a000c7ae8e591dca3acc028802f07720f342e38f8e805f01fc01783f910aa00940738163118e01dc890870d0e16234438c86f10e3a029408b8773019d069627280250202154c2a281e706b623141af836505060694300888083cf23743d1907f0e76425c04686bf117a2304329890a80df01bc272802503ce095c14088c504ba177c3cf88c484bb02c40b8816d0f16090419c88ae84af079c012806f0a8a154c300810110021ba20f3c06f09ca00942a9854504fa0a14141836706c2237445e88bf0c0206942f781fd11021b04047918680df0dac0f384e5004a01bc140858a80df1394037825702b2097212bc025118a130413d82d880df009428c86e504ae01bc2fb899d237a258a2fbc5f70c4e11649b491b51139189e8da89068bef17dc4ba406f81b201ba2fbc8ef0452244a2c5c8c502b222822abc10b006e264a272c16f02da134c32344dd82ba0092269c1cf0a9a15142e2424da65a3ebc1268f7883a305bc0e844c191de028c4b142d9922623bc4b181fd231109762a9854d0a8a155c4b78e2f236a265a0f3c153004907467de8fb51d6e085c20288f482fb43d42fb9192816b000c75984051f25027626986d51eba076c7c7406f82de05c41a68ce2804b01bc0b7817103ce05f412e82d9004a21a444a885906be09d4774885f1072425a012c25d013a14640b0809d03ce05f416c81d100de154c2a2816f002e05b4012836b04ea139430080b5265a)) (q (ReplayFast.packedGroup 6 0x1a343ee83370565108e088860300d233248a58bbb022201b461d8c0322fe429c65f883910861c1409f808f160204440638779066e144c03683430d6a487438f910509021f9c211879503f608fc2fe85fb03491f9e6308fc126b64d1a301c1110dfe180c34687e5a2962a8237fcc0524862c0a301c111066e180c37f82b388ca14049be851f0fe241fc9ae82b28dff119487486bf214e194c9438ac28c07044428983430fce2acc567860301e61b5c36986ff256a16dc0d0942f1f71180e0888465243a1f9430186fe8fcf1194280937d0ab2147c48c8bdd0fe2008439d907f0e12049409090a70f69180e56785b7060a3f243018fc68fcb11943f2850126fa147c3f8907f01e2060c15947e5a1ce41fc07890a703062b0a37fc6ff16c51f868ee92e88dbb078c48f44e5a722197427246cd8c3204446448c8b0d9a119436e8add0dd23424892860b2106177c3f081ab89ee168409a8517069e1ad41f7861d03560e4c8bc91ec8fc303ac64047dd980e19f49dd46ef813602645d74619822218646648c8b180a32d422d815511562c0a30cc1110c320554377939719651bfe5b08b2326fa2a2a34ec69d160118ce665863316091bbe37f937d0dc11b2e2f685ef175d18669cb8c788be7141c11a879f23220d6c2f985e50f42211c36592c30b1a18fc30c86ef0ee51f3635b911481af035c4cd47cb81ae264a3dcc0d710651ed606b880882cf035c0b346f381ae1bca007c0d7001d1bee06b86fa8dd7035c375477381ae1f2a3a0c0d70fc91cfe06b87fe8a77035c29d473181ae1f32395c0d70ff91bde06b86f68de3035c378471d996a46d45de47198b6a1ac216cc5090022004c16c4715999a4e5c65b4713a72e315a37fcc05272e2fda370cb03272e2bc236ecc8d17d6149c64544e588a2119422d8461177a330465a8ca509ca4d1236ad31f0f711b365f5937d19151a8683187f08d3b2acc5818527160909ae0d9826a8d1b14049be890116ed18ce603937d1999102e1098f7887432a844808b028567429c5e64291a142425a088c11113ca055c2058a490522297c11a8a7085230acc537811113ca0e841a7840b149213ec538835b0f461e9c38186e905221b6452a860b08be511a1d0c2b30222279453984ff074116ee839928c8743055c53742b387420aca2c5c6ff214d156637f902c85231cec83f813f0d8240b404785df0522299a1d0c3a1081704440aa89e48223044428082b282230444159ca6f14e2057c524835b0f3e1e8c2f688d314bd04462058a1d022214646b6840b143a0acc19b827520c644e22abc0550a7303241c6440b8566084443e8a71243641e40a581490196032489c838d8e7641fc20542b394160acc52491bd14e10ace5058111071a14e45168a71212e210442188450eee1c1409e855703fa4ec4159879c871b282c9a18a5f0222140453784f51e5e11b430e8a710bde1fac047838d100114e60888a71212e20e442087770a72155e50e855514de1b7486c45558dfe425a29cc33503fa4ec43ca839182ea5052088c87d022208445388a730722287430a8419258a212c39d907f10a21d3499a80cb0192102e06b813d027e4584085803724a504465398391143a282c0fe840b14920d6c3d090790f2a0b7ca1893350222032c06480d706b61e8c39d887d277e206c09f8733013e1bc226bc795052619d2229c5ef06270c4c96242dfa0f2211c16f87948817282c1c88a1d03fa29cc283934314be102c83c88470f2a0b7c1498a3d067a19d2205c7ef0fce1474537436f866a0a746ef836e87371f3c838933a8723035c1c88a2d048a29cc43e839b14920d6c3d087a320f21ceca189335027a04fc08a81191325102606b835b0f461cec8c8879f027e04f42e7807f1e7a20ca1cdc39b02be29ba1cdca73072228b485390c91af1095e12b835a872329cc1c88a0b048a21f41cd8a7085e30bc4709439b81ae425c2f7883910861fac83c8705013e50c499a839b02790e868918a488723091443e801914920d6c3d087a320f21ceca189335072204fa1cdc10b13250e4606b85570279006613a801886eb20eca36813e86e7035c32f8055214e4944421810b02321c14098813f23561cca1b7c84b1c8a19dc3ad40d78742156427e837501ae25ac4bb836f098a257a06bc3a10ab213f406b89bb0b8e1a8206bc3a10736035c1ba8373069e17ac26b8695072214843fd87072676162c204895887230e84205845308120e6c06b837506e60d3c2f5868b0dd214e44c383912249102e1cd80d706ea0dcc1a785eb0d2a0e8433b84d70a2e1ad409a858b060649ec2aa85bb0c66223c29c840b133d162e06b86b506e604d44a383dd12910dc62c5923081af1a7406b84d71365035e34e8371134a1a7406b889702a60dca1b8c37507361b8c1b9813506e21a341ee8075075e37fa35ec7390fde20e409f94170a3d1a861b9815310fd162e22185328b070d2434a85ea86eb05541b9c3a106ea0dcc90b84fd0b1622c445c836f098a229a1b7c3a106de0dc42da845f0b060f3a1c8c36f06e20ebc0f0839120391a3634685598ab20e8206bc3a108b6035a2c5c58b07411a761d0837506e613fc90b468d874213f427f89c08d07023c313c5df1101135623791ca87430e6c1d089cd0c4e25c426a8507116a054c443806d217a24e226ac39b0c4e1352337c3ef2389) (q (ReplayFast.packedGroup 6 0xe5c02e91b8875b43b43d143978a96317c9548cc68567036c00580df80ba158206dcf430a42131419d405d81b6037c19c91410056063c0599399058e4f7c15082b28013002402e4371930a07521b2c69505e90bbe250903285c34f2c11e41cd8aee170a0d7cfe51dee03b4739417b8086458a0a8cc8722fe309a095c12b14d9002e25f84c50016030c0a887a30fe2148422f8a31212229320a8d07f0eb5053e28c86e8825745fc51940f5946245fc53540c394a645fc513404994da29ac9c18a1a801714640b081cd0a32131403a800b0dd218140a88d7d026a0fbc28680490cee12c407a84f30186107420d841502260e5c1de859b0b96170c2bb8541047a165434c81ed029e0bbc05a411387fe4492061c6091ef641448038e9d207602d42d086a90226411c15187ad0abe0efc81340498a1a12e46848487016a110c79586090e5a182c8bb8451220e3ac42d285c3077a158a005c4c5001619dc09a80750a1a07341f784b109e603d430285190dd202cc0a880c3083610540d780490872061489285cb077a0e5a061cf7b0b42030a07ac46108ca30b43c68c74818702cc82890071fca1aa44ae90470f5a0122005c519039a14340a884b9090a04ac33986e909b202cc6be84c5094a0b8406180c1001601240c285cb080d002e22885210ff61c1c3fa87c90e46146437486730b0a08441bf8f7f06ca08f414780f50e4a073c005837102f638fc215855e82f73c748218f9b075a44dc0bd442b8b0a101c2d7859f079e0eb43e087c5231e1d9403e8f090b023ca21b8d01106ba1b82061c0b30a1a3cac8dc81af0186166420b83bd0abd0b8629e83ef0856109c7bd862d1efe1664352809d03ea24da0a8c1cd098a143428c83b5095e12d41b886e70c0a0b8422186050a320dc43738113063e0a8c0a884370d4a118423285630abe154463a46a5a0a2401c352905285c3131425a83b305c215042e18406839b131428c833b02c2050c00486e900bb131423b84a51e9640ec02e8f171d3a042c096918f0f820eb48d685850b120efc82387ad204d00266be8143098a11dc10884a507660ed425a83710dce3d2c82980091e2e3a748038fb5009e160486b920d039a499439982f301b6073c76d82a3005605ec0c280028b2b14342b08f2b237220821cbcd250ac50b8605983b30bf60e5c0d7412b89b217ec05981af279204ac1704443816a02aa0d7cd7d035e449a1cbc5fb016610dc221842905c326141cb8050835f0c54190823f04820614147405b826e516a004c05b0b2a0b8400487370ec606bc0e787148fcb4de464d43f393b245fc4f140ab87e602ac01547dd9efe4a1412047c38d6a0814496475ba29a1afa38ecb2115124df45af4715851e3f92389d02d15611bfe40291108dc3197c32e8c1e8dbb119422d8c7c8d9b40b453645fb8bfa17ec02843f387e600aa365c20504e608e234ec6dd03ad1a36416884f090a12e2201c51908ee0cec17243bd88060ef2172ce9d05ca3bea1f9c62107e50bbe15182ee8ca3121432841b584e6060c0da4661860a4882326d26d259a0c62301c4c508ed17a634a875a8b8f16640fb45b3803a0eda21ec43d0a6504c6098918f001d142e2d985e90c7913968a8933a898f0bb43269460819b4bbc43640b990da41e43f7850101710086010815f019911b62a09194819b008408880cd08da131c46d815726f246448378cb70c062bc43298baf0a0e0ce41cd928718ad131e01080cd08da3234263811118f24e5c64544c782ae145456e446d822211b446d84c909c911b6645914b272e2e7c63c84f5069a1ad4314844108da085c6d180630b4e0edc2638c81205a45fc4218c210e0a4e6c09f80cf0d3a023c1c7913289cb4de48c8865d19590336272802102220d6c3d180cd26f2234c65a40cd819a13941ad87a30042234c08882350e2a2fdc2d581570dc113960668021022232346458beb2836055c56e40cd8042044406684e526f2236c65a44e58222236c0ab866106b608d43d087a317ee263c3018af120f21cec83f90bd0672031c0a2813f027a40b435f810b0122025c329811f250e1c9c2e381250dd503360888beb191603345cf809905b3425c2f792aa819b00842858c8b004204449cb8c79019a30848bf90a70cbe320442184c70e0a31c409f84630b6a023c3e19256819b00840888c8b272e31e427a8157067211b41f784c9099a14bc4b982cb18e20b64605908b1dba0332010c4e506a60082204c58d0811139627281608cc31bbc38e86cb0fd513966be84e48b8f1c4c63144e589ca18e408844e580420444272835b0f521f6c837854b17791396010811109ca171c85e8c3c8c0742f461844e586b64db43d143a18d6a145c8828483069e1982161d097230a4262159c5fd0cd9008615986030222008466482c300da30ec19b827520c6429c8bf881f108632fc382813f011e00b42ef84cb1946118ca16402182221a34010846509ca2ef2010c11102aa008428087e5160500861d0851f0fe24bd439d907f0d7e156485388fb0ca62e240f48b970042048409287b50e111a7635a83ef0882144c95d84f28d1b044419b827502aa1a34232846116063294280855909963302346d06321cd18ce3c087408c331bdc3a04603a6ae0aca1f1c3e30a3d108e2658ae88567186408886cd02aa108c2fc86330d3a1bfc232941b1cf6) (ReplayFast.packedGroup 6 0x3740268449075e100a0ecc22b0446027425782ed25d503762628009009a037422185d502aa07642cc85c922b20b820ecc009009a037422185d5066e486477f815508720cec0ec45d5866e486477f815500260db4190834322c608fc0fb85798baa166431542cf8af20b3a38fd12922d608e2221c00904fe037421c84c50b960cec0aa8805009a076206ec0dd009a146430181ae86e308249c04241867a1f320eccfb5208e401c0ec804b098a1c9206ec00902aa09fc305837122ee44f406e822b11122094004827f009a027438f40dd8482002413f837102aa0374305804d066e1c7c0029177227a0d7c0eb844319f91c7e02792b30836147c9b987ef26622ca2120c00904fe0dc48bb913d2376055406e860b066e09042ef862d001209fc026809d009e4acc1de91670a3d0dc6286800901ba09fc0268343223e1b5c326861d03aa0dc4115871e86e300241a1827f009a0cdc1b8877f0ae209021b8c009009a447c13f864d03ae0dc2399d2ff167d110e257926505d6110a396c09d0abd0376004804d041209fc06e8221001209fc026871f849a0dc60aa804f097e0dc206ec4af223e3f32026c5190012013406e86b3067e09d419b871f054f14944c282050a1a068c36f8ebb12f9068e10285cd034606dc15380ce8e3f146436f862900990376026851901ba1c4633c86de8d6721ec36f40ab8a1e02aa298c5190dbd037628c86df0012013438882750d660cdc3e1850f00320814220862901ba0d2c26280150a6202dc1da84b520d20752388c00910f601320bdc275040a0cdc0bd46b380021c7c2cac5df07b1110e25792eb24aa20948bb9116804f1ad401343ffa05a2c821b8d0e9077a1c741ff937306e22c7a1ffca8706e317b472e42e18ae23922159c50f1d75039622d84650cba32c2055c6cf0971013626285190dbe002405580e508721144286804d07fe3aec18c85cb0a6212bc33b868b0d220dc436885fb02aa1c9402585210fe21fcc83f87010d56194c25f94210885039628c80e50dbd022e932880500c2022a072c04d015602cc2e583ff01ca1b4449b40e5809a02ac05980090b960ffc0aa8fa10e4a012c7f040b3900a0392055c5190dbe01342e5800907fe0cdc2ca84510a62160405586d1095e1c4439640ab8a1a12fc22883370a421fc483f84430bd24504257806705c23cac34682a10565019e05980670155165602685cb0a1a0ffc359833b126e165430446b3809a172c1ff8fe11f8e1acc0f18e6c8d670ffc0048fc7009a172c7f085810d4e14843f8907f097e110c2f486b3096a3f8a392cb1d26e62a12170c4b5086a0c62025c04b26e616d4593404d85c200241b1827f066e14643b18155098a01343998585a2d61d6a026c6210bae013445688e70ebe1c942c2404d8bae10e431080750a1a01343088061039a390c36f46118046193c8b591290a92427c308404d8a1a07dc846875f00991d8e26282e1001209fc19b851902aa456423b85d70eb71cb436f473380c216144a781cc8e5b143475d8f730c3a0c9c15283b50349175e28686210e5a01842c285ad0bae0732396c6210c9e022c2d285ac8e4b166c0e642e1897e0b8238ac27f0022061432784950b3e07c2364ce4303990b8638a80fd05c21c54004827f066e1464151c6df1ee60a8c19381a285c31c5407e87150d921144004827f0c42143479585ad22ca169425c84850bf61c441704723864e0824179868f00a11c5626285310d93002413f85190e2a131436480b30e461b7c151c50f1d763dcc2d682a3037202aa391c00904fe131431086b28287143c1b1827f066e12540fb908d030e1fb41b881bd115a050a310d0d70c4107ae17a82f303d6412a38ac00904fe1b24262833b0e23148499f87f08d671434224883522ca12e234ec3af1005193e87781cc8c4307342ce81f6839b07dc0e681f08b5b07dc0f885772479013625c84850c9e053c9b2826303e616b40c3804c890f121c310814e82f700b40bd823a8287050c25c469983ae24da2d0c4770b4119ce6d3823e8b430cec7f241db8b42075e0eb869d1cfa076c7d745a1926e4acc7334595a4ca1b422c2c06103ed0a9e15380508b030554004455f809e157a2bfc7090835157e20d93731652100458f455180ba3ac455c44eb8a024dcc28f8eb10fe230048cd8bd280bb017427584ff27060de456344eba2fe2b22268cf19047912be86b92c924da4b34975444388864dcc544929514fd110e5909295162d10ae2ec862a88372a4453e9383151d0ffe1b58008877b2c9c9b98a8e876b08fc2be823886571f342fd414f89d6193c1994143890a193c9b2805081bf119422d8bfa80bb0d8428f87ef20f221b457f938315f9013e232845b16b1002e311832a801312fc027800b0012291c02e855909fe140452780df13b901760278a4d148a11640754009801614640b0805d0a3205840a1814f009e1b7400443ad8a324d5a096c6ab05b61aca06dc4d922d1013e0278519001612fc0b0805da282144419c805d224e0c7c34682c7076a063c221407381d627da027c4bf0a32180c28c81610286036c00584a5098a0cec2bf86e91d3a401c78b8f4b204e013c01a810b025a463c388878f00e6411c0e785ca86e31b3c1b840db897e146406d8160872f134428e42b38c4607842fd927081b7036c1598f4306b6002c3d08847075a)))) (q (q (ReplayFast.packedGroup 6 0x1bd43dc43fb84f6345a098d431266a391408580cb0cfa04c21f9c637080a42a21eec67d09c90ef628385ba859f197c1858fce820b0ce41408183213e04142688327059d0ece08587b4875f467c3a2916081bf037c50c42f986921b6ca2882f8854f0a740c88339054d0eae27f87390e761d0c42387f1108a4b0c1d0c7210a3d0e1e692879d0d021a141514373947202645c94371a1b22f42170c45905c20bc21afc29d054d0c9609a88a303224d4a176c3fb0f310b9e1a1827904d60032170c5f108190a9e83f93408323060c19c8349053a04d49b28191015a48c437f853283bf082c0ef42a38ede1cc2131c2050d8d091e23c921684830704292422b8cf63492112d05f21c20b7c17386c08447117c2904221a14e20e483c943106e64cd20f5c48f0a41077e1a2915483b708bc9af41d988b2116c51041d388ca07268749096838b0ebc0e241938cd6064a0e2c8470a1a4b7472284e92839070e13a91da837b118c4d041af826a0e820cdc339251505ee19e84d282e31adc240416d801200820a7c205070d050e17d8246825709144c040fd819e070a07ac33903a503761e191728187042c3e54073a1a6003a02fc06f213d01365318a650c2a2862024d4690b8900260048337009209d419f836d0a62012433c85310012012428c804d0d660cfc13a83370c520a9a026c009009214640264027829e009a026c50f003209d410283371d8218a4220817b0d16177c00087c305522c2426283b508ee17fc25a9068809700042ca92e0809312fc025804d00be01cc033926500120cdc28684af098a012414e868c80e701cc02f804b009a03d426281d880e7017c004834302aa013402581c901b9017e298804d00e612bc93280090a32055490e804b0bd2037426280c30b96077c7bf805e81eb27ec4f7804f13f901ce262807281bb27dc4e980ab8a021562039c0090a32055490e804d0096172c36889fb13e6117c0394049825603d4061845f00924e0c41e8a1080cf143c88f86d280bb08840c8869e80b70f94214404f8c2a3b62026c009009a055407983430096016c060833704fe486402784c500ba4bc422f89de809f1c24027405d94824bfc53c405b898a002419b827f009a486402d80750c420024026833704fe0db41a183230a1a019c795818300ba4a2202dc009066e09fc02692190a320db419183430c4211dc28680dd100620d48bb91bb0856176430385c6809f27a44eb938313d50136262804d0012146402d815504fe0cdc02780610b09022622f870880b701d4026800904fe0cdc28c83630c421c5402780610ebe193c3a9859f0c22423428884870971013e1b1827f009e1b7a026c04d01fa0134004851900b609fc19b82a280cf012c286860928b20f74228860b1d6204aa02dc53100120d8c02d90d7009a09fc025850f26de1fb40a181bd0eb2170c4a684bf07e6140428e80f10fe1013e287804e80b70134004827f0a1a07dc0e683b30b323caa027c6c903ed0136004827f066e14642c0804d067a013c02d806104c6496c8b5871f0ace0ed43e6862d05661b7a02dc1f1030e016c36f405d86e23f3202dc50d1d763f440f0404f898a1464026804f0376002402d86df04fe0cdc19e86950b8615c40f5405b80ea0cec28c8477009a013c0dc81bb001209fc19b833d0b02012c24a908d030e159c391824105da05b40b8860b2472147c25f87ef0fe20124423873b00b64b0c9a68a3280b74d344ec404f801209fc02681f103ee061c027827f03ee16fc0f8818707ce0ebc286869d279a20d4905842b0d9e3f440b8404fa1720bd2026c4c50b020134004827f0a3211dc2eb404d898a002428c84770a1a013486b920b100620d422485d901563f32026c27f0b5a0372025c04d00960894004404b898a160402784bf00ba172c0048337009a066c90c92c90d32172c964850d03ae172c39281c500960d0c36c8439208d013e0cd805d009a013c0048337011206bc6dd8411083a486428684af00b6019a0e4d11f0c9a075c3bf824c833713140cd41c58a421fc483f841b26e60ffa0cdc04f0012013425f822302aa01742e5819b03b601849f185530391066e28684bf02aa076c9328f2b0c1646ec8bb88250b4a07143368011095e01d42e5833706be1c8c943819b0ada0bb420341db8b96076c0eb865d0e39088e026805d0012055428683430db2182c0e2911f0c9a07662e581d6838b24dc39283bd009618ec7eb852080bb13140278009009a0fbc19b827f06da1434190815503b201740c1909f083e410202ec04f009a002413f81d907de0cdc1b683230a1a0c94798834302aa088c060921900ba11443108d3e80bb1c2402e81c483b3182c0278009009a0fbc19b827f06da0c8c28683251e620d0c18f8155237645dc33681d91e42118476c85628447013c07e83ef0a1a002419b827f009a48641118621089d088e2c08009009a0eac19b827f097e0db418f81af08a207663059177237619b479084eb0aa1071629087090fde2ae493b8aaa81bb11dc3108448809f013402784c50a321682027c00904fe013c045c4c50b95013e0048155038a030406e804d257209fc28c804f0a1a075c301808a809f013c2bf41c58012037413f81c50b960ebc1f38448838b002406e8519038a13bc278804d257209fc19b8155044608ac2af872d24ca0762111c5190c06) (ReplayFast.packedGroup 6 0x353c3f8832726e905c61a9851902c61ba4892860b069e17ac8378b7b08ca4e5c84180eb16e6177c0d58b7482c7058c0b683391a9e1fbc3f887fb108e1c1c4c5826126762ca45f1818306bd058e837910b16f9044e089816302e208645004171a37a28c20b1c21902260d6c3d487db0a9641bc5c6411382260d4c28c835b23221e843d187a90ca641fc3ed84dd2216353c010914102e20d3c2b094290bd6058c060867705a212fc4fb938d147505c625f86cc822708641ad87a90fb605c41ad87a30e761e843bc83530a32442c25f84dd0522158406086e9051a4494089860b1fca460c2328bb685234ba45dc4219a1d605b2107c47d023d05c66a78020820f0cbc1344101850e02a2046c20f1cad002e1ca815301f60234080827717da2b7c647800b0bbe041c1898c90801704040468c2300161e2c9044107820e02340808281168a002c61180ff07de144c223844b0b4648243c581710bf5040607d83570dca02346118ba1043209ec5a28177191e17bc0058101020e0ebc00182910c1618c41f78449212a3e3c8f1842686af08640a1800a85233e547c9825b0fd2027210cc00b011a308c5d08bed191e040408380fb0432472c91784fb0a26322464894191faa211c86f4219a41204be1f784f7222645c48d7408d82a604bc046828102d504ce1ad87a10f4641e40a58557029102360468c3f237a2e2a097c08d158a30fc1ab87a1108e04bc5c58277179e4b14620828116621e8c83f800b0d82177c2378513248e348423780fb0c1249948f18646825f02341488c3e811b054c005812f050209ec1ad87a307ee0ffc1ae87a320fe4a543ba873b177e302466181fd09ee023410c412f883e1024872827706ae1e8c099800b20fe02c426a84d120fe12e40974409a1ca107c1ad87a1108e41e43d180ef09ca333c583929d286239149618055081113961ad87a320fe4a5439d800b08de0fbc14886c1027e2ed42ef93a0883f107c005835b0f4641fc94a873b0f421de4058821107f2039c07784d50d821afc09f813d0bc2179c32c8037022a0ad43ca8081014a1c5c375872b0dda06a430982550196134226accc3247e1e2a1ffc29107fd134657d84b989ee10be31386c0883f002c0a182888437501c10d441b80c21122005c00b06d608740054407820e401a059d265016611221ffd0bd17410fce1f89010877b032c0648618875f15a40cb932287370c1493c439586d608721bdc395084d086610d868304310dd6085811b0f950c1e13d810884db11bc30441438a2603640a1416b861205aa0a1c62909a904be66288fd17fd020e84d8f03261d017e0a98ac48017002c1368c7b19720dd402f8cbb0a0e050c62c808318660ce42dd943f17f232cc13b812f0819020e0a18c590a0e08440418c7a828731ec0a19377186509be14e9386828731ec0a18bf904c62d5c18384068287141c2dd8c7a80bf0dd463d86b504de31640a18c3306720dec1a682772736103402f830116ad0dee1ba8143186609bc62c8c7b17f20d6c3d087a320f21cec8cf813f1966023c2408b57095e068418082fb8dd23eba0a1c37504de316465c814325262fe2041c29505f6265407388df274e1e843d1812520f21e541c680830295050e63d8211052a0bec1ab87a10f2a07fc3d1899501ce050c092838c84df31ec8c88653217a09bc619437598f632e48de8bb084db054c579412f85f60c0461983af16ad002e097800b02a62b7a005c00b025e323c8b08839108e17b4283842f0582182c5f680d906ea09b41a2927d18950dd6268812f82a604bc11a8b06825f002c1bd84b90422081413b82351386107c93f8c6706ea438404786c10d7e427c2f2812f187d066e0cd805e86f7002c0a9837b01ce0e6c20d89c316ce0ffc604439b8a0e0ef485e839b187e093c63343bd8502039c1de83f3061217b43f58bcf011e00a2269c7010d61107e5b391b5177e0f74186840718cd0fce1ac87a301de0fca20dc5070b76246c592830d07e7141c1ac883b274e20dc3d080a1021641e43e5814a875f450402f437b86f60ebc20f8bbe875f16ec283822915450dee20f8b78848707ec7d38242836b0fc496d405f84ee081402f41058692495202fc1b500bd002e269837b00163242033c667269a42d49e9400b991e17b43f5808f0dd2054c56f929317da0fcc62583af1912002c20d8c23020a019c5a285b703423ee49028fbc8837187c25f8c82875f0ebc64743f3991e17b41a4911f277232248b087eb0c1620e4420808f20f21c0c8f0841b018231cc238810905020fcc5a2437b89a60dec11a8cce86f7054c3748235160e1394633837b19920c0c99284bf19850dee8cf874720f21cec3d0813f1a52023c5b3810506f630fa272c159217a30fc19c829d2879134e25c84d1a6862e8225cc06b0f3d081e10392a0892b4f9c015448f8502209a1f9c5b707e5121e378870d26351206140802887d70fac30785e30402174a23cc0a31741110e18193a8885711ec0f7416b861a2cc20b4c16902d61e5220fc41f236a2fb220fc229236a323a0c7c18f00550ff6a0b83fd25050bb6282847b05d9106e22a84118b6a18d2206c4ad06b1101e3fc940c87ff0c341ff4403821a0a6c37c811e87ff20ec050809506b220dc3d09079108e04c694d8130825f091417d88df12561e840cf907905be04bc99a80830d0e)) (q (ReplayFast.packedGroup 6 0x113635a8513089903ae02d80eb09d5112e097844a89d7056c01044e58eee4b1a26ad2f7261105961fc8165228913469cb8aa4897315645dc40eb80b6056c075434f86260522075c0eb03b212fc055924310ee0d3a075c05b003e03aa23ed2a1005503ae0ad80ea86c34e4497c865d06c103ae00484c5097e03ac223c9d507672a941d98a9e81d7074c4f489e313be117c07541d383a64e4432e8afc887f1ad42a6443d8ab2291a202c1fd256d05c68168c8682770304978405b83b205c402d84050ce2039c645896700ab140472a92f10a3a015406487f120fe04ea202c05b0ce2101220fd1bd02650d3e2808e55069e4bc2198c4bd06621532202ce5525e212fc02a85010a3a1fc439d8405021604f2202c51d0fe21cec2ac89650f6904ee84b838c8143028408d813a80b7007c0b8840516062b748de84dd046a1e7c5508af900b62bc2202c01f02e21464374841f087a442c585911f15a60c0c99d932524f620ec3d48afd0fb6023c2ef8521080a2bd427b8880887b0d6c3d187a920fe1f6c290845f097e13148168ae6883f2b8425f8adb01d6117c2628ad688132bfc1b085ba87ff143423792ca83b307640d583ff02b62f121ffc1ab003e19c455441d98356007c5548501121a28440ec8b6d02da353c3f787f10fea211c39d907f0f921c0c94d8bd108ca399c9cb813f205a1b04329865b0caa2f240478bcb0bbe17846d784cb06fe2f1c2da83cf074a18ec39f88150c3507660d5801f23e22aa206fc1d901bd0fde18093a8872b140428e8e5525e21fc4092873b071a01fc09f42df8a0216f428e87ef0fe20b7c39d8215027d0dd628087ef0fe241e439d93bf20d6052c1ba813e84ab213c08241ab8356056c00f81ab072a09541fb816d1a9e1fbc83c919f0fea1f243f8907f0e760cd49b18ddf027e1b0435f827f053a023c2ef865316322f84509939717b2132c6d78bd7037b0dfc0de43f782da353c3f79079233e1fc419a907f205a377c14e8bda84ab007c0d58395066a0fdc280851d0fde1fc483c8ddf053a12fc12a43f78a020fdc2ac8b7487ef14042ac92f914350ece23280ea872b056c4eb8335156e452c549816d1a9e1fc43f9870126c6377c13f829d14fa2aac2db867f060a1ac2148c501243641e4835814b0ab214743f8873b01de0c4a0d5c01f0356140414889212436156483c906b02960d3e97b831380aa0ecc09e4291803e44640d580e70a0214743f8873b20fe0a4433883390a321ba409f902d0d7e023c5f4865309024a1c2658b1b0b962f542db830520110a46280851d0fe241fc84b873b11c64bc472a813f00aa01fc1c641ab955a2adc0d5910b157246f4549833905222aac14e94291566377c96a429186061eac27e84bf156506ae556910b1572146455887130ab2211427e87071566160c0d542558a023fa497c8b77233e2dba0d5d33b155505c600f911880b7177c3c5401f82a6016c00f815503562fc427f8a1502e22f9c22d825500120084499851a84ab06ac5f884ff142a05c45f3845b25ea2dc20d5ca1502e22f9c04d845b087905c60aa8a1502e22fc427f92f906be2dc20b8ca1502e22dc40b684fd1a9e15643f88be90e7641fc09f86bf03561b020b8d14b17dd016e0a9805b003e05c418941a9835209520b8c15500b60a441a7816d003e353c3f8873b20fe1bf409f86c10d7e307404785df0ca605c4370434f8522002402d801f02aa309461392fb08ca470c295429180b6007c148831382aa2892153c4fd25f22e32148c05b003e05545c092e90e761fc49c88d4f0dc212fc61041ab811e177c329817080b7054c0aa805b003e06ac14841138672044a0d5c2a70626008205ad02d188d016e0aa8291069e007c28c805b278a06ac14e91b9218a359c05a8d050dd248440ac866b05a106ae153828d069e14642f586e9072a153c95a91250c0206ac1d7c4cb06750e561a785eb0dd2153c95a91251fca18040d584cb08ed016e28c8291003e0a9c146834f00b60a748dc90c51ace341490886e902b22624267405b854e0a3428b834f0d6a04d428c85eb0dd2153c95a91250c0243440f08533099e3fdc3258439087e3f4c16684f30d524cbc27c805b1fd50a9e0048155051a17dc9b785610182450405a8189072a0ebc1fb8387228205542b080b5031217dc15343f782562e421d7c9f1070e2c3a1cacc4d02562d1a1c3c46522e90d5e23285210fe241fc0e9902d16250a9e51a8e4113e10a460a9801f02aa0a44527835f054e293a148c29106ad0c4e1898d4e852308ac0b6829086bf08ac0b64357992611948a58ba500124bec28f8313a11e1fc2153ca03149a14ac417884a852313fc2938219a5f22e8a0d7d07f0e7604fc360808f0bbe20320c8c1fd1a9e3b6469285bd0fde1fc43fd86170d1217d43ca873b01de0e1c086813c803f054c00f41638606304a089c1912425007e089801f1422442c5e9816316da05b427e8d4f0ab21fc45e5873b20fe1b0435f85df0ca61bf409f8bc9011e05c60d78dae82c7044c00f8a1122962f4200fc11302c6442c511801f001200846a787f10ff60a9c383933b1425007e0b181132216288c1a989ff0a321ba4510828d224a17bc7f8860b0c3a1fa43f1946322e2420c9608f711fee3f6c22f865d003d058e089817102da0ce409a8163069e0d4c28c86e9224a188c2f580090daa) (q (ReplayFast.packedGroup 6 0x1fc483f86c10bbe1cec09f808f03561fbc423929b154e1fd43e4889b00b213f419a82cb05260ca43b881ff04022a948b08a9d09ee132c6d78a9b06fe117c2da83cf074a1d042268781048d0346155805101d613f428e87f10e7639543f78059091a0aac0c440b58e8a4e4a050d299250d0166155805101d613f400f80591a9e1fec383835b02e6039202cc0a1055601440d581fd00b203ac28c8d4f1caa1fbc3f887fb02521de483f870706b6056c05a819102e20d24858819f0dd2453c9dc40a1855601440d5805901d6353c72a87f1025241fc0b981e3053a129472a81291a9e1fc483f81e302464bc406580c909fa03441a482f30cee02820b9c15b00b1028627e91231a9e1fd438187f10e761fbc3ef80c109fa23b45d18b9d08f6144c25583a3014209b45cd40a18fbe13f423d84ab08b202841f586f10df61ef428585b10a76455c32b83810b09034689182d080b30aac02880eb09fa007c02c80d125f215644f140d18556014400f844680b30aac02880eb09fa06ac02c829d01a205cc6a787fb0e0e0d6c21e8335245905ce3f0939281a3353c92187f121da282202cd2431a9e39543f8812920fe40b451d405180a205cc16f84bf01a2085402c83191afa4d0c19d857f035e44e219dcaf106ae2a1a16fc21500b205cc18c8d7d05be0cec9a1910b159a050c56a433ba6760c0c70187a90fb6353c578857f0a39085602c8353063235f4885833a82e705cc02cc3191afa01640ad8a992686085202cc2df063235f4010805906c313f46a792f90fe220bc4f4405985be008402c83191afa2a644ea8d4f066a0cfc13c87f10e7641fc6ef86fd0d7e1b0414e82a1153a194c2ef8a97059a4bfc0c5858109d608342b0420b9072210c83c870504150c6618c805086af09847a08d4e86331404155848d0a3a1fbc3f890790e7641ac280818924350b9e3d087a30e760622105c149031341e40a581690625034613d829d03663f9c94f81890056034410583fa85bf12fc02842d1974a08ac5cf42a39fba2e920ced1b515e9066622c819c831b2dac181818d18d50146028819905a235f44ea815b15322a941518257154d0a8e6be82a313a90b460cc8051048a0aac0e9850105be056c16842df8ab22822168c5591739074e280851d25e239543f8873b01de0dd41894199833201446be934303a6056c10a82d1236641fc84b910b16150b466be819900a2074c151c15b06f508565708ad90bde16f40a18ae283a74d0c4f489e1212e17bc42185bd0fb627ac6a782230c52044432489de83330144280851d0fe241fc84b8671033229ac0ad8c848333140428e87f10e7641fc3608671027a04fc10a90f5212e1fbc15581170332056c63e81431926349476c82df054506665268335273d03f6189943080a3039c0e9850125f2074c280851d0fe241fc39d87ef108e41e40cc833f066a016417380212282377c09f86bf0d820c9c150808f0ca6177c16882cd0bba03f40c5805085cf140402c8335233e0b9c94d84b885cf0b9c0f141d39afa074c1d941998632140428e87f10ff641fc383835b03310c666be831909fe0cec1bd836086770dec55343198a3a1fc439d907f205a4ba454f42efa8621f2c99a41afa0fe4a640d7424d897e00820f1d02d1729066697c902d173903962ac8ada80b3139c6be851922020eb419f81990dbe0db402c84bf0996165401092750b960c640eb83a1219a096c26d84e10892128c22886531ccd01661d6833f0a3235f488081990dbe0db427382ef00b213142e581d70742433412d85a125d501666be84e7075a0664177851922021b7c010869b099e49d428e87ef0fe241e439d907f00b251a42e283e707ca3e7c2a38c0b0a2e093430086a5008610a4072933d216e05948cf837281cb039435f405987721a6c01082ef067e146436f836d048a075c1d090cd04b614c4224846b017601640f1854a85df4acc2af851d0fe241fc1ab909713d9066686c83ad067e14646be910109ce48740cc84bf099600842e583191e461b442d184bf004213f426582cb0a6a45bc3299463093e0bbc19d8e66863313f428e87ef0fe241e483f8556833335f41d68519243a0cfc880854903320c642d2862912d1169642784408a9351a42e28f9f0a9213ac41641999afa139c01084fd0a3a1fbc83c87f120fe155c28c921d22021b440cc85a3864e25f20ccc1990b460b2a2abc557233e2cfc84b8b0c89cf35f428c829d253e0d14880924b22f64a1c909943d109e19142d48005097e1ae40b091a309ce159c0b7836b1e59077e09c81de8b47302c00881ca8b43213c15086428b2b1284a0045859a9e11ec3eb40858a3a1fbc83c87f11db2349499a943101de173c2c68681094e1dcc90b808507d90a8e2c6907f0d7e18fc83f86c10d7e03bc3ca85650b9e0a8a2c0d10313d515fe27e9275028600822b1cc8b287e324a2b0c1b700a1157e3998b6a8633189434883188aaf2a3c84b8a7a8aa719ec5a04551800a0b222a6d1e50fe1016673e8ef91ffe0164761454b9d563a4c2548e4a8a63416c81f84a91e99016602c900e8a2f075c922824c89e33d2c254903a89df0c9c80544eb864e0a840b7826887430db412c81d6801b0cd4006437b8a3235b2124c5b709fa19fc18286b1105220ac41887790f0e41fc3ed83a10491034e27b83ef01aa034c054837b0055) (ReplayFast.packedGroup 6 0x309a0f3c08902a62b8c29087fb0e0e098499d8a9104c62b520c6cc9316164bc428080c10f560c340c640eb82b603aa098c4ff03cd03ae27f8089009e054c13b80eb08be146c3f8907f214e0a44114808881d713fc0a9851d0fe241fc853829122162b82027c15b009e039c0a980eb17e2324c4bc805515c503ae85e86710445013e27f80e702a614743f787f1108e1cec0758e5525e24a6c0d2813103b219c40278c248263211c83c813f027a05a403f8037022a04c2075c4ff0a3a1fec38387ef108e09ac848898b01d509ae570804f1559094e27f92fd22163112123d10b183508be8858ad684472b2411184fd034904c609887ca83a709140e94229a2164dac55d4223a2462b8a106c183091d03963b080e480b313dc02c420781aa0ffa0e4c1d9179d06ae10881c8834b0aac07541a3855606aa053c0a7040d06661a6826a80bb001402e416584e6068a095c50d073d039619384c681570b4c095408981ca072404480ab034a140410681990fe21cec37e8164841b072407280ab011206942808051140e2ecc5c2846508d1069654e84d113a902ae0558089049a069405581c900a2132c2a28b82834b0224055824d039201446a787f120fe3d3c6a787ef20f201440e480e5045e467c1f787f120fe1cec04480ab09ee117c1118513269e04fc85385df011e08a45bf8629085a083431783930349088e22f80510392039411782231a3e0a42117c5451529088682a8220844701440c48b8e839307240f5c5010b160a420e4c0ab0996022407281c913d207ac57641c9811203940e4914b13bd072622f81c881a7144c1f784f708de0164069844a83ff20e436040ab83fe03940558a9f011228242808051176e119428f87f1215e2e1a0c8c5010a3a1fbc83c8190815702ac111422980a2280492181d8844707fc072805122fe2a520ffc05101ca02240ff822323e20144072808903fe088c280858b1455088e4f19395158108566c4883883ff4d9c0ff420189fa15620ffc08901ca0144055917f13b107ae23081ea8113056c04441ef8a02153428e41e7845e486a0f1c65d05d90676280858a8333384c28f845b141d02fe05f8d4e827730847ac8c0e81130664072819d011207fc06c813b040102260ce819901ca01440448ba315c23094280917f190a091c27b81ef050e016425f8563189902260ce8199018203940f182230a0202241148387127a079a044c22301ca06640ce81e309ee030406c84cb03de0a1c02c84bf0546022410a422381ca06640ce81e31532425c42184cb0fb6088c56b41e380a204ec0f14247a5f22932114ca0308ca1c220f7c46f01a50676072851902c20664060891d01ca06740cc80e500a203640f78aa5152a2a4c1ad93bf0f4204742378847153e14ac27b80d300b22a9a0f7c0d9018203940f7822906b61e8c3d4873b20fe1f6c9a6909715fa353c21f8b02845303940288ac703b207f41ad87a10f521de43ed8d4f04a62b0c305864904462af20f7c0e500a20d6c3d087a9108e1f6c11481ef097e49d428e4229958e2b2429581d88433116c1f141ff83fe2a645018b9b1746140447586fc83ff07fc28082190dba4bd210cca4505e229320ffc1ff13ba1f4c3a192e883cf132c521419981ca14640cc8160833b014485e819c835f12fc408419d952a4d0c55f4199833a066428081af03ce2e8c26a8c7c83cf06bc0f3421597ca114c63b41af835e13dc0cc85010a3a1fc439d907f027e023c21741e7833214040ce81e7271e2e6a0f3c5010aa90666072819d15c206bc0cc84f703ce2ab40278ae30a2611bc21f91cb15ba182c6a787f10fea1cec381813f011e19bc4408ad70bbe117c20841e78286039454c805115762b8427b92e70a3a1fc439d813f011e11bc33791af15ae15a422f800302ee0c1c541419d835e079c33880e5042a0674552421581ca085454e845921c5085607291b506b61ea43ed8d4f097e2bc20f3c671035e03940f3912309fa12fc58141e7835e3d0c072910b1a9e148422f82150d6a079c211421581ca132c577420195322b8456c8229155907fe54c8ae115b2028c17041efa77e047457e84091561066654c8ad903322b820d7c1af01ca01440f185010a3a1fc439d907f03de4d346429097173907be280851d0fe241fc0288c25212e2e020f1cabb22fe2b6a0d7c671035e03947a18d4f0a42428c57e8af908be131457341af8ce203940288ac71e86353c1118ac3098a2af20c8c04f05dd05c68858ac881cb0554072817102a60ebc0b881530a3203946be828d099611dc3748fe482e30554072817102a614646be801f026a13dc2268d7d09321ba41468fd31e1e0aec7fb417181ca05c40a9824c831313f4234417189fa01440aa8189032205c415382fd043105c66be817083230644649906f1785064623289010a3e3d0c5d24189845613f40a99123149d05c6480852716e211948e440e582a603946be801f031205c40aa9395173906266be90bd003d03968bf80e482e74d3439d87f1072e07ba0b8c155148d03966be801e81a315449f84059826e120c226405180b20aac028801f01a203ac6a787f10ff641fc383835b01ca425c57040e582b60aac028801f01a203ac1b080598556014400f80d101d6353c3f887fb20fe1c1c36086bf0aca194c32a805906b62a6202cc0d10556014400f80eb1a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e9a06fc0090c0a0fca06bc00902d6308c1858b44819b00245178309149502fe86b841b21dd02e600481b48113002431c40858a1213ca00bc6e9002d01ee0048c4b03622b7a036c00900d9016e00484c080ab002403689e7127e28fa028c0091da5007e2828884802f00240348a4a8013005c02880090112007c13a83370d42353a028c3ad001101361f791ea803f005c0844009801204ec00f4009802e002402680e516160d7c044404d8212014402684650a4e06240ec405189fa01ec02a804d08ca0024072805b15920144676851f0bbe1fc43fa873b20fe1f2409f86bf011e194c99084cb1b5e2a440de8aee80b7016c026407b82120134004807b0346149c072820115fd01ee026800900f6149c0ec80bf156101ee27e846501ca2bfc1bc8ac880ab0394026800900aa4e5c57b40558a4e1004557404d82120024072923913d2275c02a89ea801300240d181a5019a013400481a501ca29e4a1f8a41053a353c3f787fb0cea1c1c19e835b1499013600481a326fa06940d18501009a01561d4928c809b03940d1889300a9002602680090212347c0ec4009809a002428080e5181a01ec0b6890116f901ee026800901ca0764606805b88ca0622026d2430013002451080e5144621840ec83ab027e04f408c8115032100260848009287e01345208671149a0cf4280851d1db24bc43f7824b09ad0136280928d0c2a114c425841901de01ea004c00901ca28cc08481ab01ca224c1fc8d4f25e239540f787f10192046406b873b0e2e029409f40098a020024026805b03b2037c010851f0fe241fc35f86c10cca196405c8d231d6203bc2c685cf010a1cfc9c78954817303945fe938f1819016e004886d20f21fbc05c805b2836353c65a405b817203949be8cbc809b14040268a21271e2862026c501031e002408880e50356016c531804d10de4a3420c884b00f74bc4093853880b70024088818d0a02063ca1f807b14820cf402d86bc831f0394532938f14f1063633880e5149e2934522807b1429058e314834d27d103960728d7d02c505ce19c81831c2e17ec8d041658672077c14e9213253e063a072c0170276007c0724163802e0396072911880130024044413b802e022400485450041039600b80e481ef0d0c09d86250481039607b8d7d01ee0224004804b84ea0cdc22086290262149402580e50f85054693981b303a104ee1028275066e00b4970832a8263081413a833706861ad4289887b088218a40708525130a05944be81ad0f0a17f42c3410982da022207bc155011203dc00b8009004215140ec40f781ee005c044800902120082066c4fd0199042627e821924860424232851f19da1fc42f085e70e7641fc09f813d0d7e025c048854501de13f428f87f50e061fbc2ac85b10caa18cc29d879b0e5e083a084c3370a8a353c56387ef0fe201e43c38ddf04fe0a4c14e8a8f15a619fc33040f7802e0224004802101ee07ac2a289d9066e353c3f88ddf00f20a7413f89db0492274a07bc017001200844f48545052103ae2cf82f480df0c5c952405ba0f2211c26b814b04964b0a027c46f0211005e0ad808901d64a4c02d8501011203ac13b801700de013c23880d9021202c407b8c93271e31fa07bc08901d609dc07b806f002e0ce4027818d026103de037805b0a0202240758277002e11c406c81090162074c09d404f80b602240758277009e230c181830d01ee066c59f8257168104c611592a9098a312207bd10b183101be02d808901d6081413b834504c603dc0b18131050e0544228806e82a3140428f84450fe242bc6134131826205420b1c04f11860c348858b348277016c04480eb04ee005c0b88163098a04ea0b1c8c306ee058a0b8cc43184a0f7460b405b82b602240759293011203ac0a9817100b62aec19c82770a321b8c571817315964aa40c6d063109505ce13b8dbb01e905c604480eb2526016c04480eb02a609dc0b8833902e603de19c820504ee03d400280f7063905ce256933b22162b52037c0d90212099c0df806e81d703ac0b9829081d7056c00b817303b2054c0c68abb034a353c3f887fb0e7641fc38380ea831b054c87581a5098a2b0a0b9c15b033a05cc15580890a32076c14086e9031a181485e8b430cbe0c2c80841db802e11c428081d3a14e070641c884320f21c140a583e9027d06760ad805a831b132c00b405b802e15140a984c5217a2b72027c3091185005e04480172526016c148804f02b605cc85e8c6f0a8a12fc638405b82b6013c0c6815315ae43ac02d418d809e054c85e8ad6809f005c044929302b6013c155805b0346353c3f887fb0e7641fc383829101d702240a9833906b604fc35f8ae1011e194c240928715060924565404f81ce054c0278671033a0764612892900a9013e027852108be2b8485e8ac6809f1fc483f8f43214e2aea00bc15b0112013c0a9827701d61464373801718ee2bbc0c6826311860c0c62a418d9956172c9608b50802f03ac02782530112054c117820504ee01d41a2826320ee07040df801720ba076c12340eb82b603ac044804f02a609dc0d580e7031a117c0f385210fe21fec39d870703a6088c99d89790729088e627813f04c242440478b41090230620e9c04f011209dc0a980eb031a117c0f385210fe241fc2da85190dce01d407382630b96429c71081d31f0a) (ReplayFast.packedGroup 6 0x14435f865301410146028815b063e17ac03382a1053e0ca403280470a260ce435f86c10ca6177c10683fb06b220ec3d1808f00f24f7c02e86e903c21b62050c3391bbe1e8c79083fb06b1019602880670672056c14e943d0dd20562023c05100ce0ce40a9815b05e6011ca14829d06920cac2f5850501420aac105848d109d011e0ad8067008e0b84032874700a24a4c0ec815305e60e048cf832b014e210c382813f011e120410c84af060a068417d40a782b640b40994065a0fe4584168405180ce0ce4155815302b6029c02882e705e606fc283806507021f3c33e80bf9096214488e873b20fe1d3481680fc80cb0a746ef884b0e8e3914961929b266a19dc305832b0182492c17a92eb22824994032849480a3011c0a9806702b61b8c19c8051061202fc137830680a3011c033815b0dc60ce402881b5017e09bc1bd40bfa6760c0c3d1807901f2101a028c06701ea056c37183390556141c9c38327053a02fc1fd8359250220ec41b834101ca1e843298491011e014424681c527321f747fe40bf853a0c9c140908d2512427c681859f020615e405f40f580ce0ce413b80d9033610341fd831d01e904267b287352615019e0ad806705a2020685e800a80cf011c0ad81530212039c108806705c20204151406782b601ec11a826d00ce04ce25f836082130bcc11a83088187458416287eb107200dc83c81690292030c0a540d585e20c640e082d107ee07aa058c305070102be1789161061102762e5803f1fd50166084819c809f10c42794047808e02740ad807b0dd20cc405c4047813a02c423783ef014e013c06a8133014e02c404e804f008e132c06a8339071e1ecc01584891c49011e058809d0672054402c8047015e08e202cc15b014e02c402780d501b20ce497087b300560b1c0a98f7f0f160a1c02c8351044d054605380b1013a013c23780d507de04ce21384d9233205c204ec153013a03ec099409d816211bc0a8809d045a220407d9094813b05441418277050202c40a9821124ca11bc07380fb2396425427d8513055a1b948f1809c82a30024058815127be029c004846f0162054444084d908521e2c4ae8047076205c6712802a82a309dc14092650506177c2fe822d227a1e7c323821882670a0c13b8281016211bc07382110c12200c22484fb0a26138c6b886e5237615e4116862d013b027410c81eb04520904099822e829f0c3411540ef8656467c1c0400b801605c4563400b830a0544135800b098630f2005c185029e1414135800b0e8e41fc264902d1871002e0778a31263a0dc2004c009001510460048478881300242fc43f180120fc212ec00904b900ee004803a85630024158440180123cd201fc009007d0876004821c80d30024034406b801201aa1ffc00925ad0fee004937e87e7002447f43e98012220a1f1c009147d0ece0048a1e875f00245bc43ad80122ad21d5c00912350ea60048466874b00244e543a38012270a1d0c00914e90e7e0048a4a872f0024530439580122f7a1c9c00918290e1e0048c5287030024625437b801231a21bcc00914d10dde0048cae86eb002457d4373801231721b0c00919050d7e0048bfe86af0024662434580122eea19dc00919650cae0048c8886330024664431780122baa184c00915e50c1e0048ad085fb002456242f380122b7a178c009160d0bb600489e685cf00244b642e1801231ea16fc00918e50b460048c8e8597002449a42a780122e2a151c00918650a460048a2e851b002461b426d8012308a135c009187d099e0048a0c84c700245cc425780122a8a129c0091761092e0048ba0849300245df424780122ed2120c00911a908ce0048b30845f0024592422b80122c52114c0091519088e0048b3c843300245a2420f80122da2100c00916b907be0048b5683d700245b341e7801227e20efc0091699076e0048c0883b300245f641d3801232e20e8c009198507060048c66837f002464841bd8012333a0dac009197506b60048a76835700245e041a9801232a20d2c009192d068e0048a56833b0024615419180122fd20c6c00917510616004815f187d05c60048157187d05460778c2502e2310c518906f171a0614599818d02a22f4400f84dd187a12fc61c418d8012309461f8c1708860c0c61e9325097630e20c2c009187e0c3413091d70f46234c61a415184e6021c0a892b10b9905c6362814f801230fc0ae8009184a310c2838c3f146205c4442906f17a22e3493f8b33061a09848eb87a10f7630d2043c087029e3f9c0674087a4e6021c13981b3030a063411e418f8c0a1942043c087046609cc0d981f0810f09cc939814f0366081406c88891612458c0438185031b3e242b881f28313002403489f902b62d120b6c577261905ae0e685ca80f7017c0a9816b00122b7c6118c8900f6002464480090692308c32f8505001617ac33b90a7107e1c04647816d08fe31ca0b6c471038105ae02f8009184632240048d1f19210206872835910764a0493d87a10f46196433285e10bda1de40b4873b027a045408c82b50f2a020405287170dd61bb439580cb0c2606a2084c00922fe327202fc05f02ba42f400491bd187d017e85e800902120024077815d00be00245c5893501ce14142218133182a072413180d702774c94072410982ba30ea077c00902ba30fa072c35905ce)) (q (ReplayFast.packedGroup 6 0x67c07180a30359038e0aa839f0a66038c06092cf076504ce0058155073e0f8c99d87a320fe04cc0058155073e0f8c99d87a50e02016c0ac81890cfe126c329839b059a060c0f3415982aa0e7c1f182910c3e0de499d87a50e02016c0ac87190996068a0acc67f0499032e94d80ca8267425c13340f782f2198c2fa821a81cb104417040d58d1e0a9425f818e8137039c04d40a3a5a6140c065409b8136028c12940cb82a20442012c0930dd5002e07280f7001605bc0898159004a076c0a9827b0196096c374860d01a9032e0ac82d101ca0704005816f022600940ed827b03d60c0407b834d010e002437493250a2e075ca17819303a100960b7811302a60bc40b78113001605640438245049207f4168800901960094099905e804b0924040806b004904ce07281c10f2a0b5409940cb83fa03940e082ab07460d543d087a30f2a4d1c39d8297019613743da415982b205be005806906d60222005c00b0315041e1a6816f020d062e16880e526f60702099c1db01ca070483c8779268e467c12880c1131a0c62005c15901ca0704036800b052a429c32f883f108621143c18705255e05d4974813f0f3a092404781fb0f7d03de07281c1037a03dc18c81330226370c4298707031603940e082d100da237c005418b837a03dc18c815501ca0704a1f82f08267056c0de80f70632140c07281c10d123d6c16840f7837a03dc09982d102a60bc407281c1044a021c124415982b6044a099c15b01ef044c036800b22fe062a072c0f702b2058407b80e5001645fc0c5813281ef056c07b418b897e074207bc11301ee056417880e50016429c8bf883903a241e425f9393063103de072800b03b6062c0de90a70cbe210c9c8870504921bf409f8081011e03da0c5c6c5081105660a981550112044a099c05f05a10396036811302b60b4414e813305e241cc07281bd1c8a19dc92a8315270d04ce03681c481cb01b4089815305e250a418c850502b60b4415586e902661234072820b061a1afc0f58653059a062c0ac41c582a6044a0dbc5b706161ab20cdc2a7032f17bc005408589ea0fbc042418982a20082051c09901460e5a0c2c591101d05ee64a9397193d04ae35a84e907ea0754095417187e249420a8c15502a6130c25f805b02a201b41cf932506f1054625f84c302a605540b8815102f60de4851829082f7130c0aa808882e305540a984c300b612fc06fc6e301bd05460a88153073d0546036826d1afa076428880e700b612fc1b0861f269a1cf41c0873906220a4c34a877905f1030e09c8507018504ee25a83d7266504e628382c0826f19fc2a940f989663982043c15d008d02060e9813702ba044c09c8cb518fa021c0e9808102ae2bd4282813a810f074c181830d18b62d640ab8af520de007c5d9808717f50206155808101f2074a09cc4c303a504de0af81d2826b0574089413382ba13740e84113822627a40ab83a08227044c526815f0741044e85e835b0f461cec3d090791116044c088850527da052426e831282270e8425d84dd14d5040e282834e81f3057c63e40e19fe2071c7f540c38bda030a053c30504c501660668059014e0dac002c27d01f2038413a8267000a43640d6810307c6055417682150d81040e0f383a11e4e0a4407ec335242503e61b5821d000a0cd41638293059a194c13e80e104ea099c1b58ead0d8620e4205879481c309f413a803a800b033413a827d000a00ee13385ef07410016002827d052209d4792819706d6403478d82bb20c1001613e806d074209d413381e7000a38ac0ba85ef0d8221043bb8703043e0a2c04783970852114431e85b908d6068a002c27d00da00140aa82ec800b01b413e825f035a177c01d80ff04ea4afc008857d000a0cfc23680430fc6038419782591dd207fa070c33f08da010c197827102f6072a053c36b00d202860ad83b280c34204360405984f20a140af80cd0765010e29e9228805713d48f6400182b604d41a9815f000209e413a921d00d206241d082670bde03fa000c15f014e0c6c0ad8043086e0cb409b832909da04e419f80010bbe10e4134806100560e9c2b393b5008a0f6405081b703f23b7416e80e100b103d68bf82468143057c05081df01c3367c66f83bf1b3502862e5856c808703840508259008502861d38567019d010e07080a700860e9c13c8275102e02840af813503ce487403440a18142336ca34925c808704e409b802b06360ca402193b5019e057c1b5821c819f0cb418d80010bbe08ec29b40a7826e029c0ad80cf0002177c196831b00220e9c2b383d9047611ac99b40a784fa096413c8275014e09d413c827d02be03340f38cd9248a336a053c15f014e03361b58068814f137c0f38267074203fc2f885df072e0e3c35740a199b2208c66d407985fa197c176833d05e2102435f917f107e21041ba87010e06132c18b85b528921aac305855c80cf07f482f835b09ba46443ca87a30caa1cec09f813d013e100a032c6f90535016e0b080650a66030402d8065002e0224066830d053a42c40f38dc7033e044c1d992cf04cd016e1ff807900b50196032806700f30ffc181806d07c5019e03384010199019e0368065061a079c0b093db0766019c127826680cf0d6c3d087a30ef23bf486e406588020e7a02ec2e100a34d0c1254047808e37d4023806700ca) (q (ReplayFast.packedGroup 6 0x6a40ae8a5b11b61f92025c15f035101260af815d148500ee8de823506b623645d3402982ba009c10880290042003e28293ed046a0d6c9df879f23221e843d185e120f205a439d8149027e049c091807f006e003c1c686f70de6007c10183ed0ee21e5c32082b50edd00a6014835326ee017c4ef939711b62b92014ca9b229605744ef4027804e31140af8386804f00a40138c5080530d6c46c8386804f0e1c9bc815d146d008e02c808703b20ebc009d1bd0015003600690bd03b100360058001075e17bc9a280a08003056c006801302aa000401d815b000a00a490e80230616002c0e785b71f923a941674023839e0bf401181c9040a058a011c393018e02aa009c155000200ec0ad80290046009c02482b300424874002800b00f2004c2db830b1f91004e00281cf05fa07249cb80c70b6e4e4c1518ef10e8e004c39d907f01e2497c09f86bf1a424934047804a80f3002c0e78ea5059e0bf40e4939727260a8c3a3907f01e21b0435f8d211206177c025cdaf07e10126013800102b600a4011815500760cdc367804b000a002c0e785b71d9a002c0e782fd0392031c03c9291009101e63059207227a19cc2bb824301e21dea025c02902b6055490e40498b6e3bc2013c15b0046055431482b300950006000802382b60032000c03b02b60cdc1a18155004609d4102887b0262012c22080010cf21a2c3e182a9161212fc1da84f90256009a011c02302aa00ec0ad8079009245fc005815b000a4e5c041802100aa14148bf939707560d7c32f90a724a220e441f88411086046408a90790f8e1c043818705027e132c04881910b6a118c3558097028e031407486eb01260f4a04bc463024e12a437583cf01271ebc86a83888107008c0aa803b02b6001419b84bf06ca0354302820106be0fc41bb81b9037609fc06385fb24b63bca024c02302aa0d0c01d815b000a0cdc17e82330392031c13f804923c2008425f8365056603547b9860507e206e430e8607064e3bcc8b583b480931d1c39d907f01e204fc3608187011e177c11f81fb041202b40a6402382aa002c1a1803b02b6001419b804904fe008c0108093055e0b2c17e81c9018e467c041850502524e5c33f87470e961d2410593030e761df43c486c10d7e04fc9f082e90bce195404b8091034e18cc0b3810f0f2d024e1838393072a015605a90a68047008c1c9917f097e0dca011c6b5000a0abc17e81c9018e12fc30283f11b621afc7e78ef31072008c83c9347028a07ec16d833306963fd2024c2330452088c0d8917f004212fc100403b82b600b60368004805301a400cc15b00090036204800587d2028c176803b07c600a41558005035a0ac40244005822602941a18005076600b400c850f0dae00a419a803b001a03cc133909703fa20e43ca84bf0526213a006c3b306860f8c0f3910d27ed00160528029066a0064006800506d900a6016803b07c60a4430f8028807700b4252801901460bb41f4911f035a00ec110829080770064016911f035a0294051836f05d900b605280a305da044401681ad0076347c148403b835a0dbca1f83e2805b044405280a305da02fc148809f07c601548cf83790e8e1cec83f86c10bbe04fc047800b0076024c01683b2813f029419a829d013d02fe05280190556087200cc019014b028c0b04019814600641f180a50766016405f829101921c4408840c985da002c06481ad0ba24a6c33d81e7109a0c2c2db84d28193002c32f90a7107e1c040cc81e727ca06da052c0a305da0fa405f8291001645fc32f90a706f2494441c883f1082210c25f8119022a41e43e387010eee1c14088813f0a0a46748f0812701921bac38b84cb034616d49fd830b056e121c35593b1094e12a405283fd07a102fe00c83e3053a0cd436f809f84aa028c176848d053a0cd415581e9287a194c33486bf03c20acc08885050415006605182ed00320a440d8861f013d006605182ed00321ce43a19079108a467c816809f822200a625f83788033028c17681130dbe006412282d3027e023c04f8379127e40b40888841108a1ddc01481e70c9a0c140d080be80530cd4014409f827e023c19a81130dbe024c41c883f1082211483c87670eee467c088809f005300a413381fd27620e443ce402984fe00a205fc0a3243a3e7204fc50f0686091416981e70c9a0c142db81a103ca05d41668fab0cd6391a049c13f011e0cd484b91610d7e1b0413383970ca6177c9908daf03ce0e2c18285b70342172c049874b0ed207940ba912a8127079c0d0824505a6467c088864d1b0a12f2024c0bf24f9006608983b305a61b7c04981e7060a00641488f270386099a00cc1e70b6e01641d9801904ce17bc7e58fc900860122049c0a305da0ecc04982c524a217bc32f826700320a42049c6df0766032c0498291052a0bfc32f90a7107220fc42187950f061c1415f813f02ea023c10986cb04cd024e02c83b30556006413390970bde20e441f87eb20f21c04049809f233e044407181450182110431484bf09de213a071c3e902420494262800f0346434c2da811f0cba04b2065c00b066e0cd41b38267052217bc17f865f1ddd028e0aa839f0146099c099805b06aa1e8442380e3019606b2071c05b073e42f494082910ca60c92051c155073e028c85e8290814704cc1a38155073e016c86294230cee) (ReplayFast.packedGroup 6 0xa01fc03f00060f7c727804981aa477c7b0403f8b3a201c7b484371dc20f7c2e5803f08de00141f789831ad2393c0748eaf083a12cc40881f0807f11dc023806a80731ba47b8402f805e012485e82a2805f00e454e802f140e094c1ad87a320fe1cec816813f00522eb425d86ee8073055c129402f82ba094a011c15f0009002601f808700d61e7c004802f053a00fc0118087001601ac0a980390496094c12b8285066a016411580610cba04142db86bb0d2a495c42180a50689018600581ab258a212c83f92250d7500e6043803f00d6002c004802f0d8221043bb803927624a9c0ba80fd01c900e6043803f00d6008c29f805903b209ec04c402f810e00fc017803900c2004c035800b05c202343604061807200bc005806104f646f40ec4061807e021c29f806b005e008c03080998432002c24686e90cba16dc830926920ad01860098039805e002c043824b007e08d4129402f807e008c043828500b2002c0358153013200bc01c8253027206aa01cc03908a606d201cc1fd0eda114c87a817d2132083c1d2837b01ee20e495680390ef20fac3ca861300c1026600580af0612095c046c4e5108100be043803f04fa0a14035853f06860164017822b04c60684289910d014e3eb2017c059010e00fc13e8285001601ac29f80090d8221043bb802f258e07ba017c05903fa002c36088410eee4ec40ba88390f2a0a4c1a18007066a4ab43058513221a1b6c01791ff01a10186202829705320ef201fc00b010e018401f85ef011900fe0308087007e02360ad824a807f00fc36088410eee4ec40ba870310721de4423806102b607f4122815301320bcc96281bf0a2611bc07d91cb0c1618dc8c5825080c31374011403f810e016401f815304ae17bc3cf82f2807f021c004803f06b61e7c8de91910f46177c1d786530e7609ec09f808f08de5004214403f8046021c02c824b212e20e483c85ef058a1fac08b811b03b20b9c073814305de06fa011c087007e0a140058121007e09ec0118087050a002c030808d03fa054c04f82f30586114c04780d3037d027e01f800b04f6021c1428061004646f4046c15301ce0fcc1258257083e1414198834480c300fc005828504f6021c035802300c21e7c12540618d8221043bb92a7237a039201fc009010e00fc1238201001616dc2f780ff01b209f419a8059024607f41a1806106ee14fc8b0817d1072210495681750f2a1ddc381860b0a260a4c31e86db08a2034405991f9005d018606c8087007e002c02c812306861ad4004833504fa080412385ef01fe16dc84b82e3013e018495681750526114430583330a26472c059808c81b3021c01f8121001502c612583450052095a021c24b04c60d149d48256807f021c004812500b20264265800b0dd2172c01f900901620a7494f8129049617bc030905708a214fc021810101b20fbc0978e6a825346f40a74127845646f410c40b187f602c410c4125848a056c04c412182420d82091c153048e0dd42298356824346f412340b187f602c208cc4c3000901de1dc8076822b0ee41d4410f87720e0a081c3b9070903ce1dc9156803f0f2c00f407180e2007a078c457003d038e231801e81ab0f2400f40cb878e007a064c3c5003d031e1e1801e818b0f0400f40bf877e007a05ac3bb003d02b61e6801e815716d400f40a58fa2078a048c3e50121028e36786de80bf0d4c02f405780ae0612050c59f02d9003600681c8813f207484b40998512021c147409780d20012049c47508e60012048c4c91da1020e09a800a80ff115400f4079808e0012025c36306d20cca024c0470059009e036800100920a9c04c802680930adc15c9250804f009c8a38177032e1b02013c233056e0504853401f803e009c16f871b003e009c16f804b18ea4e5c024404b804e007c6368027003e0b7c0258c6f0cba40b423d883f10861f643828493027e0dfc438404b804e007c26482de804f057c0ad8027034600ee8a5800a804f00040c6401f81220574013803b0122130c2648021013e012c282801f10d6107a013c0270122236c04b404b89ba2b9a01dc0a10076024c04884dd14a612ec0108029014500ee9bc808080530d6c3d08169217a1e8c39d907902064fb2013c02720de024c01391bd0225009e013803b1755009e025834d040a01fc073809f004e2bb49cb8ae500520ce403c8a8504e6427c0c181730ed6033c98f4079804e027c048807f15da4e5c57288d904c100a685e8abc804f0244025834d00fe039c04f80790042009c1ad87a120f2467c01490bd1859009e03a939b26a201d48cf8165004d01e6048835b097602443d1907f205a234c0bd404b80f2012a03fc079012201fc0ae8a5a80ff46cc03f808325262eaa041c07f252600ee01d809080ff41fc048811322c2234c5284079810601e403f906f013e2a6a041c07f00f202442d5851520de2e9c47885f280ff024c03c8a0501224d0c46d8a5080f301e4041802701220f7499d87a30e76234c03f4083a6ee42f403c80910106055c55e4079a17a024c04880790147055c4ef40798146009c0488093287e01e2051c09326ee289a050c8db0121027e0ab8090812f285c9bc8bf281270574048c091217a0972048c00b008e46f40c64083833a4de41ad890f185101fe37e8ae50dfa055c0d2407989860082025c04b18ee)))) (q (q (ReplayFast.packedGroup 6 0x4c9425d8a5c807b008c85e8a44805f0464088401b82ae0012003c0e301e20202001c003000e00bc2e085730aea15dc00d803d0aea01ca01ec1cf086e10d401e88111fb610c403a80251b7200fc73980410eae0bdc9ce8f3700d24c6a01ec1cf1fb63ea4024803d1fe501263ae8edb007f00949688ff68037000c003801a807b164402b924f1dbd00be00180071fa6006e004852d012d000e01780070ae24134001809700123f92001c5750ae615dc0178003039e00f42b885750056001c2b98577005e000c2ad81cf1fca00240f68049003605fc93191311d92084405d401b8aee00bc2ba80490ae200ac00385c1039e1d3c3ab908705ee3a7402c8fb500fa3d2c829931b2236006c0088063016e0b92003c52f0dd2056c374803f0aee15d42b885730b8211dc030805309da0ca418d8007059200040cd82dd07e237346a282b71ae5018623b841d09ee0004032802d00c23fb447c80f503350196066800480a7170401f8477277a1134374853d00ca110413c805303660732032c5c1007e11dc2ba857120664ef4374800123de0fbc28980650d9e446c2278155286901962b893bd007e1ba42e084770aea40cc04783430016144c01785af0db6182c31d933d103d00fe3748577005e000c2ba8573039e00fc01ed0051ff23ce401e8f10807f15dc017857500920d4c00185c10ae6156c0e780651d3200fc7a38067056e3c52033c1810eaa1e44394830f1f660b6c40884b5209d01962bb802f0006073c93187570f6e0dac2bb802f00060ae403293bd0016144c2e080750aea15c42ad8061091a17b403d8067129a376415180db220901961a98577005e000c2ba85710ae6170429e81cf2006408482480410572498c3aa8791010601840e681af00c9020e0f68e971f621ca47a2405980b2409a030c06107e101ee00585770ae617bc32f82cd054d019e020838880cb0194810403d892200f2032d035017e3a5a017c02f0b82019404080f1010501962b8857508a200bc015800a805f170422885750ae215cc032802f0852021c047807b0fd6002422885ef23da13dc123865d1fb20354738402f80ca00242e0807f0ae2019c03d802f0dd243ca03dc15d00c9019e0ad80658b82038c2bb85750ae215cc002806702be01fc071800508a2019416690bd1451019e2e080e3000a11442ba8571005501960158a4480bf409c74e801f208d016e02f805b01aa032c73c405f9ff239dc00f900080b739d40568ffa80130574004405180a202d40638e8880a33a4c06a901c807f00fc81b8e99017e408a024c00325be0104740403f807e40640638e84807f035401f4037898600b401b804905a601440e7800901ce1294023808d08de3cdc7398fe5018e042425a8f1280a3450401b829d097e495417a84f9062a0c840dc80a927ce11f201bc00900920272014c013006e00a482f80170356095c016806d20f2211c99a92c30182182c49d82530186002a01bc153005900a600b840100f1005e00b803702a6011c2c1805f0052050c15580e705a6014400983af07e60d14282841f001501461d6806704ad00a601b80170b06011c0a984dd016246d41848029067500de00b800500b600dc26585130692002c07180ab06ba1e9c3d287030e0218ec8e88094806f016c0168017217a4c941464017802e00dc2c1807a806f00dc949814300b900de0a982f303b250a4195850505560b4c0288047049607f401b87470296030404c40378e7641fc3b8813d027e1afc8168037021a047c32a8064813311bc004800b07aa0b62028c2e1008e014204ac0ab0d61023629f806b1fe101de0a9800480e73f6c7ef80bf1ce5016674e80bf2075014e25892b4805f00bc170404f9d0e02d4748404ba04a40e405f8e9a807f3a3c05a8e98806b06cc983816b0b3616641ce4031a6321c3c3ea8114804b00947b38031006a0f6c1f08e4f1ec63d84029803f0ea216241be4035813200d201fce4f004a22447b340358062009426280031ece3d7c35386a91ee23dbc7b68f81242a002a018c0251ece00c400180ad1c9d00c629680251ece00c47b180c91c9d00c66b480351ec200c42078415130612cc408802503e6396c7a98f671e3e3d7c35482d71eda088c8e3813b05e900d60128f67003e393a018ce4f004a3d9c064801f015a3d8c7b080030fee3db40188399096a1a8c7b74031930635a424e84970866013a012ce4f006a000c01f8f6307ce02fc7b0923b00b2105c11e8f691e0a3c7c085804b00623abc029802500e6302c76e40739ebe3c147b682cd0576066a012cf5f091a12847b682cd05760b2c08f82a7004a1c9a02cc03f1ec600d400183e7017e3d847828f1f02163d7c025803124763abc0298ed10fee123424e8497217e3db415d82cb0546047c04a80728097016401acf710a5e00fc7b180c7011a16fc1f28f61006a014c005807701da11740368ee1009603cc3de90cf0206043c2b5848d0c0a3db2025cf71130635a42c9858f0b2e3dbc7b58f530d9e099477f86e70c560bac2ed804a80ef3dc401f8f63018e02340e783e51ec200d4029807701ba1c2c7b5913501463dbc2c980f2811b023404cc52f1ee1023601f8f63018e3dc401f8f63098a132c78f8f5f00c2035c0ad802109523dbc8ff83f11ed90186016804982b61ba201fc3df1c9e00fc0248002807f14b401f40598a5a) (ReplayFast.packedGroup 5 0x14c400684f1007b031401b402d805a00c402287b10a8214f42d9848a807700a40138398801b003474880ad207100e6025804f01aa031c80d4037a07e02b47494035804e1a5a015c599000500060158000806702440004031810a0002017c217000100b6400800080531324000402789860002012c15d0001007e2668000803314a4000401789ea0002009c5230001003e00780131d36032c7504013803e0354822400fa0523a1c0569024801b03140648e9a801714b40004007800e00a40074009a1fa0002002c52f00030004002815b004e000400286e9001a002c004808d1fd616dc05581270996024c05c801701c2456c354846d0cda3fda006c00d0b3e004c001c5cb0006170a009c001000a056c0068013039e000400286e90142167c00480391ce600cc98c870d219e3b6c00c87ad1fb500660008005001215bc08180bd07f20844046401380020014374800d0142167c00492051fe200e4739802d03ba3f4a006c001000a011c00c800d000200143748013039e00240468e7307f211bc7f28031005d004e0058001000a00247d18126801b00040028047001a006400080050dd2002404686e9004a022a006c019004e004c006804304960c0c13140138016003484b883920f2004c07782f2805b000400580050bde021c115401980020062013c00100f100960008005001211bc10384c5002e0ffc8a080a9262a18847f28e73018e3f7a00bc001000a00247e9400d80ee0006044800101ce003405d809b00d214fc0358ebc801b02240008069084a00b415580e707de05541b584090a2600f400b84bf004206c401f803b001a18a4220862f0d2600d40ca8025004e365c78582bd1fde3f3a01ac1b3020e07dc2e08034802f0224034836b000200b415580e707e218147e782ff007600dc2158017004100de01b800a807f0154016403b8076002a01ec00b2296095a01dd14b04c500de8a58246805b01b4016826d000200ec153402d80d20d4c3744017898a130c00b402980fe001c0894017805200b40148005002e033425f83f10c0a00a4002801700020d4c25282d31f9e39c479980711e1a4c2c39b8793061e04749c882468053056c00bc075097e054425282d302c2005c07380470dd200f4020829d006e00a401f805d0962213c18d804c8083181406f83f101ae3d4475481cf021100fe0378075053a00dc92a882d00520c8c242804d00b900f60ad817100524a5c1b0402f8b96000c01180eb0b85008e2e580032171006e0288058801f003c0118a44801f044c017803d14520b4c00d89e1237a281c12789f5061a00fc0078110805f006c4f08a3906064ea4017403f800a)) (q (ReplayFast.packedGroup 3 0xb401c400d8016004c007800d0732005470e8e0b015a33e2003c027004a00840098005003e01d4014801b005e001c00b8398800f009c014801f00ea001400980250016008400d802f00be001c00b805b0d4e010c815401790223dfc00a803d002d00be00d8027004a00840058005003e00fa00dc00b000a007c0158003003500b60178032803b12dc00e92ba80071674001401b805e00cc00d401783ea191c17a8136802b005c0168421250a010400a801101f10116003805e808703540658ea2801b00348228ea1018e40f2020c4130af500f61919358806f00140208037007a031c7514041a08e40ec0648e9c807f) (q (ReplayFast.packedGroup 2 0xc003800b005200744088023004a4ce4018803b00890026013801f00ea001400c8003000e002c014801d0b4e0edc0088811004a004c9428009267200c42798e5f0876150c01a4009a56a153c2ff8601001200c411b8231019d001e00f800b0006008c01b40038016007c03a8029004e001c006802b0006) (ReplayFast.packedGroup 1 0xf8029004e0014012800b0006008c00385a7076e0044004800d256a1ec40008044801b009c00f8075000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34724 : (runProg 6 (evenMask 217) (s34724,get4 s34724 0) p34724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h60 h62 h64 h76 h80 h103 h108 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,(R Z7706 u92 92),(R u1 Z3 1)⟩,⟨(R u29 Z1057 29),Z4800,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1936,Z5571,Z1936,Z1936⟩,⟨(R (R Z2782 u120 120) u126 126),Z6608,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z200 1),Z4028,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1239,Z5196,Z1239,Z1239⟩,⟨(R u109 Z2115 109),Z5732,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3011,(R Z6840 u68 68),Z3011,Z3011⟩⟩,⟨⟨(R u80 Z393 80),Z4350,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1418,Z5298,Z1418,Z1418⟩,⟨(R u45 Z2386 45),(R Z6036 u74 74),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3333,(R Z7166 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z907,Z4564,Z907,Z907⟩,⟨Z1723,Z5432,Z1723,Z1723⟩,⟨(R u113 Z2557 113),Z6412,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3560,Z7540,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,Z7743,(R u65 Z27 65)⟩,⟨Z1122,(R Z4822 u120 120),Z1122,Z1122⟩,⟨Z1967,Z5602,Z1967,Z1967⟩,⟨(R u103 Z2829 103),(R Z6670 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u14 Z265 14),Z4202,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1287 93),Z5216,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2176 108),Z5773,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3051,(R Z6872 u68 68),Z3051,Z3051⟩⟩,⟨⟨Z524,(R Z4405 u120 120),Z524,Z524⟩,⟨(R u93 Z1490 93),Z5333,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6120,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3393,(R Z7312 u75 75),Z3393,Z3393⟩⟩,⟨⟨Z941,(R Z4608 u120 120),Z941,Z941⟩,⟨Z1763,Z5459,Z1763,Z1763⟩,⟨(R u113 Z2612 113),(R Z6460 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3614,(R Z7570 u24 24),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,Z7789,(R u1 Z45 1)⟩,⟨Z1146,(R Z4845 u120 120),Z1146,Z1146⟩,⟨(R u103 Z2021 103),Z5646,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2913 49),(R (R Z6747 u64 64) u68 68),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z300,Z4262,Z300,Z300⟩,⟨(R Z1330 u30 30),Z5240,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2273 108),(R Z5839 u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z6981 u24 24) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z4466,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u93 Z1582 93),Z5362,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),(R Z6216 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,(R (R Z7369 u64 64) u75 75),Z3456,Z3456⟩⟩,⟨⟨Z980,Z4691,Z980,Z980⟩,⟨Z1824,Z5502,Z1824,Z1824⟩,⟨Z2670,(R Z6504 u92 92),Z2670,Z2670⟩,⟨Z3647,(R Z7631 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3993,(R Z7847 u64 64),(R u65 Z126 65)⟩,⟨Z1184,Z4871,Z1184,Z1184⟩,⟨Z2048,Z5693,Z2048,Z2048⟩,⟨(R u60 Z2962 60),(R Z6812 u68 68),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u103 Z345 103),Z4310,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1380,(R Z5264 u120 120),Z1380,Z1380⟩,⟨(R u109 Z2318 109),(R (R Z5984 u24 24) u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z7083 u24 24),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4516,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1641,Z5403,Z1641,Z1641⟩,⟨(R u49 Z2525 49),(R Z6284 u75 75),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3503,(R Z7502 u24 24),Z3503,Z3503⟩⟩,⟨⟨Z1005,Z4775,Z1005,Z1005⟩,⟨(R u108 Z1855 108),(R Z5528 u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u62 Z2736 62),Z6552,(R u62 Z2736 62),(R u62 Z2736 62)⟩,⟨Z3718,(R Z7661 u24 24),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R (R Z7722 u64 64) u92 92),(R u1 Z9 1)⟩,⟨(R u93 Z1077 93),Z4806,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1945 u46 46),(R Z5577 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6620,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4032,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1249 u120 120),Z5201,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u109 Z2128 109),Z5738,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3018,(R (R Z6847 u64 64) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z402 u68 68),(R Z4356 u120 120),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u60 Z1426 60),Z5306,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6058 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3341,(R (R Z7226 u64 64) u74 74),Z3341,Z3341⟩⟩,⟨⟨Z923,(R Z4576 u120 120),Z923,Z923⟩,⟨Z1737,Z5437,Z1737,Z1737⟩,⟨(R u49 Z2578 49),Z6430,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3575,Z7544,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,Z7757,(R u65 Z32 65)⟩,⟨Z1132,Z4829,Z1132,Z1132⟩,⟨Z1973,Z5608,Z1973,Z1973⟩,⟨(R u103 Z2833 103),Z6680,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z277,Z4216,Z277,Z277⟩,⟨Z1304,Z5222,Z1304,Z1304⟩,⟨Z2209,Z5782,Z2209,Z2209⟩,⟨(R u60 Z3067 60),(R (R Z6882 u64 64) u68 68),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z531,Z4425,Z531,Z531⟩,⟨(R u93 Z1494 93),Z5339,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6150,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3413,(R (R Z7331 u64 64) u75 75),Z3413,Z3413⟩⟩,⟨⟨Z955,Z4655,Z955,Z955⟩,⟨(R Z1788 u39 39),Z5468,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6472 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3618,(R (R Z7577 u24 24) u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3881,Z7809,(R (R Z87 u68 68) u74 74)⟩,⟨Z1161,Z4853,Z1161,Z1161⟩,⟨(R u103 Z2026 103),Z5657,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2928 113),(R (R Z6770 u68 68) u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z314,Z4276,Z314,Z314⟩,⟨(R Z1355 u92 92),Z5246,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5853 u120 120),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7013,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4487,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1592 93),Z5373,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),(R Z6228 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,(R Z7375 u75 75),Z3463,Z3463⟩⟩,⟨⟨Z985,(R Z4696 u120 120),Z985,Z985⟩,⟨Z1831,Z5512,Z1831,Z1831⟩,⟨(R Z2678 u124 124),(R Z6516 u92 92),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3656,(R (R Z7637 u24 24) u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z147,Z4006,Z147,Z147⟩,⟨Z1196,Z4884,Z1196,Z1196⟩,⟨(R Z2053 u39 39),Z5701,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2982,(R (R Z6819 u24 24) u68 68),Z2982,Z2982⟩⟩,⟨⟨Z354,Z4318,Z354,Z354⟩,⟨(R Z1386 u31 31),Z5271,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u109 Z2322 109),(R Z5996 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7096 u92 92),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4530,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1648 80),Z5411,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2529 49),(R Z6354 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3512,(R Z7507 u24 24),Z3512,Z3512⟩⟩,⟨⟨Z1016,(R Z4780 u120 120),Z1016,Z1016⟩,⟨(R Z1867 u68 68),Z5535,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2746,Z6564,Z2746,Z2746⟩,⟨Z3739,(R Z7676 u24 24),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R (R Z7731 u64 64) u92 92),(R u65 Z19 65)⟩,⟨Z1095,Z4813,Z1095,Z1095⟩,⟨Z1954,Z5588,Z1954,Z1954⟩,⟨Z2792,(R Z6628 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u14 Z249 14),(R Z4036 u120 120),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1253 u120 120),Z5207,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2156,Z5746,Z2156,Z2156⟩,⟨Z3042,(R Z6854 u68 68),Z3042,Z3042⟩⟩,⟨⟨(R u1 Z420 1),Z4374,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1477 29),Z5318,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2421 109),Z6072,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3355,(R (R Z7240 u74 74) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z927,Z4598,Z927,Z927⟩,⟨Z1752,Z5443,Z1752,Z1752⟩,⟨(R u49 Z2588 49),Z6444,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3585,Z7559,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R Z7767 u64 64),(R u1 Z37 1)⟩,⟨Z1137,(R Z4834 u120 120),Z1137,Z1137⟩,⟨(R u103 Z2004 103),Z5619,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2846,(R Z6688 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z289,Z4231,Z289,Z289⟩,⟨Z1311,Z5228,Z1311,Z1311⟩,⟨(R u108 Z2218 108),(R Z5798 u120 120),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6951,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4444,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1498 93),Z5347,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2481 80),(R Z6184 u74 74),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3422,(R (R Z7339 u24 24) u75 75),Z3422,Z3422⟩⟩,⟨⟨Z962,Z4670,Z962,Z962⟩,⟨(R u103 Z1798 103),Z5476,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u60 Z2633 60),(R Z6482 u24 24),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3633,Z7607,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R Z7816 u64 64),(R u1 Z91 1)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4859,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2030,Z5663,Z2030,Z2030⟩,⟨Z2942,(R (R Z6795 u68 68) u92 92),Z2942,Z2942⟩⟩,⟨⟨Z329,Z4286,Z329,Z329⟩,⟨(R (R Z1359 u74 74) u92 92),Z5253,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2302 45),(R Z5956 u68 68),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3243,(R Z7055 u75 75),Z3243,Z3243⟩⟩,⟨⟨(R Z776 u75 75),Z4494,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1604,Z5381,Z1604,Z1604⟩,⟨(R u113 Z2516 113),(R (R Z6248 u24 24) u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,(R (R Z7396 u64 64) u75 75),Z3489,Z3489⟩⟩,⟨⟨Z991,(R Z4718 u120 120),Z991,Z991⟩,⟨(R Z1843 u44 44),(R Z5517 u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2688 49),(R Z6528 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3677,(R (R Z7641 u24 24) u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z160,Z4014,Z160,Z160⟩,⟨Z1200,(R Z4890 u120 120),Z1200,Z1200⟩,⟨(R u103 Z2063 103),Z5711,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z6826 u24 24) u68 68),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4329,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1408 u92 92),Z5279,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2326 109),(R Z6010 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,(R Z7112 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4535,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z6382,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3525,(R (R Z7511 u24 24) u64 64),Z3525,Z3525⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z4788,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨(R u109 Z1905 109),Z5541,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,Z6578,Z2750,Z2750⟩,⟨Z3759,(R (R Z7681 u24 24) u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z7738,(R u65 Z23 65)⟩,⟨(R (R Z1116 u24 24) u30 30),Z4817,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z1963,Z5597,Z1963,Z1963⟩,⟨(R Z2810 u39 39),Z6660,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u14 Z261 14),Z4190,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1267 29),Z5211,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 Z2165 108),(R Z5757 u120 120),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3047 u124 124),(R Z6860 u68 68),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u14 Z476 14),Z4397,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1486 93),Z5328,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,Z6084,Z2435,Z2435⟩,⟨Z3373,(R Z7285 u74 74),Z3373,Z3373⟩⟩,⟨⟨Z932,Z4603,Z932,Z932⟩,⟨Z1759,Z5449,Z1759,Z1759⟩,⟨(R u113 Z2602 113),(R (R Z6452 u24 24) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3594,(R Z7565 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,Z7774,(R u1 Z41 1)⟩,⟨Z1142,Z4840,Z1142,Z1142⟩,⟨(R u103 Z2013 103),(R Z5634 u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6712 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z296,(R Z4239 u120 120),Z296,Z296⟩,⟨Z1322,Z5234,Z1322,Z1322⟩,⟨(R Z2241 u75 75),(R Z5807 u120 120),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6971 u24 24) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4451,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5354,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2498 49),(R Z6200 u74 74),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3451,(R (R Z7345 u75 75) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z970,(R Z4678 u120 120),Z970,Z970⟩,⟨Z1818,Z5493,Z1818,Z1818⟩,⟨Z2647,(R (R Z6490 u24 24) u64 64),Z2647,Z2647⟩,⟨Z3641,(R Z7622 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3982,(R Z7841 u64 64),(R u1 Z101 1)⟩,⟨Z1180,(R Z4864 u120 120),Z1180,Z1180⟩,⟨Z2044,Z5675,Z2044,Z2044⟩,⟨(R u62 Z2953 62),(R (R Z6805 u64 64) u68 68),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u103 Z336 103),Z4295,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1369,Z5259,Z1369,Z1369⟩,⟨(R u109 Z2314 109),(R Z5974 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3261,(R Z7062 u75 75),Z3261,Z3261⟩⟩,⟨⟨(R u80 Z812 80),(R Z4499 u120 120),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R Z5386 u120 120),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6272 u75 75),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3496,Z7495,Z3496,Z3496⟩⟩,⟨⟨Z998,Z4771,Z998,Z998⟩,⟨Z1847,Z5523,Z1847,Z1847⟩,⟨(R u113 Z2719 113),Z6538,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3710,(R Z7649 u24 24),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4023,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1232,(R Z4900 u120 120),Z1232,Z1232⟩,⟨Z2083,Z5719,Z2083,Z2083⟩,⟨(R u60 Z3000 60),(R (R Z6833 u68 68) u92 92),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z382,Z4344,Z382,Z382⟩,⟨(R Z1412 u75 75),Z5292,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6022 u68 68),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3326,(R (R Z7127 u64 64) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z896,Z4549,Z896,Z896⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5426,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6402 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,(R (R Z7521 u64 64) u92 92),Z3536,Z3536⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z4794,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1924,Z5554,Z1924,Z1924⟩,⟨Z2757,Z6588,Z2757,Z2757⟩,⟨Z3763,(R Z7689 u92 92),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3771,(R Z7707 u92 92),(R u1 Z4 1)⟩,⟨Z1065,Z4802,Z1065,Z1065⟩,⟨Z1937,Z5572,Z1937,Z1937⟩,⟨(R Z2783 u120 120),Z6610,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4029,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1241,Z5197,Z1241,Z1241⟩,⟨(R u109 Z2116 109),Z5733,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3012,(R Z6842 u68 68),Z3012,Z3012⟩⟩,⟨⟨(R u80 Z394 80),Z4351,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u60 Z1420 60),(R Z5299 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2394 45),Z6046,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3335,(R (R Z7180 u74 74) u75 75),Z3335,Z3335⟩⟩,⟨⟨Z920,Z4568,Z920,Z920⟩,⟨Z1734,Z5433,Z1734,Z1734⟩,⟨(R u113 Z2558 113),Z6416,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3566,Z7541,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,Z7745,(R u65 Z28 65)⟩,⟨Z1124,Z4825,Z1124,Z1124⟩,⟨Z1969,Z5603,Z1969,Z1969⟩,⟨(R u103 Z2830 103),(R Z6672 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u14 Z267 14),Z4206,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1292 93),Z5217,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2187 u74 74),Z5774,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u60 Z3054 60),(R (R Z6873 u64 64) u68 68),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z525,(R Z4406 u120 120),Z525,Z525⟩,⟨(R u93 Z1491 93),Z5334,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6122 u24 24),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3395,(R (R Z7320 u24 24) u75 75),Z3395,Z3395⟩⟩,⟨⟨Z944,Z4618,Z944,Z944⟩,⟨Z1765,(R Z5460 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R Z6462 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3615,(R Z7572 u24 24),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R Z7796 u64 64),(R u65 Z67 65)⟩,⟨Z1147,Z4849,Z1147,Z1147⟩,⟨(R u103 Z2022 103),(R Z5649 u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2916 u61 61),(R (R (R Z6752 u24 24) u68 68) u74 74),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z302,Z4266,Z302,Z302⟩,⟨Z1342,Z5241,Z1342,Z1342⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5843 u120 120),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R (R Z6991 u64 64) u92 92),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z724,Z4470,Z724,Z724⟩,⟨(R u93 Z1583 93),Z5366,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2509 113),(R Z6220 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3458,(R Z7371 u75 75),Z3458,Z3458⟩⟩,⟨⟨Z981,(R Z4693 u120 120),Z981,Z981⟩,⟨Z1825,(R Z5505 u120 120),Z1825,Z1825⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6510 u92 92),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,⟨Z3649,(R (R Z7633 u24 24) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3994,(R Z7848 u64 64),(R u65 Z127 65)⟩,⟨Z1186,(R Z4872 u120 120),Z1186,Z1186⟩,⟨Z2049,(R Z5694 u120 120),Z2049,Z2049⟩,⟨(R u62 Z2963 62),(R Z6813 u68 68),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u103 Z346 103),Z4313,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1381 u31 31),Z5267,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u109 Z2319 109),(R (R Z5986 u68 68) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7087,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z830,Z4518,Z830,Z830⟩,⟨(R u80 Z1642 80),(R Z5404 u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2526 49),(R Z6288 u75 75),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3505,(R Z7503 u24 24),Z3505,Z3505⟩⟩,⟨⟨Z1009,Z4777,Z1009,Z1009⟩,⟨Z1856,Z5531,Z1856,Z1856⟩,⟨Z2737,Z6556,Z2737,Z2737⟩,⟨Z3719,(R Z7665 u24 24),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3794,(R Z7725 u92 92),(R u1 Z10 1)⟩,⟨(R u93 Z1082 93),Z4807,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1946 u46 46),Z5580,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2787,Z6622,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),(R Z4033 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1250 u120 120),Z5202,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2133,(R Z5739 u120 120),Z2133,Z2133⟩,⟨Z3037,(R Z6848 u68 68),Z3037,Z3037⟩⟩,⟨⟨(R u1 Z408 1),Z4366,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1428 60),(R Z5309 u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2411 109),(R Z6060 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3351,(R (R (R Z7227 u24 24) u74 74) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z924,Z4588,Z924,Z924⟩,⟨Z1749,Z5438,Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z6432,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3579,(R Z7545 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R Z7758 u64 64),(R u65 Z34 65)⟩,⟨Z1133,Z4831,Z1133,Z1133⟩,⟨Z1974,Z5612,Z1974,Z1974⟩,⟨(R Z2835 u120 120),Z6682,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z283,Z4218,Z283,Z283⟩,⟨Z1307,Z5223,Z1307,Z1307⟩,⟨(R Z2210 u44 44),(R Z5785 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z6883 u64 64) u68 68),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z533 u12 12),Z4426,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1495 93),Z5342,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 Z2478 108),Z6152,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3417,(R (R (R Z7332 u24 24) u75 75) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z957,Z4656,Z957,Z957⟩,⟨Z1789,(R Z5469 u120 120),Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R Z6474 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3619,(R Z7582 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3882,Z7810,Z88⟩,⟨Z1164,Z4854,Z1164,Z1164⟩,⟨(R u103 Z2027 103),Z5658,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2933 113),(R (R (R Z6778 u64 64) u68 68) u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z317,Z4277,Z317,Z317⟩,⟨(R (R Z1356 u74 74) u92 92),Z5247,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5856,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z7015 u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4490,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1593 93),Z5375,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),(R (R Z6232 u64 64) u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3464,(R (R Z7376 u64 64) u75 75),Z3464,Z3464⟩⟩,⟨⟨Z986,Z4705,Z986,Z986⟩,⟨Z1834,Z5514,Z1834,Z1834⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6520 u92 92),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,⟨Z3665,(R (R Z7638 u24 24) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z148,Z4009,Z148,Z148⟩,⟨Z1197,(R Z4885 u120 120),Z1197,Z1197⟩,⟨(R u103 Z2057 103),(R Z5704 u120 120),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2992,(R (R Z6820 u24 24) u68 68),Z2992,Z2992⟩⟩,⟨⟨Z357,Z4322,Z357,Z357⟩,⟨Z1401,Z5272,Z1401,Z1401⟩,⟨(R u109 Z2323 109),(R Z6000 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,(R Z7106 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4531,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1652 80),(R Z5414 u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2530 49),(R Z6356 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3517,(R Z7508 u24 24),Z3517,Z3517⟩⟩,⟨⟨Z1019,Z4783,Z1019,Z1019⟩,⟨(R u45 Z1879 45),Z5536,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2747,(R Z6566 u64 64),Z2747,Z2747⟩,⟨Z3741,(R (R Z7677 u24 24) u64 64),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R (R Z7732 u64 64) u92 92),(R u65 Z20 65)⟩,⟨Z1101,Z4814,Z1101,Z1101⟩,⟨Z1956,Z5589,Z1956,Z1956⟩,⟨Z2794,Z6654,Z2794,Z2794⟩⟩,⟨⟨(R u14 Z255 14),Z4045,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1254,Z5208,Z1254,Z1254⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5749 u120 120),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3043,(R (R Z6855 u64 64) u68 68),Z3043,Z3043⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4378,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),Z5320,(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6078,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3357,(R (R Z7264 u64 64) u74 74),Z3357,Z3357⟩⟩,⟨⟨Z929,Z4600,Z929,Z929⟩,⟨Z1755,Z5445,Z1755,Z1755⟩,⟨(R u49 Z2589 49),(R Z6446 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3586,(R Z7560 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,Z7770,(R u1 Z38 1)⟩,⟨Z1138,Z4837,Z1138,Z1138⟩,⟨(R u103 Z2008 103),Z5620,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2852,Z6696,Z2852,Z2852⟩⟩,⟨⟨Z292,Z4232,Z292,Z292⟩,⟨Z1315,Z5229,Z1315,Z1315⟩,⟨(R u108 Z2220 108),Z5802,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6958 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z537 u12 12),Z4446,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1499 93),(R Z5348 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),(R (R Z6186 u24 24) u74 74),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3424,(R (R Z7340 u24 24) u75 75),Z3424,Z3424⟩⟩,⟨⟨Z967,Z4671,Z967,Z967⟩,⟨(R u103 Z1808 103),(R Z5477 u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2639 60),(R Z6484 u24 24),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3635,Z7609,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R Z7817 u64 64),(R u1 Z92 1)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4861,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z2041,Z5667,Z2041,Z2041⟩,⟨Z2946,(R Z6798 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z330 103),Z4288,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1360,(R Z5254 u120 120),Z1360,Z1360⟩,⟨(R u45 Z2303 45),(R Z5960 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3258,(R (R Z7056 u24 24) u75 75),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4495,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1606,Z5383,Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R (R Z6252 u75 75) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,(R Z7489 u24 24),Z3491,Z3491⟩⟩,⟨⟨Z992,Z4768,Z992,Z992⟩,⟨(R Z1844 u44 44),Z5520,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2705 u61 61),(R (R Z6530 u64 64) u92 92),(R Z2705 u61 61),(R Z2705 u61 61)⟩,⟨Z3679,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4015,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1228,Z4893,Z1228,Z1228⟩,⟨Z2067,Z5712,Z2067,Z2067⟩,⟨(R Z2996 u124 124),(R (R (R Z6828 u24 24) u64 64) u68 68),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4332,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5280,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2328 109),(R Z6012 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,(R Z7115 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4536,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5422,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z6390,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3527,(R Z7514 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R Z1038 u68 68),Z4789,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u109 Z1906 109),Z5542,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2751 62),Z6580,(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨Z3760,(R (R Z7684 u24 24) u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,Z7739,(R u65 Z24 65)⟩,⟨(R (R Z1117 u24 24) u30 30),Z4819,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z1964,Z5598,Z1964,Z1964⟩,⟨(R Z2813 u39 39),Z6664,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u14 Z262 14),Z4193,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1278,Z5212,Z1278,Z1278⟩,⟨Z2170,Z5760,Z2170,Z2170⟩,⟨(R Z3048 u124 124),(R Z6861 u68 68),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u14 Z477 14),Z4401,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1487 93),Z5329,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z6092,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3375,(R (R Z7286 u64 64) u74 74),Z3375,Z3375⟩⟩,⟨⟨Z933,Z4604,Z933,Z933⟩,⟨Z1760,Z5455,Z1760,Z1760⟩,⟨(R u113 Z2603 113),(R Z6454 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3595,(R Z7566 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R Z7775 u64 64),(R u1 Z42 1)⟩,⟨Z1143,Z4842,Z1143,Z1143⟩,⟨(R u103 Z2015 103),Z5638,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6719 u24 24) u68 68),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z4250,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1323,Z5236,Z1323,Z1323⟩,⟨(R u108 Z2269 108),Z5810,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z6974 u24 24),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4452,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R Z1552 u78 78) u126 126),Z5357,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u49 Z2505 49),(R Z6204 u74 74),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,(R (R (R Z7352 u64 64) u75 75) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z971,(R Z4679 u120 120),Z971,Z971⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨(R u60 Z2648 60),(R (R Z6492 u24 24) u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3642,Z7625,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3986,(R Z7842 u64 64),(R u1 Z102 1)⟩,⟨Z1181,Z4867,Z1181,Z1181⟩,⟨Z2045,(R Z5676 u120 120),Z2045,Z2045⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z6806 u24 24) u68 68),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R u103 Z341 103),Z4296,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1370,Z5261,Z1370,Z1370⟩,⟨(R u109 Z2315 109),(R Z5978 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3263,(R Z7065 u75 75),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4510,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),Z5389,(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64)⟩,⟨Z2522,(R Z6274 u75 75),Z2522,Z2522⟩,⟨Z3498,Z7496,Z3498,Z3498⟩⟩,⟨⟨Z999,Z4772,Z999,Z999⟩,⟨(R u108 Z1849 108),Z5525,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2720 113),Z6540,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3713,(R (R Z7651 u24 24) u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4024,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1233,Z5193,Z1233,Z1233⟩,⟨(R u45 Z2084 45),Z5720,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3005 60),(R (R Z6834 u68 68) u92 92),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u80 Z387 80),Z4345,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1414,Z5293,Z1414,Z1414⟩,⟨Z2382,(R Z6024 u68 68),Z2382,Z2382⟩,⟨Z3327,(R Z7151 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z904,Z4550,Z904,Z904⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5427 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6404 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3538,Z7523,Z3538,Z3538⟩⟩,⟨⟨Z1042,(R Z4795 u120 120),Z1042,Z1042⟩,⟨Z1925,(R Z5555 u120 120),Z1925,Z1925⟩,⟨Z2770,Z6596,Z2770,Z2770⟩,⟨Z3764,(R Z7691 u92 92),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R Z7709 u92 92),(R u1 Z5 1)⟩,⟨(R u93 Z1070 93),Z4803,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R Z5573 u120 120),Z1940,Z1940⟩,⟨(R (R Z2784 u120 120) u126 126),Z6612,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z207 1),Z4030,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1244,Z5198,Z1244,Z1244⟩,⟨(R u109 Z2121 109),(R Z5734 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3016,(R Z6845 u68 68),Z3016,Z3016⟩⟩,⟨⟨Z395,Z4352,Z395,Z395⟩,⟨(R u60 Z1422 60),Z5302,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2395 45),(R Z6054 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3337,(R (R Z7203 u24 24) u74 74),Z3337,Z3337⟩⟩,⟨⟨Z921,Z4572,Z921,Z921⟩,⟨Z1735,Z5434,Z1735,Z1735⟩,⟨Z2575,Z6426,Z2575,Z2575⟩,⟨Z3569,Z7542,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,Z7746,(R u65 Z29 65)⟩,⟨Z1125,Z4827,Z1125,Z1125⟩,⟨Z1971,(R Z5604 u120 120),Z1971,Z1971⟩,⟨Z2831,Z6674,Z2831,Z2831⟩⟩,⟨⟨Z270,Z4210,Z270,Z270⟩,⟨(R u93 Z1293 93),(R Z5218 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,(R Z5775 u120 120),Z2189,Z2189⟩,⟨(R u60 Z3056 60),(R Z6876 u68 68),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z529,Z4418,Z529,Z529⟩,⟨(R u93 Z1492 93),Z5335,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2470 80),Z6146,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3399,(R Z7323 u75 75),Z3399,Z3399⟩⟩,⟨⟨Z953,Z4619,Z953,Z953⟩,⟨Z1773,Z5463,Z1773,Z1773⟩,⟨(R u113 Z2614 113),(R Z6464 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3616,(R Z7575 u24 24),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,Z7806,(R u65 Z68 65)⟩,⟨Z1148,Z4850,Z1148,Z1148⟩,⟨(R u103 Z2024 103),Z5653,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2921 113),(R (R Z6766 u68 68) u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z305,Z4270,Z305,Z305⟩,⟨Z1351,Z5242,Z1351,Z1351⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5846,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3211,Z6996,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4476,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1590 93),Z5368,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),(R Z6222 u74 74),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,(R Z7372 u75 75),Z3460,Z3460⟩⟩,⟨⟨Z983,(R Z4694 u120 120),Z983,Z983⟩,⟨Z1828,Z5510,Z1828,Z1828⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6512 u92 92),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,⟨Z3651,(R (R Z7634 u24 24) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R Z7851 u64 64),(R u65 Z130 65)⟩,⟨Z1193,Z4875,Z1193,Z1193⟩,⟨Z2050,Z5697,Z2050,Z2050⟩,⟨(R u62 Z2964 62),(R (R Z6817 u64 64) u68 68),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z347,Z4314,Z347,Z347⟩,⟨(R Z1382 u31 31),Z5268,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2320 109),(R (R Z5988 u68 68) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7094 u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4525,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1646 80),Z5407,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2527 49),(R (R Z6292 u64 64) u75 75),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3506,(R Z7504 u24 24),Z3506,Z3506⟩⟩,⟨⟨(R Z1011 u24 24),Z4778,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u108 Z1858 108),Z5532,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u62 Z2742 62),Z6558,(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3733,(R (R Z7666 u24 24) u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R (R Z7726 u64 64) u92 92),(R u1 Z11 1)⟩,⟨(R u93 Z1083 93),Z4808,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1948 u46 46),(R Z5583 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2789,Z6624,Z2789,Z2789⟩⟩,⟨⟨Z244,(R Z4034 u120 120),Z244,Z244⟩,⟨(R Z1251 u120 120),Z5203,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2136,Z5742,Z2136,Z2136⟩,⟨Z3038,(R Z6850 u68 68),Z3038,Z3038⟩⟩,⟨⟨(R u1 Z414 1),Z4369,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 Z1431 60),Z5315,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6064,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3352,(R (R Z7235 u24 24) u74 74),Z3352,Z3352⟩⟩,⟨⟨Z925,Z4596,Z925,Z925⟩,⟨Z1750,(R Z5439 u120 120),Z1750,Z1750⟩,⟨(R u49 Z2586 49),Z6436,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3581,Z7552,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z7761,Z35⟩,⟨Z1134,Z4832,Z1134,Z1134⟩,⟨Z1975,(R Z5613 u120 120),Z1975,Z1975⟩,⟨Z2841,Z6684,Z2841,Z2841⟩⟩,⟨⟨Z285,Z4220,Z285,Z285⟩,⟨Z1309,Z5224,Z1309,Z1309⟩,⟨(R Z2212 u44 44),Z5796,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6889 u24 24),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z534 u12 12),Z4434,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1496 93),Z5343,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6166 u64 64),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3418,(R (R Z7334 u24 24) u75 75),Z3418,Z3418⟩⟩,⟨⟨Z959,(R Z4659 u120 120),Z959,Z959⟩,⟨(R Z1791 u39 39),Z5474,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2626,(R Z6476 u24 24),Z2626,Z2626⟩,⟨Z3620,(R Z7583 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R Z7811 u64 64),(R u1 Z89 1)⟩,⟨Z1167,(R Z4855 u120 120),Z1167,Z1167⟩,⟨(R u103 Z2028 103),(R Z5659 u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2934 113),(R Z6793 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4278,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5249,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5859 u120 120),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z7029,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z750 u13 13) u31 31),Z4492,(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨(R u93 Z1594 93),Z5377,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),(R Z6244 u75 75),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3465,(R (R Z7387 u64 64) u75 75),Z3465,Z3465⟩⟩,⟨⟨Z988,Z4707,Z988,Z988⟩,⟨Z1837,Z5515,Z1837,Z1837⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6522 u92 92),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,⟨Z3668,(R (R Z7639 u24 24) u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z153,Z4012,Z153,Z153⟩,⟨Z1198,Z4888,Z1198,Z1198⟩,⟨(R u103 Z2058 103),Z5708,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z6821 u24 24) u68 68),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z360,Z4325,Z360,Z360⟩,⟨Z1404,(R Z5273 u120 120),Z1404,Z1404⟩,⟨(R u109 Z2324 109),(R Z6006 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,(R (R Z7107 u24 24) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4533,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u92 92),Z5418,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2531 49),(R Z6358 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3521,(R Z7509 u24 24),Z3521,Z3521⟩⟩,⟨⟨Z1022,Z4784,Z1022,Z1022⟩,⟨(R Z1894 u39 39),Z5537,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u62 Z2748 62),(R Z6568 u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩,⟨Z3756,(R Z7679 u24 24),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,Z7733,(R u65 Z21 65)⟩,⟨Z1105,Z4815,Z1105,Z1105⟩,⟨Z1961,Z5593,Z1961,Z1961⟩,⟨Z2796,Z6656,Z2796,Z2796⟩⟩,⟨⟨(R u14 Z256 14),Z4046,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1255 29),Z5209,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5754,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3044,(R Z6857 u68 68),Z3044,Z3044⟩⟩,⟨⟨(R u14 Z465 14),Z4384,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1484 93),Z5322,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6080,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3359,(R Z7269 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z930,Z4601,Z930,Z930⟩,⟨Z1756,Z5447,Z1756,Z1756⟩,⟨(R u49 Z2590 49),(R Z6448 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3589,(R Z7563 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7771,(R u1 Z39 1)⟩,⟨Z1139,Z4838,Z1139,Z1139⟩,⟨(R u103 Z2009 103),(R Z5621 u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2861 u64 64),Z6704,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z4235,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1317,Z5230,Z1317,Z1317⟩,⟨(R u108 Z2223 108),(R Z5803 u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6959 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4449,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5351,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2493 49),(R (R Z6188 u24 24) u74 74),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3427,(R (R Z7341 u24 24) u75 75),Z3427,Z3427⟩⟩,⟨⟨Z968,Z4675,Z968,Z968⟩,⟨(R u103 Z1809 103),Z5489,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2645 60),(R Z6486 u24 24),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3637,(R Z7611 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3911,Z7835,(R u1 Z99 1)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4862,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z2042,Z5671,Z2042,Z2042⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z6800 u68 68),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R u103 Z333 103),Z4293,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1362,Z5257,Z1362,Z1362⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z5964 u68 68) u74 74),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3259,(R (R Z7057 u75 75) u92 92),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4496,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),Z5384,(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31)⟩,⟨(R u113 Z2518 113),(R Z6256 u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3493,(R Z7490 u92 92),Z3493,Z3493⟩⟩,⟨⟨Z993,Z4769,Z993,Z993⟩,⟨Z1845,Z5521,Z1845,Z1845⟩,⟨(R u113 Z2708 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3691,(R Z7643 u24 24),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4016,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1229,(R Z4894 u120 120),Z1229,Z1229⟩,⟨Z2069,(R Z5713 u120 120),Z2069,Z2069⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z6829 u68 68) u92 92),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4334,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z5281 u120 120),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2357 109),(R Z6016 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3323,(R Z7116 u24 24),Z3323,Z3323⟩⟩,⟨⟨Z883,(R Z4538 u120 120),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5424,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6398 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,(R Z7516 u92 92),Z3528,Z3528⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4790,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5546,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 Z2752 62),Z6582,(R u62 Z2752 62),(R u62 Z2752 62)⟩,⟨Z3761,(R Z7685 u24 24),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R Z7740 u64 64),(R u65 Z25 65)⟩,⟨(R (R Z1119 u24 24) u30 30),Z4820,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1965,Z5599,Z1965,Z1965⟩,⟨(R u103 Z2827 103),Z6666,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z263,Z4194,Z263,Z263⟩,⟨(R u93 Z1281 93),Z5213,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2173 108),Z5769,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3049 u124 124),(R (R Z6862 u64 64) u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u14 Z478 14),Z4403,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1488 93),Z5330,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z6098 u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3382,(R (R Z7292 u64 64) u74 74),Z3382,Z3382⟩⟩,⟨⟨Z934,(R Z4606 u120 120),Z934,Z934⟩,⟨Z1761,Z5457,Z1761,Z1761⟩,⟨(R u113 Z2604 113),(R Z6456 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3596,(R (R Z7567 u24 24) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,Z7785,(R u1 Z43 1)⟩,⟨Z1144,Z4843,Z1144,Z1144⟩,⟨(R u103 Z2016 103),(R Z5639 u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6730 u64 64) u68 68),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4254,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1327,Z5237,Z1327,Z1327⟩,⟨(R u108 Z2270 108),(R Z5813 u120 120),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z6977 u24 24),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R Z4454 u120 120),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1580 93),Z5358,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),(R Z6212 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,(R Z7354 u75 75),Z3454,Z3454⟩⟩,⟨⟨Z972,(R Z4680 u120 120),Z972,Z972⟩,⟨Z1821,(R Z5495 u120 120),Z1821,Z1821⟩,⟨Z2651,(R Z6496 u92 92),Z2651,Z2651⟩,⟨Z3644,(R Z7626 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3987,Z7844,(R u1 Z103 1)⟩,⟨Z1182,Z4869,Z1182,Z1182⟩,⟨Z2046,Z5688,Z2046,Z2046⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z6807 u68 68) u92 92),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4298 u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1374,Z5262,Z1374,Z1374⟩,⟨(R u109 Z2316 109),(R Z5980 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3300,(R Z7066 u75 75),Z3300,Z3300⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4512,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5398,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6276 u75 75),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3500,(R Z7500 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1003,Z4773,Z1003,Z1003⟩,⟨Z1850,Z5526,Z1850,Z1850⟩,⟨Z2731,Z6548,Z2731,Z2731⟩,⟨Z3715,(R Z7654 u24 24),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4025,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1235,Z5194,Z1235,Z1235⟩,⟨(R u45 Z2096 45),(R Z5721 u120 120),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u60 Z3006 60),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 Z388 80),Z4346,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1415,(R Z5294 u120 120),Z1415,Z1415⟩,⟨(R u45 Z2383 45),(R (R Z6026 u64 64) u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3328,(R Z7162 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z905,Z4556,Z905,Z905⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5430,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6406 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,(R Z7530 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u29 Z1044 29),Z4798,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1928,Z5558,Z1928,Z1928⟩,⟨Z2779,(R Z6598 u64 64),Z2779,Z2779⟩,⟨Z3765,(R (R Z7696 u64 64) u92 92),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R (R Z7711 u64 64) u92 92),(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),Z4804,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,Z5576,Z1943,Z1943⟩,⟨(R Z2785 u126 126),Z6616,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z4031,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1248,Z5199,Z1248,Z1248⟩,⟨(R u109 Z2122 109),Z5737,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3017,(R Z6846 u68 68),Z3017,Z3017⟩⟩,⟨⟨(R u80 Z399 80),(R Z4354 u120 120),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1424,(R Z5303 u120 120),Z1424,Z1424⟩,⟨(R u45 Z2398 45),(R Z6056 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3339,(R Z7207 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z922,(R Z4575 u120 120),Z922,Z922⟩,⟨Z1736,Z5436,Z1736,Z1736⟩,⟨(R u49 Z2576 49),Z6428,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3572,Z7543,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R Z7747 u64 64),(R u65 Z30 65)⟩,⟨Z1128,Z4828,Z1128,Z1128⟩,⟨Z1972,Z5607,Z1972,Z1972⟩,⟨(R u103 Z2832 103),Z6676,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z276,Z4215,Z276,Z276⟩,⟨(R u93 Z1299 93),Z5221,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2205,(R Z5779 u120 120),Z2205,Z2205⟩,⟨(R u60 Z3061 60),(R (R Z6877 u64 64) u68 68),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z530,Z4422,Z530,Z530⟩,⟨(R u93 Z1493 93),(R Z5336 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2472 108),Z6148,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3412,(R Z7324 u75 75),Z3412,Z3412⟩⟩,⟨⟨Z954,Z4620,Z954,Z954⟩,⟨(R Z1787 u39 39),Z5464,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2615 113),(R Z6470 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3617,(R Z7576 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R Z7807 u64 64),(R u65 Z71 65)⟩,⟨Z1160,Z4852,Z1160,Z1160⟩,⟨(R u103 Z2025 103),Z5656,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2927 113),(R (R (R Z6767 u24 24) u68 68) u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z308,Z4274,Z308,Z308⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z5243 u120 120),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2279 108),(R Z5849 u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7000 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4479,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),(R Z5369 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),(R Z6224 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R Z7374 u75 75),Z3462,Z3462⟩⟩,⟨⟨Z984,(R Z4695 u120 120),Z984,Z984⟩,⟨Z1830,Z5511,Z1830,Z1830⟩,⟨(R Z2677 u120 120),(R Z6514 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3654,(R (R Z7635 u24 24) u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4002,(R Z7852 u64 64),(R (R Z139 u68 68) u75 75)⟩,⟨Z1195,Z4883,Z1195,Z1195⟩,⟨(R Z2052 u39 39),(R Z5698 u120 120),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u62 Z2965 62),(R (R (R Z6818 u24 24) u68 68) u92 92),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z353,Z4316,Z353,Z353⟩,⟨(R Z1383 u31 31),Z5270,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2321 109),(R Z5992 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7095 u24 24),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4529,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1647,(R Z5408 u120 120),Z1647,Z1647⟩,⟨(R u49 Z2528 49),Z6350,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3510,(R Z7506 u24 24),Z3510,Z3510⟩⟩,⟨⟨(R Z1015 u24 24),Z4779,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u108 Z1861 108),Z5533,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u62 Z2745 62),Z6560,(R u62 Z2745 62),(R u62 Z2745 62)⟩,⟨Z3735,(R Z7675 u24 24),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R (R Z7729 u64 64) u92 92),(R u1 Z18 1)⟩,⟨Z1091,(R Z4809 u120 120),Z1091,Z1091⟩,⟨Z1951,Z5587,Z1951,Z1951⟩,⟨Z2791,(R Z6626 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z247,(R Z4035 u120 120),Z247,Z247⟩,⟨(R Z1252 u120 120),(R Z5204 u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2146,(R Z5743 u120 120),Z2146,Z2146⟩,⟨Z3041,(R Z6853 u68 68),Z3041,Z3041⟩⟩,⟨⟨(R u1 Z415 1),Z4370,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1434 u12 12),Z5316,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2420 109),Z6068,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3353,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3353,Z3353⟩⟩,⟨⟨Z926,Z4597,Z926,Z926⟩,⟨Z1751,Z5442,Z1751,Z1751⟩,⟨(R u49 Z2587 49),Z6440,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3582,(R Z7556 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7762 u64 64),(R u1 Z36 1)⟩,⟨Z1135,Z4833,Z1135,Z1135⟩,⟨Z1976,Z5616,Z1976,Z1976⟩,⟨Z2843,(R Z6686 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z286,Z4228,Z286,Z286⟩,⟨Z1310,Z5226,Z1310,Z1310⟩,⟨(R u108 Z2217 108),Z5797,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6947 u24 24),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z535 u12 12),Z4442,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1497 93),Z5345,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z6168 u64 64),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3420,(R (R Z7335 u24 24) u75 75),Z3420,Z3420⟩⟩,⟨⟨Z960,(R Z4660 u120 120),Z960,Z960⟩,⟨(R u103 Z1796 103),Z5475,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2628,(R Z6478 u24 24),Z2628,Z2628⟩,⟨Z3632,(R (R Z7587 u64 64) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,Z7815,(R u1 Z90 1)⟩,⟨(R (R Z1169 u24 24) u31 31),Z4858,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u103 Z2029 103),Z5662,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2939 113),(R (R Z6794 u24 24) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4280,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1358 u74 74),Z5252,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z5865 u120 120),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3242,(R Z7030 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u80 Z758 80),Z4493,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1595 93),(R Z5378 u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2515 113),(R (R Z6246 u24 24) u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,(R Z7390 u75 75),Z3488,Z3488⟩⟩,⟨⟨Z989,Z4708,Z989,Z989⟩,⟨(R Z1839 u44 44),Z5516,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2682 49),(R Z6524 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3675,(R (R Z7640 u24 24) u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z154,Z4013,Z154,Z154⟩,⟨Z1199,Z4889,Z1199,Z1199⟩,⟨(R u103 Z2060 103),Z5710,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6823 u24 24) u68 68),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z366,Z4326,Z366,Z366⟩,⟨(R (R Z1407 u75 75) u92 92),Z5276,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2325 109),(R Z6008 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,(R Z7110 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4534,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5419,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z6378,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3524,(R Z7510 u24 24),Z3524,Z3524⟩⟩,⟨⟨Z1028,Z4785,Z1028,Z1028⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5538 u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u62 Z2749 62),Z6572,(R u62 Z2749 62),(R u62 Z2749 62)⟩,⟨Z3758,(R Z7680 u24 24),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,Z7735,(R u65 Z22 65)⟩,⟨Z1114,Z4816,Z1114,Z1114⟩,⟨Z1962,(R Z5594 u120 120),Z1962,Z1962⟩,⟨Z2802,Z6658,Z2802,Z2802⟩⟩,⟨⟨(R u14 Z258 14),Z4047,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u29 Z1266 29),Z5210,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u108 Z2164 108),Z5756,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3046 u124 124),(R Z6858 u68 68),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u14 Z466 14),Z4386,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1485 93),Z5327,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2424 109),Z6082,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3372,(R (R Z7271 u64 64) u74 74),Z3372,Z3372⟩⟩,⟨⟨Z931,Z4602,Z931,Z931⟩,⟨Z1757,Z5448,Z1757,Z1757⟩,⟨(R u49 Z2591 49),(R (R Z6450 u24 24) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3591,Z7564,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7773,(R u1 Z40 1)⟩,⟨Z1140,Z4839,Z1140,Z1140⟩,⟨(R u103 Z2010 103),Z5633,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6708 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4238 u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1321,(R Z5231 u120 120),Z1321,Z1321⟩,⟨Z2229,Z5806,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6970 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4450,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5353,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),(R (R Z6192 u74 74) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3428,(R (R (R Z7342 u24 24) u64 64) u75 75),Z3428,Z3428⟩⟩,⟨⟨Z969,Z4676,Z969,Z969⟩,⟨Z1815,(R Z5490 u120 120),Z1815,Z1815⟩,⟨(R u60 Z2646 60),(R Z6488 u24 24),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3639,Z7618,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3923,(R Z7836 u64 64),(R u1 Z100 1)⟩,⟨Z1177,Z4863,Z1177,Z1177⟩,⟨Z2043,Z5674,Z2043,Z2043⟩,⟨(R u60 Z2949 60),(R Z6801 u68 68),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u103 Z335 103),Z4294,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1368,Z5258,Z1368,Z1368⟩,⟨(R u109 Z2313 109),(R (R Z5968 u68 68) u75 75),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3260,(R Z7060 u75 75),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4498 u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),Z5385,(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6260 u75 75),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,Z7493,Z3495,Z3495⟩⟩,⟨⟨Z997,Z4770,Z997,Z997⟩,⟨(R u108 Z1846 108),Z5522,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2714 113),Z6536,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3708,(R Z7646 u24 24),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z164,Z4021,Z164,Z164⟩,⟨Z1230,Z4897,Z1230,Z1230⟩,⟨(R Z2082 u120 120),Z5716,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2999,(R (R Z6831 u68 68) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z381 80),Z4336,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5284,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2360 109),(R Z6020 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3325,(R (R Z7117 u24 24) u64 64),Z3325,Z3325⟩⟩,⟨⟨Z894,(R Z4539 u120 120),Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5425,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6400 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,(R Z7517 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z4792,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5553,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2754 62),Z6584,(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3762,(R (R Z7686 u24 24) u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,Z7742,(R u65 Z26 65)⟩,⟨(R (R Z1121 u24 24) u30 30),Z4821,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z1966,Z5601,Z1966,Z1966⟩,⟨Z2828,Z6668,Z2828,Z2828⟩⟩,⟨⟨(R u14 Z264 14),Z4198,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1286 93),Z5215,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2174 108),(R Z5770 u120 120),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3050 u124 124),(R Z6869 u68 68),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4404,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1489 93),Z5331,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6118,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3385,(R (R Z7308 u24 24) u75 75),Z3385,Z3385⟩⟩,⟨⟨Z936,(R Z4607 u120 120),Z936,Z936⟩,⟨Z1762,Z5458,Z1762,Z1762⟩,⟨(R u113 Z2605 113),(R Z6458 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3613,(R Z7569 u24 24),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R Z7786 u64 64),(R u1 Z44 1)⟩,⟨Z1145,Z4844,Z1145,Z1145⟩,⟨(R u103 Z2019 103),(R Z5643 u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2895 49),(R (R Z6736 u24 24) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z299 u78 78),Z4258,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1329 u30 30),Z5238,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5838,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R Z6979 u24 24),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R Z4456 u120 120),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1581 93),(R Z5359 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),(R Z6214 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,(R Z7362 u75 75),Z3455,Z3455⟩⟩,⟨⟨Z979,Z4690,Z979,Z979⟩,⟨Z1822,(R Z5499 u120 120),Z1822,Z1822⟩,⟨Z2664,(R Z6500 u92 92),Z2664,Z2664⟩,⟨Z3645,(R Z7629 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3990,Z7846,(R u1 Z104 1)⟩,⟨Z1183,Z4870,Z1183,Z1183⟩,⟨Z2047,(R Z5689 u120 120),Z2047,Z2047⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z6809 u68 68),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4300 u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1376,Z5263,Z1376,Z1376⟩,⟨(R u109 Z2317 109),(R (R Z5982 u24 24) u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R Z7067 u64 64) u75 75),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4515,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1640 80),(R Z5399 u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2524 49),(R Z6280 u75 75),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,(R (R Z7501 u24 24) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z1004,Z4774,Z1004,Z1004⟩,⟨(R u108 Z1852 108),Z5527,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2734,Z6550,Z2734,Z2734⟩,⟨Z3716,(R (R Z7659 u24 24) u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4027,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1238,Z5195,Z1238,Z1238⟩,⟨(R u109 Z2110 109),Z5724,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3009 60),(R Z6839 u68 68),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z389,Z4349,Z389,Z389⟩,⟨(R u60 Z1417 60),Z5297,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2385 45),(R (R Z6028 u64 64) u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3331,Z7165,Z3331,Z3331⟩⟩,⟨⟨Z906,Z4563,Z906,Z906⟩,⟨Z1712,Z5431,Z1712,Z1712⟩,⟨(R u113 Z2556 113),(R Z6408 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3559,Z7531,Z3559,Z3559⟩⟩,⟨⟨(R u29 Z1056 29),Z4799,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1934,Z5567,Z1934,Z1934⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6600 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,⟨Z3767,(R (R Z7704 u64 64) u92 92),Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34724 ok34724)
