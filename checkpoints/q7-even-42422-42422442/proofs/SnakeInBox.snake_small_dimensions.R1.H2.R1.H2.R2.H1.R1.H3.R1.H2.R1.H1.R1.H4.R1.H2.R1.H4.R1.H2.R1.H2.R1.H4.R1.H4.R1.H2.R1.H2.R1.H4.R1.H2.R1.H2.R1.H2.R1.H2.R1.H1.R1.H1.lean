import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s27235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94560953065488) (lf 57349) (lf 57349)) (node (lf 11745468587) (lf 954858784151683088) (lf 11745468587) (lf 11745468587)) (node (lf 15906513093) (lf 9298113875234985246772) (lf 15906513093) (lf 15906513093)) (node (lf 1085498367650955440) (lf 90169483231246) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 22541129293831) (lf 954870334661230632) (lf 22541129293831) (lf 22541129293831)) (node (lf 1080969475564863656) (lf 7822194193255813709854) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 65426915254295) (lf 8855401042256591503444) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712106216) (lf 96768029556772) (lf 16712106216) (lf 16712106216))) (node (node (lf 1220629) (lf 1008913530995081268) (lf 1220629) (lf 1220629)) (node (lf 1007677) (lf 8855301938875533361192) (lf 1007677) (lf 1007677)) (node (lf 1892581) (lf 10403102742) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 130853695766584) (lf 3490077) (lf 3490077))) (node (node (lf 319523) (lf 1080980466318344227) (lf 319523) (lf 319523)) (node (lf 680003) (lf 9298239971626505338924) (lf 680003) (lf 680003)) (node (lf 9150666052578913616040) (lf 82472499068936) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3244363) (lf 16375513176) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335431) (lf 117653516083216) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 900819985864507408) (lf 97318390292645) (lf 97318390292645)) (node (lf 13960265870) (lf 7896107283534492270646) (lf 13960265870) (lf 13960265870)) (node (lf 68727329169461) (lf 96766553423886) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1138699) (lf 954857689941966892) (lf 1138699) (lf 1138699)) (node (lf 31339638464533) (lf 8855247890182446678046) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332425) (lf 1135043460572610656) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577847487) (lf 1044925280483475492) (lf 16577847487) (lf 16577847487))) (node (node (lf 30238650327047) (lf 1008913531129298998) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548349) (lf 9298167911833444024360) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 127553751547942) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 129754184122456) (lf 3227943) (lf 3227943))) (node (node (lf 125905692598437) (lf 1135024762163740739) (lf 125905692598437) (lf 125905692598437)) (node (lf 14295801989) (lf 8855256906177794457646) (lf 14295801989) (lf 14295801989)) (node (lf 139104127639725) (lf 96766150770696) (lf 139104127639725) (lf 139104127639725)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 810737553727979550) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 136352864206864) (lf 25841409253391) (lf 25841409253391)) (node (lf 16175079633) (lf 9298239977124063477814) (lf 16175079633) (lf 16175079633)) (node (lf 136905641074869) (lf 936830091722686484) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1171471) (lf 810743601377476654) (lf 1171471) (lf 1171471)) (node (lf 1098977826827436180) (lf 9298059819944828796958) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389402717) (lf 9127813128) (lf 8389402717) (lf 8389402717)) (node (lf 3350935) (lf 108856349229094) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488007) (lf 963877535526600768) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091053) (lf 1116991675177533484) (lf 16980091053) (lf 16980091053)) (node (lf 15369543845) (lf 114359611818040) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 1098992666072973368) (lf 3359031) (lf 3359031))) (node (node (lf 56628003266567) (lf 138555109113923) (lf 56628003266567) (lf 56628003266567)) (node (lf 40136939708425) (lf 8265096203806836424750) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143666995246) (lf 7674737322161552801800) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3260781))) (node (node (node (lf 2617319431) (lf 1080950779504255006) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651726) (lf 138555109113872) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762089264516544363790356) (lf 8855446067257749012544) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775538359) (lf 96767090294806) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9346855575561) (lf 136351119335470) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418967) (lf 8264916056523206393896) (lf 135801968418967) (lf 135801968418967)) (node (lf 12986944728738600517712) (lf 882790748645785614) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375377) (lf 1044949469739221030) (lf 3375377) (lf 3375377))) (node (node (lf 1302559) (lf 963880284506996808) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 8855337969871575646252) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 1062958374113345606) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 1044942872669519940) (lf 3473729) (lf 3473729))) (node (node (lf 10920940896786378440740) (lf 1008898681950502928) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 114912455614661) (lf 8264961099116549947444) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856946281) (lf 96766418796556) (lf 62129856946281) (lf 62129856946281)) (lf 3309943)))) (node (node (node (node (lf 286727) (lf 107214463729680) (lf 286727) (lf 286727)) (node (lf 15772016811) (lf 136351119163408) (lf 15772016811) (lf 15772016811)) (node (lf 15906611397) (lf 8855446060660679245876) (lf 15906611397) (lf 15906611397)) (node (lf 16577896691) (lf 891790796242862094) (lf 16577896691) (lf 16577896691))) (node (node (lf 9740061023700435124228) (lf 1008898686447255592) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7717969971) (lf 9297933719155262193694) (lf 7717969971) (lf 7717969971)) (node (lf 103367511432038389123694614) (lf 9298167936022699835476) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329366109) (lf 1044931881579905060) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5704687637) (lf 1135006073083625524) (lf 5704687637) (lf 5704687637)) (node (lf 11585104751533025017898) (lf 1117002670025539624) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1876131) (lf 882795697320525860) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 891820490170613828) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 136353669611587) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 7379508373079091216430) (lf 1613893) (lf 1613893)) (node (lf 130857723322538) (lf 738665111585325064) (lf 130857723322538) (lf 130857723322538)) (lf 3539285))) (node (node (node (lf 1597579) (lf 123158389325840) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 1080963973643681808) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 7896161326730020814902) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 9530179598) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9597722763) (lf 963864884029186092) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 8264961087021922041886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549291054346960968) (lf 698134917183275016) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1949886) (lf 130852890460196) (lf 1949886) (lf 1949886))) (node (node (lf 10256777031044682629126) (lf 1135007169977540662) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389140541) (lf 7084333445201925619756) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 11812167736) (lf 7852564549) (lf 7852564549)) (node (lf 3457321) (lf 15839133804) (lf 3457321) (lf 3457321))) (node (node (lf 125906229502117) (lf 136354475016227) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687883271) (lf 7822284274044454305838) (lf 56630687883271) (lf 56630687883271)) (node (lf 132507057823917) (lf 882780298319167496) (lf 132507057823917) (lf 132507057823917)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 864780749256523806) (lf 10000343173) (lf 10000343173)) (node (lf 11142112669538808283150) (lf 1080980466318344208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430150867) (lf 8855337980866691924032) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618513108) (lf 891794095985967124) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 25840603750411) (lf 878307492130979886) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339772796967) (lf 1117009266424315934) (lf 31339772796967) (lf 31339772796967)) (node (lf 1024093) (lf 85221546704908) (lf 1024093) (lf 1024093)) (node (lf 3547567) (lf 458790) (lf 3547567) (lf 3547567))) (node (node (lf 10134659209) (lf 1080969474624847936) (lf 10134659209) (lf 10134659209)) (node (lf 4362592303) (lf 1116992774689177644) (lf 4362592303) (lf 4362592303)) (node (lf 7047274535) (lf 135250333057080) (lf 7047274535) (lf 7047274535)) (node (lf 3178809) (lf 720952) (lf 3178809) (lf 3178809))) (node (node (lf 88859811120685952352403462) (lf 810734797835190288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 8265105211006091182126) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194343) (lf 114358336749576) (lf 16175194343) (lf 16175194343)) (lf 3408241))) (node (node (node (lf 2617434119) (lf 1134996726899245086) (lf 2617434119) (lf 2617434119)) (node (lf 132503030849709) (lf 7379454321087469649950) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112149942421) (lf 9298239982621621616704) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775440055) (lf 107762206408726) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1224988445433233416) (lf 864790088797028387) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135252212596886) (lf 8264925063722461151272) (lf 135252212596886) (lf 135252212596886)) (node (lf 1585320401323098192) (lf 10403037198) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522833) (lf 13959299110) (lf 3522833) (lf 3522833))) (node (node (lf 1288081174635470870) (lf 136352864206915) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1441187619047702584) (lf 8265096202707324796972) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282160193960348811304) (lf 13959913552) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3178821) (lf 936857580050448454) (lf 3178821) (lf 3178821))) (node (node (lf 128104447385737) (lf 810742494416699408) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 7822284277342989189172) (lf 114912455614601) (lf 114912455614601)) (node (lf 13577312605488510992464) (lf 1098975075497836556) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109962102112272) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 900818886352863248) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756332327052) (lf 9298239976024551850036) (lf 129756332327052) (lf 129756332327052)) (node (lf 16577880243) (lf 1062927584633077774) (lf 16577880243) (lf 16577880243))) (node (node (lf 9740205152083120300038) (lf 1134999476013858856) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12282388627) (lf 7895990176750040891422) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 8855446079352376918102) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050138345532) (lf 90165859516452) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12147925125) (lf 900827140072210486) (lf 12147925125) (lf 12147925125)) (node (lf 1548443) (lf 8855392010868080934952) (lf 1548443) (lf 1548443)) (node (lf 1990891) (lf 1062939682415673380) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 936857585956028486) (lf 3178789) (lf 3178789))) (node (node (lf 24741763391493) (lf 1135023667417153620) (lf 24741763391493) (lf 24741763391493)) (node (lf 11953940559313576148996) (lf 8855247898978539700270) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727060930605) (lf 74770549096456) (lf 68727060930605) (lf 68727060930605)) (lf 3178841))) (node (node (node (lf 1089541) (lf 16644333584) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 963875879145439248) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192721) (lf 9298113876334496874550) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905641320629) (lf 81367618863124) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1140957195) (lf 1008913530458210348) (lf 1140957195) (lf 1140957195)) (node (lf 134702322573477) (lf 7896071241543333707806) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007711) (lf 96767426232328) (lf 1007711) (lf 1007711)) (node (lf 3195139) (lf 108863462883366) (lf 3195139) (lf 3195139))) (node (node (lf 14429642899) (lf 900825483422752832) (lf 14429642899) (lf 14429642899)) (node (lf 499757) (lf 8264925065921484406828) (lf 499757) (lf 499757)) (node (lf 16443580645) (lf 11812429912) (lf 16443580645) (lf 16443580645)) (node (lf 3375405) (lf 107758045659192) (lf 3375405) (lf 3375405))) (node (node (lf 8412526037914533249156) (lf 1135030262339436640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430052551) (lf 1116998272381616174) (lf 14430052551) (lf 14430052551)) (node (lf 16980484325) (lf 1044909887320424456) (lf 16980484325) (lf 16980484325)) (lf 3195235))) (node (node (node (lf 11074117765) (lf 900827138461597726) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594819598) (lf 1080981565829988368) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134419) (lf 8265096213702441074752) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040562678857908) (lf 90170020102166) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9961448981879698046982) (lf 954858789453594670) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424767508519) (lf 1117010365935960094) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810645) (lf 1062934733606715404) (lf 1810645) (lf 1810645)) (node (lf 3211529) (lf 936857579513495590) (lf 3211529) (lf 3211529))) (node (node (lf 1302683) (lf 1135012667535654947) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 7896071249239915102252) (lf 4228243487) (lf 4228243487)) (node (lf 7986798631) (lf 107762542116932) (lf 7986798631) (lf 7986798631)) (node (lf 3391803) (lf 16375513144) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241189) (lf 1008893184392282128) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 8855446057362144362542) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194287) (lf 130851011411976) (lf 16175194287) (lf 16175194287)) (lf 3506547))) (node (node (node (lf 9597689991) (lf 783718705078321192) (lf 9597689991) (lf 9597689991)) (node (lf 106114751766697) (lf 8855193846986918133790) (lf 106114751766697) (lf 106114751766697)) (node (lf 990909030104334484) (lf 8855392028460266979400) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 1044917583902081046) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 954862087988478004) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813353) (lf 8264952085320225423400) (lf 31339772813353) (lf 31339772813353)) (node (lf 942181) (lf 96766956363796) (lf 942181) (lf 942181)) (node (lf 3293461) (lf 15838576678) (lf 3293461) (lf 3293461))) (node (node (lf 12819095695) (lf 1135017070347386952) (lf 12819095695) (lf 12819095695)) (node (lf 175926223028280) (lf 8265105209906579554348) (lf 175926223028280) (lf 175926223028280)) (node (lf 128108474212521) (lf 1062977065811017832) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293509) (lf 13288276038) (lf 3293509) (lf 3293509))) (node (node (lf 127554691563656) (lf 954857684640038928) (lf 127554691563656) (lf 127554691563656)) (node (lf 128106595131529) (lf 1116998272784269364) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192107185) (lf 114358605185036) (lf 132507192107185) (lf 132507192107185)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 116559171977232) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059428) (lf 1080962874132037648) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14027382927) (lf 8265006136212335362102) (lf 14027382927) (lf 14027382927)) (node (lf 68727329415253) (lf 9529769998) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11342520453) (lf 819749701120606252) (lf 11342520453) (lf 11342520453)) (node (lf 31339638579237) (lf 9297942726354516951070) (lf 31339638579237) (lf 31339638579237)) (node (lf 135254360244374) (lf 9298239994716249522262) (lf 135254360244374) (lf 135254360244374)) (node (lf 139104597409980) (lf 107763145932836) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 954862087049461892) (lf 963870386754863158) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466539) (lf 8855401018067335692328) (lf 1466539) (lf 1466539)) (node (lf 8929278100447367282850) (lf 107762541953062) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 114361021169744) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414891845003001860) (lf 1080981571400237142) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369576645) (lf 7379517380278345973806) (lf 15369576645) (lf 15369576645)) (node (lf 139104396091627) (lf 96766150508552) (lf 139104396091627) (lf 139104396091627)) (lf 3391835))) (node (node (node (lf 4630585349) (lf 138551552344080) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 1135012667535654928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206729) (lf 8855446061760190873654) (lf 15101206729) (lf 15101206729)) (node (lf 139104933028053) (lf 96766955814932) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9887652990688889487364) (lf 1135001672419213347) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134702322458773) (lf 7896107270340352737310) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 936833943771676680) (lf 1728667) (lf 1728667)) (node (lf 3285391) (lf 129754184122406) (lf 3285391) (lf 3285391))) (node (node (lf 12282159239) (lf 954868679756505152) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 6715425585324827770924) (lf 12953559213) (lf 12953559213)) (node (lf 15906676933) (lf 1441947) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 108857557303352) (lf 3408175) (lf 3408175))) (node (node (lf 30239321546759) (lf 136355548889155) (lf 30239321546759) (lf 30239321546759)) (node (lf 1646665) (lf 8855337970971087274030) (lf 1646665) (lf 1646665)) (node (lf 9298240007368016167084) (lf 7305793433487435923464) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3211625))) (node (node (node (lf 13221798021) (lf 963857187447791646) (lf 13221798021) (lf 13221798021)) (node (lf 131404458762415) (lf 136354475016208) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933972254741) (lf 8265105220901695832128) (lf 48933972254741) (lf 48933972254741)) (node (lf 1684411689229664342) (lf 936831191234166806) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 96217938911367) (lf 1008901980485607470) (lf 96217938911367) (lf 96217938911367)) (node (lf 93694038668630720082395158) (lf 9298167906335885885470) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510338079) (lf 738675560569667598) (lf 6510338079) (lf 6510338079)) (node (lf 3244301) (lf 1098987168514752550) (lf 3244301) (lf 3244301))) (node (node (lf 156136825323532) (lf 954873083104755784) (lf 156136825323532) (lf 156136825323532)) (node (lf 1581247) (lf 9298023798844391161900) (lf 1581247) (lf 1581247)) (node (lf 15638257863) (lf 13154607172) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 108864805060676) (lf 3350935) (lf 3350935))) (node (node (lf 31338833158153) (lf 783718697226534928) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333810761) (lf 9298239972726016966702) (lf 57730333810761) (lf 57730333810761)) (node (lf 1958119) (lf 82472767504396) (lf 1958119) (lf 1958119)) (lf 3309941))) (node (node (node (lf 13355835527) (lf 864783498371137576) (lf 13355835527) (lf 13355835527)) (node (lf 864788446912544936) (lf 6641602572536254922782) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1761367) (lf 1117024662405906504) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 891802890870767652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013723795) (lf 963877534721294388) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423445291048) (lf 8855256902879259574312) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 843843) (lf 85222217793558) (lf 843843) (lf 843843)) (node (lf 3375389) (lf 114361021104184) (lf 3375389) (lf 3375389))) (node (node (lf 1843393) (lf 963886881576763476) (lf 1843393) (lf 1843393)) (node (lf 106115624304816) (lf 8855446056262632734764) (lf 106115624304816) (lf 106115624304816)) (node (lf 9150666052579048063176) (lf 16375832692) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260743) (lf 13959364688) (lf 3260743) (lf 3260743))) (node (node (lf 3154485291) (lf 1135001672419213328) (lf 3154485291) (lf 3154485291)) (node (lf 1044945627757707400) (lf 9298059832039456702516) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057856689) (lf 666610812726706190) (lf 132507057856689) (lf 132507057856689)) (lf 98966985793588))))) (node (node (node (node (node (lf 155653) (lf 94568939094032) (lf 155653) (lf 155653)) (node (lf 11611234443) (lf 963865983540641808) (lf 11611234443) (lf 11611234443)) (node (lf 14027366541) (lf 8265105214304626065460) (lf 14027366541) (lf 14027366541)) (node (lf 1990771) (lf 96766553014286) (lf 1990771) (lf 1990771))) (node (node (lf 40133315338247) (lf 963862690173468712) (lf 40133315338247) (lf 40133315338247)) (node (lf 1466419) (lf 7895981169550786134046) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1117010369559838804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1024123) (lf 882802294994272292) (lf 1024123) (lf 1024123))) (node (node (lf 3556941843) (lf 1080971125033140276) (lf 3556941843) (lf 3556941843)) (node (lf 516139) (lf 7822320299542938452008) (lf 516139) (lf 516139)) (node (lf 1925349) (lf 90170355662884) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 134152230699064) (lf 3522845) (lf 3522845))) (node (node (lf 352291) (lf 1080980466318344259) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 1135043457082949676) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 738665108229881864) (lf 7449976939) (lf 7449976939)) (node (lf 3293515) (lf 134156257230956) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597575) (lf 117660831105040) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 954863182198259728) (lf 97318390292621) (lf 97318390292621)) (node (lf 130855843971214) (lf 8265042165009354391606) (lf 130855843971214) (lf 130855843971214)) (node (lf 13724936101522781798484) (lf 9529917454) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1006739467) (lf 954857684640227372) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864357) (lf 1116991674238009374) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549291054346977364) (lf 1135043461646352496) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2015470) (lf 11006574628) (lf 2015470) (lf 2015470))) (node (node (lf 47832447049751) (lf 1080971125167358006) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 9298239969427482083368) (lf 4362575925) (lf 4362575925)) (node (lf 7852630117) (lf 129752774836262) (lf 7852630117) (lf 7852630117)) (node (lf 3260711) (lf 134152230699096) (lf 3260711) (lf 3260711))) (node (node (lf 99517145063557) (lf 1135024766928781398) (lf 99517145063557) (lf 99517145063557)) (node (lf 15369543813) (lf 1116992774823395374) (lf 15369543813) (lf 15369543813)) (node (lf 15906726061) (lf 1044931879700856840) (lf 15906726061) (lf 15906726061)) (lf 3375457))) (node (node (node (lf 4630683653) (lf 810734798842003486) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810471) (lf 1135017065582231568) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839167571) (lf 7822320312737077985344) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461525) (lf 81369766494228) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 17043571204107) (lf 878300895061114926) (lf 17043571204107) (lf 17043571204107)) (node (lf 9002857884217955877012) (lf 7896161313535881281566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794717) (lf 698136016963354636) (lf 794717) (lf 794717)) (node (lf 3416479) (lf 114354578456614) (lf 3416479) (lf 3416479))) (node (node (lf 118209782210711) (lf 1008911880586788928) (lf 118209782210711) (lf 118209782210711)) (node (lf 1135012671898681516) (lf 9297969755648862617644) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7449944167) (lf 10402594872) (lf 7449944167) (lf 7449944167)) (node (lf 3408183) (lf 13959299128) (lf 3408183) (lf 3408183))) (node (node (lf 88858040197222780681601030) (lf 138555109695612) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852103) (lf 8855392014166615818286) (lf 48933703852103) (lf 48933703852103)) (node (lf 1648378493627318318) (lf 891787498916200456) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3342701))) (node (node (node (lf 4764803079) (lf 1080971123556745246) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 6346436652957855711262) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 1117015865775882304) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 1107982275423682582) (lf 16712130791) (lf 16712130791))) (node (node (lf 44531361898509) (lf 1135002771931029550) (lf 44531361898509) (lf 44531361898509)) (node (lf 104465887019158) (lf 7379481348182792060968) (lf 104465887019158) (lf 104465887019158)) (node (lf 1585320401457348696) (lf 936833944174329870) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408145) (lf 1062963868517138470) (lf 3408145) (lf 3408145))) (node (node (lf 34636696838159) (lf 1008916280780783688) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564847) (lf 1117002670293975084) (lf 1564847) (lf 1564847)) (node (lf 62129454243881) (lf 13288824902) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506497) (lf 13154058308) (lf 3506497) (lf 3506497))) (node (node (lf 10920940896786378424328) (lf 1080956277062172688) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128106595147973) (lf 8855256909476329340980) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856946257) (lf 9395552268) (lf 62129856946257) (lf 62129856946257)) (lf 3449251)))) (node (node (node (node (lf 548871) (lf 100059182293008) (lf 548871) (lf 548871)) (node (lf 15771984011) (lf 1135002771930857488) (lf 15771984011) (lf 15771984011)) (node (lf 15906414733) (lf 1117015864970575924) (lf 15906414733) (lf 15906414733)) (node (lf 16443662547) (lf 936826793187655694) (lf 16443662547) (lf 16443662547))) (node (node (lf 9740205138888510980100) (lf 1008898681950724136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282405043) (lf 6641611579735509680158) (lf 12282405043) (lf 12282405043)) (node (lf 135804116164807) (lf 1117024663211212884) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 11812503588) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182981059645083369476) (lf 1135006070465912884) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564861) (lf 9298059825442386935848) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 891802896575283236) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 936856486444400708) (lf 3473695) (lf 3473695))) (node (node (lf 1466531) (lf 136353670520916) (lf 1466531) (lf 1466531)) (node (lf 46734143692805) (lf 7822230230848925761582) (lf 46734143692805) (lf 46734143692805)) (node (lf 1941613) (lf 8560027915313891016712) (lf 1941613) (lf 1941613)) (lf 3359063))) (node (node (node (lf 1335443) (lf 131952334995472) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 136351656099856) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192777) (lf 8265096208204882935862) (lf 62128917192777) (lf 62128917192777)) (node (lf 13724936101521842143284) (lf 127552879132686) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 11476787339) (lf 1008900880973791267) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 9297978755151535980574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778333) (lf 698136016694919176) (lf 778333) (lf 778333)) (node (lf 16510730430) (lf 134151425392676) (lf 16510730430) (lf 16510730430))) (node (node (lf 10256777044238822162438) (lf 1135014320695902262) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 7379481350381815316524) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 107763951951940) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 16376004724) (lf 3162411) (lf 3162411))) (node (node (lf 6641602578041397330052) (lf 136354475565152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664485213765386246) (lf 7896071250339426730030) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16980517101) (lf 891787497708126216) (lf 16980517101) (lf 16980517101)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 864777994370547742) (lf 11074084997) (lf 11074084997)) (node (lf 11142328850567594852390) (lf 136353669611536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309199059) (lf 1117002671636152384) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040563618513076) (lf 108861583835156) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 25840603750407) (lf 900815593925050414) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772796951) (lf 9298113863140357341214) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101305045) (lf 96767426265100) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 891820483057057830) (lf 3383707) (lf 3383707))) (node (node (lf 1237129) (lf 1080971125838446656) (lf 1237129) (lf 1237129)) (node (lf 4362592287) (lf 9297978762848117375020) (lf 4362592287) (lf 4362592287)) (node (lf 7986864231) (lf 1269816) (lf 7986864231) (lf 7986864231)) (node (lf 3211577) (lf 15570108472) (lf 3211577) (lf 3211577))) (node (node (lf 1384489) (lf 900806791724777488) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 8855401021365870575662) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194343) (lf 9127526408) (lf 16175194343) (lf 16175194343)) (lf 3457393))) (node (node (node (lf 4764917767) (lf 1134993975838007326) (lf 4764917767) (lf 4764917767)) (node (lf 106114751783081) (lf 7822176178857304195102) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206597) (lf 1135043458425126976) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775308983) (lf 891795195497594902) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1225023080250851340) (lf 864790095440904244) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135252682399894) (lf 8855220874082240544808) (lf 135252682399894) (lf 135252682399894)) (node (lf 15101305041) (lf 698140415546802196) (lf 15101305041) (lf 15101305041)) (node (lf 3358995) (lf 127550328864806) (lf 3358995) (lf 3358995))) (node (node (lf 1288081174635470862) (lf 136352865214536) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1441187619047702584) (lf 8855392013067104190508) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136905372803301) (lf 127553751547992) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195205) (lf 8560226107782356140102) (lf 3195205) (lf 3195205))) (node (node (lf 128104984289417) (lf 819749693805658128) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147913) (lf 7896071253637961613364) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657386792662171728) (lf 11812306956) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 109955995164688) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 954862082686615568) (lf 59926403964941) (lf 59926403964941)) (node (lf 129757137731724) (lf 7379562420672666271798) (lf 129757137731724) (lf 129757137731724)) (node (lf 16309182643) (lf 1071934784022036494) (lf 16309182643) (lf 16309182643))) (node (node (lf 9740205152083120300036) (lf 783720904101576748) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16308953267) (lf 8264925058224903012382) (lf 16308953267) (lf 16308953267)) (node (lf 135254360342726) (lf 1117015867252277334) (lf 135254360342726) (lf 135254360342726)) (node (lf 114852565098911132447113276) (lf 1044925280483213348) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14295408773) (lf 954863187500105782) (lf 14295408773) (lf 14295408773)) (node (lf 1564851) (lf 1117009267095404584) (lf 1564851) (lf 1564851)) (node (lf 1925283) (lf 11007123492) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 108863463030854) (lf 3195173) (lf 3195173))) (node (node (lf 29139809902597) (lf 1008923975214694486) (lf 29139809902597) (lf 29139809902597)) (node (lf 97926681115941660810297348) (lf 1116991675311751214) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429788193594314408036) (lf 74772696580104) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211609))) (node (node (node (lf 872488965) (lf 16643547152) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 1008911876090232848) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712329) (lf 8265105215404137693238) (lf 1712329) (lf 1712329)) (node (lf 139104664576213) (lf 891794094777745428) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3020005387) (lf 1080971124496269356) (lf 3020005387) (lf 3020005387)) (node (lf 134702322573461) (lf 8265006123018195828766) (lf 134702322573461) (lf 134702322573461)) (node (lf 12765696389844770111562) (lf 85221278416904) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3219847) (lf 114361021104166) (lf 3219847) (lf 3219847))) (node (node (lf 10671546503) (lf 900827140743299136) (lf 10671546503) (lf 10671546503)) (node (lf 8389107757) (lf 8855220876281263800364) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 127555161251944) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 1098986069003108408) (lf 3391789) (lf 3391789))) (node (node (lf 8412526040113556504708) (lf 1135030259721961539) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 9298023799943902789678) (lf 15503794375) (lf 15503794375)) (node (lf 139104127590573) (lf 1062924286098341896) (lf 139104127590573) (lf 139104127590573)) (lf 3309923))) (node (node (node (lf 13221601413) (lf 954852741804097566) (lf 13221601413) (lf 13221601413)) (node (lf 97318524510351) (lf 136353803845648) (lf 97318524510351) (lf 97318524510351)) (node (lf 8929188018558074372242) (lf 8855392024062220468288) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 96767089885206) (lf 2023543) (lf 2023543))) (node (node (lf 96217938911371) (lf 954870335063883822) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508503) (lf 9298122870339612098590) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980353237) (lf 1107970729880502284) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 108857557303334) (lf 3293449) (lf 3293449))) (node (node (lf 1269907) (lf 1135012670153392192) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 8265006130714777223212) (lf 12953575607) (lf 12953575607)) (node (lf 6912794663) (lf 1044942876092203076) (lf 6912794663) (lf 6912794663)) (node (lf 3473723) (lf 7674737355146901635140) (lf 3473723) (lf 3473723))) (node (node (lf 31338833174537) (lf 1080950779503951888) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 1117015864567922734) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958123) (lf 134149546344456) (lf 1958123) (lf 1958123)) (lf 3178869))) (node (node (node (lf 10134560903) (lf 878297596123529256) (lf 10134560903) (lf 10134560903)) (node (lf 132503030833321) (lf 1116985077168144414) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098999269653364884) (lf 8855401035659521736776) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781943) (lf 10067050518) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422740499) (lf 954870335466537012) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558569) (lf 8855247895680004816936) (lf 35737953558569) (lf 35737953558569)) (node (lf 827459) (lf 85222083723284) (lf 827459) (lf 827459)) (node (lf 3162391) (lf 16375513126) (lf 3162391) (lf 3162391))) (node (node (lf 855771350710796430) (lf 963886874261880867) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 175926223011896) (lf 8855401020266358947884) (lf 175926223011896) (lf 175926223011896)) (node (lf 136905372803273) (lf 1071986464089030764) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 129755660517446) (lf 3342661) (lf 3342661))) (node (node (lf 127555161366664) (lf 963864884028997648) (lf 127555161366664) (lf 127555161366664)) (node (lf 128107132035209) (lf 9298023803242437673012) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507192074449) (lf 1044912086343942156) (lf 132507192074449) (lf 132507192074449)) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 116553870237712) (lf 1597573) (lf 1597573)) (node (lf 11068532857727317475340) (lf 136351521865744) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040730767) (lf 8855301946572114755638) (lf 16040730767) (lf 16040730767)) (node (lf 68727329415221) (lf 96766553161742) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13490004101) (lf 864785690750451747) (lf 13490004101) (lf 13490004101)) (node (lf 31339638579221) (lf 7084360459103108497438) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348821) (lf 1135043459901522006) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104597278908) (lf 891802892078989348) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 1237015) (lf 963870381587324982) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 9298122875837170237480) (lf 1466523) (lf 1466523)) (node (lf 1876069) (lf 108862053597222) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 1098992670099800144) (lf 3326245) (lf 3326245))) (node (node (lf 88255274414894044026257412) (lf 136353803845699) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490495621) (lf 7822239238048180518958) (lf 13490495621) (lf 13490495621)) (node (lf 16175177963) (lf 882802293115224072) (lf 16175177963) (lf 16175177963)) (lf 3440987))) (node (node (node (lf 1409392645) (lf 756694358199435294) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 954873077803057168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948553) (lf 1117015865104793654) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028021) (lf 936845489449074708) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11610988683) (lf 1135001675037114412) (lf 11610988683) (lf 11610988683)) (node (lf 846776247694688404) (lf 8265042151815214858270) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14765670554) (lf 1044920334828765192) (lf 14765670554) (lf 14765670554)) (node (lf 3293443) (lf 135251742343206) (lf 3293443) (lf 3293443))) (node (node (lf 14429642887) (lf 954870336271843392) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 7084360466799689891884) (lf 16980123837) (lf 16980123837)) (node (lf 15906676901) (lf 107762541953080) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 1098987168514752568) (lf 3457327) (lf 3457327))) (node (node (lf 56628540153895) (lf 1135039055815114819) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 1117002670428192814) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 7674728314962298044424) (lf 1957999) (lf 1957999)) (lf 3309929))) (node (node (node (lf 1105927) (lf 963877533244899358) (lf 1105927) (lf 1105927)) (node (lf 131403519221903) (lf 1135030259721961488) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327403610133) (lf 8855401031261475225664) (lf 64327403610133) (lf 64327403610133)) (node (lf 1684411689229664310) (lf 96767090032662) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 10671480967) (lf 1008913530592428078) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855654) (lf 1117024659587334174) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376054815) (lf 85221680922638) (lf 6376054815) (lf 6376054815)) (node (lf 3326221) (lf 1107994367903711270) (lf 3326221) (lf 3326221))) (node (node (lf 156136825651220) (lf 954873077803057219) (lf 156136825651220) (lf 156136825651220)) (node (lf 12819292335) (lf 7822320301741961707564) (lf 12819292335) (lf 12819292335)) (node (lf 16577847527) (lf 13154345028) (lf 16577847527) (lf 16577847527)) (node (lf 3375425) (lf 936856480538820676) (lf 3375425) (lf 3375425))) (node (node (lf 57728185999397) (lf 900812289282998288) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852041) (lf 1135043457217167406) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911023) (lf 792723703766220812) (lf 16040911023) (lf 16040911023)) (lf 3342709))) (node (node (node (lf 13355901063) (lf 900812295390167080) (lf 13355901063) (lf 13355901063)) (node (lf 1080961229026328744) (lf 6715389548831227346974) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106587159) (lf 9298239987019668127816) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712122612) (lf 936838887815561252) (lf 16712122612) (lf 16712122612))) (node (node (lf 14161207443) (lf 1008905279020367907) (lf 14161207443) (lf 14161207443)) (node (lf 1405158271937314856) (lf 9297978760649094119464) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 942187) (lf 96767426347030) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 11811881016) (lf 3391773) (lf 3391773))) (node (node (lf 15033958558) (lf 1008922875703066708) (lf 15033958558) (lf 15033958558)) (node (lf 565315) (lf 1117015864433705004) (lf 565315) (lf 565315)) (node (lf 9150666052579048063144) (lf 76974940848136) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342663) (lf 134154378182736) (lf 3342663) (lf 3342663))) (node (node (lf 3154468875) (lf 810743593928343568) (lf 3154468875) (lf 3154468875)) (node (lf 1044949476249747592) (lf 7896161325630509187124) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789224625) (lf 675618011981463566) (lf 132506789224625) (lf 132506789224625)) (lf 116559171977283))))) (node (node (node (node (node (lf 548869) (lf 95668450738192) (lf 548869) (lf 548869)) (node (lf 15772000427) (lf 1008901980485435408) (lf 15772000427) (lf 15772000427)) (node (lf 15906611409) (lf 8855401024664405458996) (lf 15906611409) (lf 15906611409)) (node (lf 7852679251) (lf 78069083979790) (lf 7852679251) (lf 7852679251))) (node (node (lf 40133315338245) (lf 963877533915988008) (lf 40133315338245) (lf 40133315338245)) (node (lf 3691421747) (lf 8264916051025648255006) (lf 3691421747) (lf 3691421747)) (node (lf 103366625961301253300994070) (lf 9298122900026426048596) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1007731) (lf 891809494249029668) (lf 1007731) (lf 1007731))) (node (node (lf 5704425491) (lf 136351522775092) (lf 5704425491) (lf 5704425491)) (node (lf 1007679) (lf 7896107275837910876200) (lf 1007679) (lf 1007679)) (node (lf 1990885) (lf 96768030367780) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 135251742343224) (lf 3359007) (lf 3359007))) (node (node (lf 417827) (lf 1080980471888609364) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 6715425586424339398702) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 792723703497785352) (lf 7315742763) (lf 7315742763)) (node (lf 3391829) (lf 135255768875116) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 123156241842192) (lf 1204363) (lf 1204363)) (node (lf 130304007577771) (lf 963870381587218448) (lf 130304007577771) (lf 130304007577771)) (node (lf 15973613710) (lf 8855337975369133785142) (lf 15973613710) (lf 15973613710)) (node (lf 13724936101522781798452) (lf 7674728318260832927758) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 2885787659) (lf 954870334929666092) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864341) (lf 9297969747952281223198) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549287205854937160) (lf 85222084272148) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16510730430) (lf 127554355527716) (lf 16510730430) (lf 16510730430))) (node (node (lf 47832446984199) (lf 136351656992822) (lf 47832446984199) (lf 47832446984199)) (node (lf 4362575917) (lf 6641611587432091074604) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 1269798) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 1441880) (lf 3309863) (lf 3309863))) (node (node (lf 125906229469349) (lf 1080987066810892384) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 9297978763947629002798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104396091621) (lf 1098975075229401096) (lf 139104396091621) (lf 139104396091621)) (lf 3408225))) (node (node (node (lf 4630814725) (lf 878300893987373086) (lf 4630814725) (lf 4630814725)) (node (lf 34637770711055) (lf 963886874261880848) (lf 34637770711055) (lf 34637770711055)) (node (lf 7718232147) (lf 7896107289032050409536) (lf 7718232147) (lf 7718232147)) (node (lf 139104664461493) (lf 1044916484390191124) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 25839664226311) (lf 878301994572759086) (lf 25839664226311) (lf 25839664226311)) (node (lf 1098981675319459988) (lf 8265096195010743402526) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8389369941) (lf 698139315498287116) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 127550328602662) (lf 3482023) (lf 3482023))) (node (node (lf 7896026205551422750854) (lf 1008911876090257472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 7084369473998944649260) (lf 1564735) (lf 1564735)) (node (lf 7986815079) (lf 127553751547960) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 127550328864824) (lf 3424567) (lf 3424567))) (node (node (lf 88859811084653856798556166) (lf 774706000279355408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 1117009267498057774) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194347) (lf 108860778528776) (lf 16175194347) (lf 16175194347)) (lf 3162479))) (node (node (node (lf 1543626759) (lf 136350045593630) (lf 1543626759) (lf 1543626759)) (node (lf 97318524526761) (lf 6420223629252828135454) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762974726246480931749908) (lf 9298167925027583557696) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130775) (lf 11812388886) (lf 16712130775) (lf 16712130775))) (node (node (lf 44531361898505) (lf 1135014320159031342) (lf 44531361898505) (lf 44531361898505)) (node (lf 135252682399922) (lf 7822203205952626606120) (lf 135252682399922) (lf 135252682399922)) (node (lf 1585320401457348688) (lf 85221681332238) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457297) (lf 1071971067906097190) (lf 3457297) (lf 3457297))) (node (node (lf 52228882882575) (lf 1080973872671359048) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564831) (lf 9298059827641410191404) (lf 1564831) (lf 1564831)) (node (lf 62129453998121) (lf 13288562758) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 129755526299716) (lf 3522881) (lf 3522881))) (node (node (lf 97318121808009) (lf 136350716461072) (lf 97318121808009) (lf 97318121808009)) (node (lf 110514274869385) (lf 9297978767246163886132) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856913489) (lf 96766418944012) (lf 62129856913489) (lf 62129856913489)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 100066497314832) (lf 155659) (lf 155659)) (node (lf 8633859947400709554314) (lf 819754091852234768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129757137731780) (lf 9298167918430513791028) (lf 129757137731780) (lf 129757137731780)) (node (lf 16443662515) (lf 78071231463438) (lf 16443662515) (lf 16443662515))) (node (node (lf 79791760605864921497911300) (lf 1008913530189774888) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12148170899) (lf 7084333437505344225310) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 9298239993616737894484) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347516) (lf 882795691481956388) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12147925139) (lf 1135014320561684532) (lf 12147925139) (lf 12147925139)) (node (lf 1548467) (lf 7896161319033439420456) (lf 1548467) (lf 1548467)) (node (lf 1892547) (lf 90170356072484) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 107763951403076) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 1135023665269669972) (lf 1351717) (lf 1351717)) (node (lf 11953940565910847266882) (lf 7896017207143898185774) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 68727060930667) (lf 90169080578056) (lf 68727060930667) (lf 68727060930667)) (lf 3408215))) (node (node (node (lf 1597587) (lf 131954482479120) (lf 1597587) (lf 1597587)) (node (lf 103915728511117) (lf 1135007169977434128) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750363153) (lf 8855392018564662329398) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028083) (lf 738671706507608084) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 765696608578928779) (lf 1008900885470511148) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 93091568025196665124454420) (lf 7379562407478526738462) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1007709) (lf 738675560167014408) (lf 1007709) (lf 1007709)) (node (lf 3162371) (lf 11811618854) (lf 3162371) (lf 3162371))) (node (node (lf 10671546515) (lf 900825483422728227) (lf 10671546515) (lf 10671546515)) (node (lf 499765) (lf 7822203208151649861676) (lf 499765) (lf 499765)) (node (lf 6778560549) (lf 108863463579718) (lf 6778560549) (lf 6778560549)) (node (lf 3244331) (lf 16510222454) (lf 3244331) (lf 3244331))) (node (node (lf 8412526040113757855906) (lf 136354475016259) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736542807803314182) (lf 8265006131814288850990) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 139104396091565) (lf 936823494652919816) (lf 139104396091565) (lf 139104396091565)) (lf 3539297))) (node (node (node (lf 13221568645) (lf 900809546275553310) (lf 13221568645) (lf 13221568645)) (node (lf 11142328842320922066958) (lf 1135023662652096528) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14295916691) (lf 9298059838636526469184) (lf 14295916691) (lf 14295916691)) (node (lf 9298276040563618382004) (lf 9932832788) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 81604190059559036492267526) (lf 900827139535339566) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34638441930791) (lf 8265105202209998159902) (lf 34638441930791) (lf 34638441930791)) (node (lf 1843421) (lf 85221546852364) (lf 1843421) (lf 1843421)) (node (lf 3490055) (lf 936856480001851430) (lf 3490055) (lf 3490055))) (node (node (lf 1220745) (lf 136352328081472) (lf 1220745) (lf 1220745)) (node (lf 4228309039) (lf 7379562415175108132908) (lf 4228309039) (lf 4228309039)) (node (lf 7449927719) (lf 1007672) (lf 7449927719) (lf 7449927719)) (node (lf 3277113) (lf 15838576696) (lf 3277113) (lf 3277113))) (node (node (lf 31338833174565) (lf 954849988058529808) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 1117010367009701934) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974511) (lf 127552476479496) (lf 1974511) (lf 1974511)) (lf 3482023))) (node (node (node (lf 4765048839) (lf 1135014319085289502) (lf 4765048839) (lf 4765048839)) (node (lf 132503030849705) (lf 7895963155152276619294) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510330671253) (lf 7896161336625625464904) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 108861718052886) (lf 16577880279) (lf 16577880279))) (node (node (lf 1225023080250851336) (lf 900818892459933748) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1107989974220161174) (lf 1116988376374165544) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101296848) (lf 738675560972320788) (lf 15101296848) (lf 15101296848)) (node (lf 3195157) (lf 720934) (lf 3195157) (lf 3195157))) (node (node (lf 10671546511) (lf 1135017068199903304) (lf 10671546511) (lf 10671546511)) (node (lf 1441187619047702584) (lf 1117009267363840044) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136904835899593) (lf 129752774836312) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227973) (lf 114362497499206) (lf 3227973) (lf 3227973))) (node (node (lf 96768365985928) (lf 864785690750451728) (lf 96768365985928) (lf 96768365985928)) (node (lf 128107132035269) (lf 8265006135112823734324) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657386792662138960) (lf 9395699724) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 109964249595920) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 963869282075574288) (lf 59926403915789) (lf 59926403915789)) (node (lf 129757137633420) (lf 7822284278442500816950) (lf 129757137633420) (lf 129757137633420)) (node (lf 1108019665060905138) (lf 1098956382188912654) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 11342520455) (lf 878297596391964716) (lf 11342520455) (lf 11342520455)) (node (lf 8929043885775664726162) (lf 8855220868584682405918) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211594469526) (lf 9298167937122211463254) (lf 118211594469526) (lf 118211594469526)) (node (lf 139104664527037) (lf 1098968476816965668) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14295670933) (lf 954863182198366262) (lf 14295670933) (lf 14295670933)) (node (lf 1564843) (lf 9298113868637915480104) (lf 1564843) (lf 1564843)) (node (lf 1990851) (lf 11812429862) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 1098987172541661254) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414894044227608610) (lf 1008923977362178134) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940565910645915652) (lf 9297969756748374245422) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429734148749317144620) (lf 1044909887320277000) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3277145))) (node (node (node (lf 1409359877) (lf 138549404860432) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 1080969471201902608) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1843409) (lf 8855401025763917086774) (lf 1843409) (lf 1843409)) (node (lf 139104664576181) (lf 936830091722539028) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140957189) (lf 136350985904172) (lf 1140957189) (lf 1140957189)) (node (lf 103915996881045) (lf 1116998271307874334) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810643) (lf 74775045537800) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 11811880998) (lf 3227907) (lf 3227907))) (node (node (lf 12282224791) (lf 954868679756480547) (lf 12282224791) (lf 12282224791)) (node (lf 1024061) (lf 1116988376642601004) (lf 1024061) (lf 1024061)) (node (lf 15638241445) (lf 129754184507500) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 13153894456) (lf 3457325) (lf 3457325))) (node (node (lf 30239724216359) (lf 1135030264486920288) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430036103) (lf 7822320302841473335342) (lf 14430036103) (lf 14430036103)) (node (lf 15906676909) (lf 1098953083654176776) (lf 15906676909) (lf 15906676909)) (lf 3342691))) (node (node (node (lf 11074183301) (lf 954849988058832926) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221931) (lf 1135024762163740688) (lf 131403519221931) (lf 131403519221931)) (node (lf 1744981) (lf 1117009268706017344) (lf 1744981) (lf 1744981)) (node (lf 65428660084791) (lf 882787994900414486) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10671480971) (lf 963865983540813870) (lf 10671480971) (lf 10671480971)) (node (lf 30239992635415) (lf 8855446048566051340318) (lf 30239992635415) (lf 30239992635415)) (node (lf 2072797) (lf 10403020812) (lf 2072797) (lf 2072797)) (node (lf 3326217) (lf 1062958370958917670) (lf 3326217) (lf 3326217))) (node (node (lf 1269899) (lf 1135012667535679552) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 8855301941074556616748) (lf 12953575599) (lf 12953575599)) (node (lf 16040927463) (lf 1062957274601717828) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 891820484265033796) (lf 3506491) (lf 3506491))) (node (node (lf 57728185999399) (lf 136350045290512) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745221) (lf 9298167915131978907694) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943791) (lf 792711609138135052) (lf 16040943791) (lf 16040943791)) (lf 3195253))) (node (node (node (lf 13355786375) (lf 810740302842593320) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607917) (lf 9297915704756752678942) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098995421161226388) (lf 9298122893429356281928) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577650871) (lf 96768029409316) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570224147) (lf 963869287243235380) (lf 5570224147) (lf 5570224147)) (node (lf 35737953542185) (lf 7379517376979811090472) (lf 35737953542185) (lf 35737953542185)) (node (lf 827427) (lf 1062934734143586324) (lf 827427) (lf 827427)) (node (lf 3277079) (lf 107763951239224) (lf 3277079) (lf 3277079))) (node (node (lf 1581215) (lf 963886879429279828) (lf 1581215) (lf 1581215)) (node (lf 12953575601) (lf 1117010366875484204) (lf 12953575601) (lf 12953575601)) (node (lf 136905372803241) (lf 1099008061853302892) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 134153707094086) (lf 3162439) (lf 3162439))) (node (node (lf 1044931881915941000) (lf 1008900880973791248) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1044949476249747652) (lf 8265042163909842763828) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507192074417) (lf 9395961868) (lf 132507192074417) (lf 132507192074417)) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 116561319460880) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059404) (lf 1135006070465789968) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040648847) (lf 9298023804341949300790) (lf 16040648847) (lf 16040648847)) (node (lf 68727329300565) (lf 882802293517877262) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13490266249) (lf 864785697394393132) (lf 13490266249) (lf 13490266249)) (node (lf 29140480991253) (lf 7822230222052832739358) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106603593) (lf 1117024664016519264) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104060407996) (lf 108862657576996) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 30238650327059) (lf 963877534855512118) (lf 30238650327059) (lf 30238650327059)) (node (lf 1400987) (lf 8855446054063609479208) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 114359611818022) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 13960085584) (lf 3162407) (lf 3162407))) (node (node (lf 99517413531813) (lf 136353804738646) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377215173) (lf 7896026214343152943150) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507057873069) (lf 891809492369981448) (lf 132507057873069) (lf 132507057873069)) (lf 3490139))) (node (node (node (lf 2483134469) (lf 774708756708950046) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 963880277192015888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206729) (lf 9298167919530025418806) (lf 15101206729) (lf 15101206729)) (node (lf 136905641205973) (lf 1098975076034707476) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11610988677) (lf 1135001672419401772) (lf 11610988677) (lf 11610988677)) (node (lf 1098981675319574692) (lf 8855337962174994251806) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810525) (lf 1062934733338279944) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 1441830) (lf 3318163) (lf 3318163))) (node (node (lf 14429905047) (lf 963875884313002048) (lf 14429905047) (lf 14429905047)) (node (lf 12685058221) (lf 8264952087519248678956) (lf 12685058221) (lf 12685058221)) (node (lf 16443547845) (lf 108862053597240) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 13288128568) (lf 3391797) (lf 3391797))) (node (node (lf 30239724199943) (lf 1135039060579942512) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964805) (lf 9298059828740921819182) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929839) (lf 882780299661443080) (lf 62129856929839) (lf 62129856929839)) (lf 3178861))) (node (node (node (lf 1006706695) (lf 1008895937332641822) (lf 1006706695) (lf 1006706695)) (node (lf 855780697969082510) (lf 136355548889104) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 64327135043605) (lf 1117010368217661504) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 891809493309505558) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745353871) (lf 1080971124630487086) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855638) (lf 9298239963929923944478) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 96767426281486) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 13288128550) (lf 3162383) (lf 3162383))) (node (node (lf 156136825651212) (lf 954873085252239432) (lf 156136825651212) (lf 156136825651212)) (node (lf 12819292319) (lf 7896107278036934131756) (lf 12819292319) (lf 12819292319)) (node (lf 16040911047) (lf 108862053744710) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 8560226106682844512324) (lf 3408193) (lf 3408193))) (node (node (lf 57727112224777) (lf 954855485616750608) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 7379517383576880857140) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958063) (lf 738667308461096972) (lf 1958063) (lf 1958063)) (lf 3211639))) (node (node (node (lf 891795199122014343) (lf 954855490918711336) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 1080969475564880044) (lf 7084324430306089467934) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 65426915254343) (lf 1135043458961997896) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905708437736) (lf 1044925280483065892) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14161436819) (lf 1008905283517022260) (lf 14161436819) (lf 14161436819)) (node (lf 516157) (lf 7379562412976084877352) (lf 516157) (lf 516157)) (node (lf 942147) (lf 85222217941014) (lf 942147) (lf 942147)) (node (lf 3440925) (lf 127555160834104) (lf 3440925) (lf 3440925))) (node (node (lf 1335331) (lf 1008922871206674499) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 9298167914032467279916) (lf 581699) (lf 581699)) (node (lf 8855486620552901755048) (lf 639585917635510280) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457353) (lf 1062977062656868440) (lf 3457353) (lf 3457353))) (node (node (lf 7181033515) (lf 819750793317302288) (lf 7181033515) (lf 7181033515)) (node (lf 1486246156182241290) (lf 8265096207105371308084) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1085498367919587536) (lf 792716007318929422) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 89620801110032))))) (node (node (node (node (node (lf 155655) (lf 98966985670672) (lf 155655) (lf 155655)) (node (lf 11745452171) (lf 1080959575597105168) (lf 11745452171) (lf 11745452171)) (node (lf 14832771213) (lf 9298122882434240004148) (lf 14832771213) (lf 14832771213)) (node (lf 111830139851395719213236274) (lf 882783596853903374) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 40134926016521) (lf 1008898681950502947) (lf 40134926016521) (lf 40134926016521)) (node (lf 3691405331) (lf 1116987276191432734) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151126) (lf 1117015867118059604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 96768029818916) (lf 2072701) (lf 2072701))) (node (node (lf 3556941829) (lf 136351521988660) (lf 3556941829) (lf 3556941829)) (node (lf 417835) (lf 8855337967672552390696) (lf 417835) (lf 417835)) (node (lf 1876163) (lf 90170355810340) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 1441848) (lf 3408159) (lf 3408159))) (node (node (lf 1351843) (lf 136353670258772) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 7084360467899201519662) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 738665109437841416) (lf 16040960235) (lf 16040960235)) (lf 3424597))) (node (node (node (lf 1335435) (lf 123151745310736) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 1008906378532012048) (lf 103915728511141) (lf 103915728511141)) (node (lf 15973531790) (lf 9298059833138968330294) (lf 15973531790) (lf 15973531790)) (node (lf 13724936101522781667380) (lf 108861181181966) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 2885804043) (lf 963864889196724268) (lf 2885804043) (lf 2885804043)) (node (lf 64324987297813) (lf 7896026205547059920926) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549291054346977352) (lf 129752774959212) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2015422) (lf 129753378816036) (lf 2015422) (lf 2015422))) (node (node (lf 10256632915856606773254) (lf 1135007172595253302) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 532541) (lf 6715398563727063498796) (lf 532541) (lf 532541)) (node (lf 7315693605) (lf 11812429880) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 15570698344) (lf 3326247) (lf 3326247))) (node (node (lf 99517413499013) (lf 1080987068958376032) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 7379562416274619760686) (lf 1630279) (lf 1630279)) (node (lf 16175177957) (lf 11812274184) (lf 16175177957) (lf 16175177957)) (lf 3473761))) (node (node (node (lf 9463472261) (lf 819741998096760862) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 1008922871206674448) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839151123) (lf 8265042170506912530496) (lf 5839151123) (lf 5839151123)) (node (lf 139104664330421) (lf 9932570644) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 25840603766799) (lf 864786796906020910) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 8855392005370522796062) (lf 1499191) (lf 1499191)) (node (lf 761941) (lf 738675560435449868) (lf 761941) (lf 761941)) (node (lf 3514795) (lf 134148203675686) (lf 3514795) (lf 3514795))) (node (node (lf 1237141) (lf 1008913531800387648) (lf 1237141) (lf 1237141)) (node (lf 4362592311) (lf 8264961094718503436332) (lf 4362592311) (lf 4362592311)) (node (lf 7047274567) (lf 129752774836280) (lf 7047274567) (lf 7047274567)) (node (lf 3473719) (lf 134148203937848) (lf 3473719) (lf 3473719))) (node (node (lf 88859811120682653817520134) (lf 783713199668314128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 9298113871936450363438) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194347) (lf 936823495189987336) (lf 16175194347) (lf 16175194347)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 136352529367070) (lf 2617368583) (lf 2617368583)) (node (lf 106114751783085) (lf 7084306415907579953182) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704470319301) (lf 1117024661869035584) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130743) (lf 10066788374) (lf 16712130743) (lf 16712130743))) (node (node (lf 44531361882121) (lf 819754099167117364) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161174) (lf 7895990182247599030312) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1585320401457315920) (lf 1062934733740933134) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490065) (lf 1098992666072973350) (lf 3490065) (lf 3490065))) (node (node (lf 1288063580368977934) (lf 1080973874818842696) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1581121) (lf 7896161321232462676012) (lf 1581121) (lf 1581121)) (node (lf 13282128667113555558440) (lf 1062963871671484496) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3547567) (lf 134153572876356) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289445) (lf 783720896249823248) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035271) (lf 7379562419573154644020) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722695761) (lf 96766419206156) (lf 62129722695761) (lf 62129722695761)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 105564055535632) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 864790088797028368) (lf 1417261) (lf 1417261)) (node (lf 120960239304844) (lf 1117024661063729204) (lf 120960239304844) (lf 120960239304844)) (node (lf 16577880275) (lf 1044913185855160334) (lf 16577880275) (lf 16577880275))) (node (node (lf 9740205152082650513412) (lf 1080956280485314600) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308936883) (lf 7379481342685233922078) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164759) (lf 1135043459767304276) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020088513050675216444) (lf 891802890870915108) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14295408787) (lf 864791194952532022) (lf 14295408787) (lf 14295408787)) (node (lf 1548459) (lf 8265096200508301541416) (lf 1548459) (lf 1548459)) (node (lf 1892515) (lf 1044925283906158628) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 13154779204) (lf 3522847) (lf 3522847))) (node (node (lf 29140078370853) (lf 1135023662652096579) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953868501719538221060) (lf 8264952088618760306734) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68727060930661) (lf 96766150361096) (lf 68727060930661) (lf 68727060930661)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 16643285008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812916909) (lf 954868679756480528) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843385361) (lf 1117009268034928694) (lf 62127843385361) (lf 62127843385361)) (node (lf 136905641320661) (lf 90169885884436) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1155085) (lf 1008900880973979692) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 7822284265248361283614) (lf 99517816152213) (lf 99517816152213)) (node (lf 778323) (lf 85221278269448) (lf 778323) (lf 778323)) (node (lf 3187075) (lf 107763951239206) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 900825489529700416) (lf 12282159251) (lf 12282159251)) (node (lf 8389107765) (lf 7895990184446622285868) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 114361021718608) (lf 15906709733) (lf 15906709733)) (node (lf 3326251) (lf 936856480001851448) (lf 3326251) (lf 3326251))) (node (node (lf 8412490009117514285188) (lf 136354475827296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 8855301942174068244526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177901) (lf 74772696727560) (lf 16175177901) (lf 16175177901)) (lf 3162467))) (node (node (node (lf 10000375941) (lf 900806791725080606) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 1008923970718318608) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309215443) (lf 7896161332227578953792) (lf 16309215443) (lf 16309215443)) (node (lf 9298262528114529304756) (lf 134150351650836) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9961448974183116652550) (lf 954858784151683107) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772698647) (lf 8855401012569777553438) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980386013) (lf 936833944040112140) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 13153894438) (lf 3178761) (lf 3178761))) (node (node (lf 10067542152) (lf 136352327295040) (lf 10067542152) (lf 10067542152)) (node (lf 4228309023) (lf 7822284272944942678060) (lf 4228309023) (lf 4228309023)) (node (lf 7986798663) (lf 891820488761327684) (lf 7986798663) (lf 7986798663)) (node (lf 3359035) (lf 15972810808) (lf 3359035) (lf 3359035))) (node (node (lf 22542605918217) (lf 963857187447488528) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852101) (lf 9298122879135705120814) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194287) (lf 129751499767816) (lf 16175194287) (lf 16175194287)) (lf 3424627))) (node (node (node (lf 79187223900077411688054791) (lf 774711505823563816) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 132504104607919) (lf 8264898036627138740254) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098999269653364932) (lf 8265096218100487585864) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880247) (lf 114359276273686) (lf 16577880247) (lf 16577880247))) (node (node (lf 1225023080250834952) (lf 900827139937992756) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 35737953558581) (lf 7379508369780556333096) (lf 35737953558581) (lf 35737953558581)) (node (lf 843877) (lf 85222083575828) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 15570108454) (lf 3277077) (lf 3277077))) (node (node (lf 12819095703) (lf 1135017065582231619) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028284) (lf 9298113870836938735660) (lf 175926223028284) (lf 175926223028284)) (node (lf 136904835899561) (lf 1269848) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260741) (lf 1044943972181147718) (lf 3260741) (lf 3260741))) (node (node (lf 127555161366692) (lf 900814488306286608) (lf 127555161366692) (lf 127555161366692)) (node (lf 114912455598217) (lf 8855301945472603127860) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192107241) (lf 108861046964236) (lf 132507192107241) (lf 132507192107241)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 116553869975568) (lf 1204357) (lf 1204357)) (node (lf 11068316684945203691532) (lf 1008905279020367888) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040730823) (lf 7896071254737473241142) (lf 16040730823) (lf 16040730823)) (node (lf 2007157) (lf 1107963581577871374) (lf 2007157) (lf 2007157))) (node (node (lf 13490004103) (lf 810742501865848876) (lf 13490004103) (lf 13490004103)) (node (lf 1482805) (lf 1116988375703076894) (lf 1482805) (lf 1482805)) (node (lf 135254360342678) (lf 1117024663345430614) (lf 135254360342678) (lf 135254360342678)) (node (lf 139104597410012) (lf 11006312484) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 117110136283269) (lf 954870335600754742) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564827) (lf 8265105207707556298792) (lf 1564827) (lf 1564827)) (node (lf 1990819) (lf 10402332710) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 13288996934) (lf 3260709) (lf 3260709))) (node (node (lf 88255274378863047984037892) (lf 1080981565829988419) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295834821) (lf 7084369475098456277038) (lf 14295834821) (lf 14295834821)) (node (lf 13429788191944845590572) (lf 9127116808) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359067))) (node (node (node (lf 2483101701) (lf 138546787147792) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 136352327270416) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1974481) (lf 9298122883533751631926) (lf 1974481) (lf 1974481)) (node (lf 139104933028069) (lf 9932423188) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3020038157) (lf 136350985117740) (lf 3020038157) (lf 3020038157)) (node (lf 134702859460773) (lf 7822320294045380313118) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810587) (lf 882790748243132424) (lf 1810587) (lf 1810587)) (node (lf 3260675) (lf 127555160834086) (lf 3260675) (lf 3260675))) (node (node (lf 14429708439) (lf 954868685058244672) (lf 14429708439) (lf 14429708439)) (node (lf 12953559221) (lf 9297942734051098345516) (lf 12953559221) (lf 12953559221)) (node (lf 16443613413) (lf 130853696135278) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 936857579513495608) (lf 3359023) (lf 3359023))) (node (node (lf 56628003282983) (lf 136355549306992) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 8265042160611307880494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484269) (lf 9127264264) (lf 16980484269) (lf 16980484269)) (lf 3178857))) (node (node (node (lf 13221666949) (lf 954870333990141982) (lf 13221666949) (lf 13221666949)) (node (lf 105015240155279) (lf 1080987063388209168) (lf 105015240155279) (lf 105015240155279)) (node (lf 64327403610181) (lf 9298113881832055013440) (lf 64327403610181) (lf 64327403610181)) (node (lf 65427854778423) (lf 891795194289373206) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 11745222795) (lf 1008901984982138926) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 1117015863494180894) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338135) (lf 698139315632504846) (lf 6510338135) (lf 6510338135)) (node (lf 3178765) (lf 1071965570347876390) (lf 3178765) (lf 3178765))) (node (node (lf 156134677839884) (lf 1135014321366990912) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953575583) (lf 1116998272247398444) (lf 12953575583) (lf 12953575583)) (node (lf 16577798375) (lf 1107993268728021060) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 8560181070686570725444) (lf 3522875) (lf 3522875))) (node (node (lf 57727112241161) (lf 1134993975837704208) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166948361) (lf 1117024660661076014) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943791) (lf 792716007184711692) (lf 16040943791) (lf 16040943791)) (lf 3277173))) (node (node (node (lf 10134610055) (lf 819747502097350696) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607913) (lf 6420241643651337650206) (lf 132504104607913) (lf 132504104607913)) (node (lf 1098999269653250196) (lf 9298167929425630068808) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9150697582724241866934) (lf 90163711885348) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10109185075051545919507) (lf 963869282075697204) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1405158271937331252) (lf 8264961092519480180776) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 942183) (lf 738675561106538518) (lf 942183) (lf 942183)) (node (lf 3293463) (lf 108863462883384) (lf 3293463) (lf 3293463))) (node (node (lf 1843359) (lf 963886874261880899) (lf 1843359) (lf 1843359)) (node (lf 12953559217) (lf 9298122878036193493036) (lf 12953559217) (lf 12953559217)) (node (lf 136904835670185) (lf 1108015261108060268) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211591) (lf 1044949469739286608) (lf 3211591) (lf 3211591))) (node (node (lf 1400875) (lf 136350984929296) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 8855337974269622157364) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507191877809) (lf 134149814779916) (lf 132507191877809) (lf 132507191877809)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 117653515821072) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856010252) (lf 864791188308672528) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15973613766) (lf 7822320307239519846454) (lf 15973613766) (lf 15973613766)) (node (lf 68727329300533) (lf 891809492772634638) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 900812293645844612) (lf 900814494413422636) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64324987412501) (lf 8264952079822667284510) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348809) (lf 9298240000213807661152) (lf 53332287348809) (lf 53332287348809)) (node (lf 1139544861982818492) (lf 114360215797796) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 47830836371475) (lf 1008906383028650038) (lf 47830836371475) (lf 47830836371475)) (node (lf 855787295240175770) (lf 1117015864165269544) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 7047258181) (lf 10402594854) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 127555160834136) (lf 3211559) (lf 3211559))) (node (node (lf 95119098552453) (lf 1135024764781297750) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369674949) (lf 8264961095818015064110) (lf 15369674949) (lf 15369674949)) (node (lf 16980484331) (lf 936845488643768328) (lf 16980484331) (lf 16980484331)) (lf 3539291))) (node (node (node (lf 4630618117) (lf 783713201077731358) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 1080973869248479248) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 1117024661197946934) (lf 16174948553) (lf 16174948553)) (node (lf 136905641205941) (lf 11812372500) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 94567463469188) (lf 1135014320024813612) (lf 94567463469188) (lf 94567463469188)) (node (lf 1098981675319574676) (lf 1117002669354450974) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510321749) (lf 10402988040) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 107756703383590) (lf 3326211) (lf 3326211))) (node (node (lf 100615985488019) (lf 963875879145463872) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 8855247897879028072492) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 108859906113592) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 114355115524152) (lf 3424565) (lf 3424565))) (node (node (lf 56628540203047) (lf 138555109433468) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 7896161322331974303790) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856897071) (lf 107761266884616) (lf 62129856897071) (lf 62129856897071)) (lf 3244397))) (node (node (node (lf 1543577607) (lf 1008913529518686238) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176731410602) (lf 1135039055815114768) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 102762974726248130400632900) (lf 9298122889031309770816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775538391) (lf 936845489583292438) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 783713206178758790) (lf 136351119163427) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730988573316399126) (lf 1135043456143425566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12986944728738600517712) (lf 85221681070094) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 114355115524134) (lf 3244303) (lf 3244303))) (node (node (lf 1279072875734794252) (lf 963880282359513160) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1564855) (lf 8265042159511796252716) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 1044943975603830854) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 114362363281476) (lf 3440961) (lf 3440961))) (node (node (lf 57728185999369) (lf 963862685005709328) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 7822239241346715402292) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1974385) (lf 90169349013516) (lf 1974385) (lf 1974385)) (lf 3252619))) (node (node (node (lf 1122313) (lf 954855485616971816) (lf 1122313) (lf 1122313)) (node (lf 1080969475564880040) (lf 7379472335485979164702) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 48934106488855) (lf 8265105231896812109908) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712122600) (lf 11006165028) (lf 16712122600) (lf 16712122600))) (node (node (lf 7748434236364146507923) (lf 1008905279020490804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499755) (lf 8265006128515753967656) (lf 499755) (lf 499755)) (node (lf 106994141370981130044981282) (lf 1062934734277804054) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 129754184122424) (lf 3473693) (lf 3473693))) (node (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 614467) (lf 1117024660526858284) (lf 614467) (lf 614467)) (node (lf 9150666052579047833768) (lf 81372987424776) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162443) (lf 15838576728) (lf 3162443) (lf 3162443))) (node (node (lf 90068884478223274941366282) (lf 864786790262095888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832771269) (lf 8855392017465150701620) (lf 14832771269) (lf 14832771269)) (node (lf 1085498367919390896) (lf 738668406764765198) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 92369915805712))))))
set_option maxRecDepth 524288 in
private def p27235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5be073806100c605bc768816f03ea0b1c030806300ba016c7658d1b1c120e0c0b6854b01be051c00a80251c66051424783ed0a660ffc708448f80c2018c7698d1b010201fc1ff84bb091e11242e1853d0a823b6433e81f108b62c4a2e1c3831559152e030806302de3ac402e8e0904a6095c0b68d1b058e016c2a5814501f203ec18f84bb06ee13ac0bd454b82de0184031805d1c1207d47658eb101ae096c76b823f1a36020402d8009000204c470b8e7907fe12ec2478edb0a96100476a8583042a149c0cb87110d5e1f142e14e178706061c02c802e9c230e946fec44909752ab621983a48b830a842e046ed82161bb43a545c1801200042a18521155905be0fa82c701ce0204041806100ba01fc02d83850b8205bc7668d1d1c1605b406f8147002a009471a8ec31dbe051423c8491091a0ec425d87eb074a14f429985410cfa07c4584416f8832381c66d841707c20e1416388c9076e157c1ff84bb01f605140b786aa8b8307d407380610b823ba23f5c45508d61fac1528ee68b8308fc1c280810106018402e805b0832381c1f084171c2623241db855f0ab2385c70785c108023842464ccdb119137ee26884ba8fd7001c00087ea8ddb1f9c3764ba78d7a1f62557c43502f52ab62b38199151b1c4c3dc48c9891a0ffc25d45c18a9614742f085830ace1edc35787c50b8110e63d0877083eb07d416380e700be018421c8e59028e039c041806100ba016c7058edf1c6a05b406f8025028a11e41c7443980be018403184391cae10e438dc05f00c2017438d443980c2018c0a384391db90e3e22c838e8fd7042c7ee84a48e271f9c38944398102020c030805d00b60e1420c84171c1a37e470984590fd6383c1f388c883eb07d4073805f00c2018c02e84391cb2395c38dc4191bf51b06360871a887310e407380611dd110e621c8a8d153701840318edc951b051c040808300c2017402d83850832105c6fc8e0d1c2611643f58e0f119315644644a7d805e02b60aa80ac8873051c030806300ba10e406e8e090102020c030805d082e0f9c6fc8e0d1c1e384c533c4590fd7002c00087ea91930edc23c838e887310e40bd47eb8a3e150c2b38fd907251c163e387948d873f9438241f583ea039c0408083015e05d405b805d00c6017c0bc88c9058e018402d83550fd60ce43618eb28d8f067c01746c3840208cc0c38fcf0d8e10143618e1f1a5a035c18f8fbf1ff203e40d3802e8d87106436147eb82f23ffc5af87eb14fd299680187049193099c7fb826b15c21fae0b384c309b21b2e38286cb0f461392363ce5d083237f2361c41704c107d607380810106017c030806300ba01fc02d86c303ea0d3c1a68347068a02bc4648aad14ce2a3405b8a7d040209947e087eb0d8e2a6c0a3817b087a0e5c71d8109155d232605780b720122e9c46388c9165238741cd8a6502a205b4096802f040602b270ece5502da10cc7124a659cb20f8472b41f5816e0d3c1a6834502ea07d453b8a6514c70ce4138837883eb02dc0ba80af069e3fdc3f581f506723f3c2008eb283eb0d3c7fb834514fe298c1cc839707361b1c540814703ea2a3e19b837883eb20f453c81b3021207d41f68e3a8fd73c2c78484191c391b1e72f83e11cb91b0e1a7834701060e2454786c3015e05dc7f78aac8d872a3c0bd8083068e0d341c48a8f016e0c1417e80e7015e402c5d68ba71652130c2198411081e162c2db84d117662ea434887eb0fe61b0c36387a50e02139c22c815aa017020c1a38a8f016e0d14804c5dd01ba40241008262a0133fd45a650078bba401606e8260a0071fdc3d15001821e044c0174a8f80c2020c04080e7016e0d3c1a68175200229dc5478a6504e23ffa800c34f068a3fdc2ee858114fe3ffe2198eb29ffb13442384ffb9fce13927fcc2011f9e0c7c20284bb0c2603f414a4ff784ce09ac5314ff5886610927f9c5dd0d513fc63b587e70e953fbe266843d081d1b663ef86d88ddf1f1c37747bf8fbe1efa7eecfdd0dd93fb63f3876a9fd71e8c3c5c7f70f153fa637d87a48e671fb43994fe79f3e1e927f2c7f70fd13f8e3b887a10e313f8626a8414871f002c000838f094a3f7e3b58fdd8fce1e4a7edc73f0fc61bf27ecc76b0fce1ee27ebc60b08a53f562c385b89fa71cfc3f187ee8b03080412f457f8afe14042c047cb9f1e1fca08bc117074211da2f5cfb70b221fc42f586c58d8a1f2a7dbc3311f6d3f460c4818b063d3f3e10082389f9b1c743f287689f970c3c12f4fc9868216dc34f4fa98d063ea27e3c3471f553f163ae86fb8fda1bea7e1cfb106d51b9e36386e68e571abc39581fe9f83067419e82328e7b1fb439e4fbf870e12ea7dec815102200ba243c443090d3eee080861708e53ee62c8821c9f6f13242c886909f6b080419e831e9f6713240ad4fb19f3e1d727d7c2391f5b067413f4b9986920d1c5cc4fab850a0b727d4c4c90d1d3e9e3888fa58fca1c723b2c36b0d931b243b247af8d5e1ebc27f473b8f9a1cea39bc7f70e6d3e8e22484729f4317ac34887c91f3f1fb43f54f9d82d63e6e3ad8f998fee1c12386c7ab0e193e5e3db87e50f5d3e561a48f93864e0dbc05b8f918ec605747c7c6c70e013e3605b815d1f1703ac7c4c6fb0fda1b8a1b9c1350ced0dc61b982fd06e13e1e261832702b513a626c834b02d1139e27484ab09cd) (q (ReplayFast.packedGroup 6 0x1aec00846bf8d7e0042770c5110b7139660368ee08a4f0f2c72c41b3830e06ca0cbc527032d39560368e549537054454d472183b61c8207fc15301fd08360c4820c8363061c0d841ad830e06b20d7c187035d0ede1c283b6852b062c14a4453870e114a0b9c15102e53ea619a8fa88923157c24847eb86be1faa7e4c4d51f911ede2a4823c8acf04b4017423d87aa1eda0e3c5490302159c0e34237846e0c3c11e4e119c223f7c254501589660c2480a879c8da70f5436947018e020c2480ac7ab0ea91c9e3ac87269fbb07547ee50139cba0c7a7ecc55b0b0e14623dbc04319b63f6436945678f6e159a6fcc46b0eed1e163f687848da70dec28f86d28f373f141b4446d86fa1e6a07dcdf9097603ec229446988da11a21c9c37b072540460c081c69fbb06042a48fdca01f0384046500d806a023a3cdc47f075d1e3e259878f0fc61e6a15bc5dd056d12461c2807b09220eda805c4d108e5400e0f59002a0130d4c17350038bea15f27ffc1d31ff30b4458480908dbb1f9436e474f8fee1d3c1844ee78ab23b9a7fbc0f108b2010c085425584aa0c7a7f9c45b09493fc636a87590ef60eaa7f7c33f05751bd61678ee08aa301a42a886f488ef19ac174447588ea12d423b4fe5867208ca1d2c38307491bce3f286f289eb13d42778fdd859e071a7ebc45b0c5102460c0809087230dec1c886d09f9f1434287802e9f4301840474ee78a663b9a7cbc65d0a313966031854e974f0f8c2be4771974e1dc2049c5890a31000e001812a8123154472c4001812200040494ee787c615e270fc6fb0e0d1dae70f876a9dcb0a5c08c4ee380723842770c1810aa6071a76fc7a509c13b6e1be81810aa6071c1d782c708f219da2a7c37d0a9e11f41d74ed980ae053a68ecd1d011d1f9e1168223063d0e463f3876b072138461bd852908ae0e4a68ec6d50eb21dec1d643ab86fa0eaa3eec38507ca38423e3c449092d1c8e304853d0a311b4e22c839282530df41d78129058a1de2175c7a10da50ba6174831305d51c860bf8d1c8dbf1c843ef86de8deb060407882cf038e04ac39182c58f8e1bd2160c2c5061a0b023d8c3b10925196627f86590f621f9c3ee4ed78b9a1a8a76ac3631fe53b467688bf306662cea768c32906460c945a14ecd86be1a9a12bc66704ad06ae0c38051035519461a584d90d79193632885050c991cd63e687349d97151c2b34eb183f2093a0d9c541036511a623484ba9cf702a405f4e798a2e00ba0cbc17f007a08540cb4e5f8152037a130c35504c11d5e18487670ead1d163f187448fab1f9c3ea4e5d8312080c0174e1d80c6387272cc2d1038d395e01085189cab154c1d6c37d075938ee1be806d075d38d638b87d78f8e1f5a719c28b063d38967d286ce9c3f1f9c36847b79f4a1eda70ec37d075a02343bac7750fca1b3a3c3c7e30f0d38563418fa09c27037c2104e11809a0e92707c5190c1e12ea706c5550af5382e0bf8fe303350dae1a4836a9c130c9c1b64e0786f60e42702c7e50ee9380e25b840e9bff05fc0cb468d8d061a326fcc60b0975347615085210082066266dc51f07aa159a584c2f90e3b1c743f28748955b191c34d4a9b826e05ca533c3650d511af635e84e2919313441cb840e8fd719d4353479586b20e3a2f0c3490bc11d3632186330a311c6e19484c109ae1bc627286bd86de1ae63d487ab0ec50986100826704c11ace1ac86a88d63138c22d815a8b83135434e45698ba6152e35483150b11123634d869d0c1214dc28c446b80221acc358438f8cba1a9a15bc3630d5505be2908196800f001c02f816f00c6018472b425786be1a920b7c00701ce017c030816f1cb1094e35e86f082df1c6c003c0071535020e233846b0975002626e817a800f05bc07380810106018402e86b90e9a382c0b68edf1d86051c71a8d1d070a02bc02d838f083a00247708559076e0f8c766854b08b239ec003818703ce14d414b81b1035a005400b8221044e08ac06f81450b12095c28c80d785260c7a004c41d1dca347402d85c114ce39ec766818700b2150400480df1c2e095c12980d701f215a418f4009883a3b945338ecd0b8239ec2a08059030e0e1401280ab056e00241d983a50813134420942b78a8201640c38d1d045606cc14b800708aa116c2048ee71fae12ea004cee51dc6162400440d78a8201640c38d1d00b6095c12980d704ca385c0d980f9052e0c7c00382b708b63b9a1c7c16d1dbe3b0c0a38e351a3a0e1402d8479091a04f41c78ecd07622bd425d87eb183e116c773853d074a005426680df04d605ea3a6c05d00c210647068e05028e37e41c2816f0102020c02d874d082e384c3e28e0f0f2a17045338dff1c0e061c1f080590a820edc58485c30362157c320867c8f8b0e141f38559076d1e5602e8061082e384c7028cdb00fe383c0f88a671c0e01642a085c307fe115425d800708ce0a9470a474d80ba018420c8e0d028e37e40418479071e232470346ed85160b9235cc0e700c2017470184191d651786194836e856f14f402c8227056e06ca2b4c227035d002628c860300111476389874a8013150c00580090b06178428e84ff1f2e15a2357c6b90f2a1292003c00700021bb417c454b8a5a002c000845905420e4c7f882f8891f0ddc14041f58f8e1d320b7c0e700be0184031816f1cae017c030871b1cb1) (ReplayFast.packedGroup 6 0x215cc2b902313f3e1c1838507f139e623f89609a5f0e842384d2b82a6055428a8e789a13018c0ec808e9a0b074c0474ccb8c721a6a65bc15302aa3f3a2f9c5f31a6a332c8628d2b009a32c402c8d05006234c465b83cb07b634b4697841919ba017407090c71a1132de0268cb100b2341401890c7196e065a863c1d91a4d431625b8389082941567058e06a0870ef46b64d378832339a684c19720aa1c6265bc71905d6000244ac89500b201346564895996e012c68442ff89b20bfa2f9d0c50be51abe1c284268be717cc188831d04720c5c0aa81511a6a332c69b8d05042a097c68a86af048e037c66e45f386220c7411c8153096e055469a8ccb218a341410a8413082a0e0c0178d150be6072c44a81971a5a1c442a9806d1f4a07140a8883d0836337406388028be73454287850910de074469985f3208543160a984b702aa385c20a505d82a605540d781870a0e00ba556c34b06d9225625b905c8d5f054c0aa8895112600ba2a7c4d3067e2ab223ec47d0d5e153a4edc4a11481169e04d809913b5166e2cd85a70a31430e1c38385092943063a2875ea17f0e5c20650bd8706103285dc5a50b32146285cc6350c8a146285bc5ab082942d626190aaa167130c8558fe909c542c626190ab215f3fa427246e989ce03ac37487ac85ff05ac10fca6509c5086e10f82ff043542b621b8424a1570cc405b815ca1533bd477d83d71b31429e33286a6a14b199476b50a38cca0ada850c5cf2141427633a909ca1430d8c354509f86761a7284ec13d05cd426e14c874ea1331cfc15450978a7606ba839c10120e542563a787310431424e31d82bca123199c353508f83f208727e9c6211fa5423631d869a8b531aec3bf459d8b52167428c508b8c2e3ea2844c32f0c421a3a843c18d0b1608ea842c28b057d420e7d8868ea1033ec43484fd3865e3f4c347507f8e8a1c2207fc44d01fd41f63818788a0f70cd483cc4c90b161a4283bc19d057941d62248494a0e7185c15f5071836a0b6a837c2510e761d1a2d6c5ad0d39137e3f9875909bd41b614281b50dd61cec1254fd39fa60aaa835c319046941a6224846ea0cf0c5411a50658a6a06b23bac6e50e150ebe03083cb0aa6023c3ba83aea0c71164254870500861dbc81250618a6a012c0d747a987d61ea25d3c533174d3ffe82682a30a39336e2a981c480030004047476b8e72093a290c24f0e761baa01ac035201a1dac36942458a92336a0b7c521006e152402e86d10d9e1c4c7d2816f03323ffc808828506560904122874f0e62087282fc4690749417620b8412a0b700d41eb9024a0b31d3c3ad836ea0a3150482850578c1a0a5282ac2eb0111414e02a853f057206c2807c03300ba403a000c0070001414602c83a4a09f14b4812504d85464132712c54d00660384712504d8a560662825c3c10759412636a808ea08f14b470350458bf6410e1f6857ca083045415f503f8ab215f281ec28b05cd147628e82f8a0773a2436750398a9a01840728e25848e023471281c4a06f083c05c50358d5a1b5c05c503380860a840cc503180d20b3c808502f8a7e06c2546c045077e06645468ecaa05b04547d1502b8a6a06ba814c0450a5a409415090278ee61b040cc502588b20e4a811c51d05f540862968dff1fc60e4a80fc541036140762fd857c858b15040d7412b81e20b14095501b80d611fc357c6af0ef137e607880a300760df46fc806a9fef010c1bd80f10f563fda80cc07507d6027a80bc04d07e2027a801c229017d3ffe2a481d7038911b65298a590936292a093c0f1024d01ae035846c8c5b18b428c4fdf8e6a1baa7eec4e30ea21e927e3c28b057504a62aa852f0bde15ea061c55306fa019c0c080f1008611ac06181289f730d7c18f4fb78df63e1a7c6c0691fb93b6e3aa86f89d13381472a4d0b9fbe0e323fbc4cd0819071e28f81c68fdb28a40918a508f671ecc74047e589a2103a3f1c53908251ea603a87a88fbf342c25d47d1824e0b1616280108e4b1aec39247cf81c6376a36fc03b08d5033e06786df03891f363bd87b58e4e07123d9ce8903aa39d23d5c6ef00211ea62ac83b68f4301b476d46b189861ac207dcfbf01f504a603581288bd71a0c2f5479f86623e323cec0611ffd1e661998fb88f2f155480144f580d213d2391c3830e451bd603686f482df05fc0b7411789a2045a349c6830d2506560bf8194833705fc0cd419982fe06621c6c37b07190e561bd83948f070bbc7e341c9830207220e1c18103850ebe1be83ae838b06040e247678d063eda347c6830d1d1a4634186908e1f1d9c38747038ece1c0a374c7670dd11d4e3d5875280df1eac03747598f561ea235bc7590d6d1afe3ac86be8db71d6436d46d58eb21b52396c7a10e591aee3d086ba8def1e8437b477d8f9a1df2394c7cd0e511b963e686e48f031f8c3c0473f8fc61cfa3a8c7ed0ea11b363f686cc8eab1fdc3aa40f78fee03da3a0c7f70e810ff63ef83fc83ff1f7c0ff472f8fca1cba356c7e50d59181e3e886068f031f3c30344ff8f6a13fa3bfc7b309fd12ce3cf84b28eab1e5c25947538f3a12ca3a8c79909650ff63c083fc8e5f1dfc1fe472d8f060ff2184c75506111bae3a983088d9b1d4418441ff8e5a07fa35bc72f03fd03de37580f680df1b3403740118d6e004235ac6b500211ab635680108d77))) (q (ReplayFast.packedGroup 6 0x2446aa8067011a359c691854919ce01e403b84031ac233fc6688033075d15266918245197a030c0488d5500ce02346b3854919fe01ec6b085530806334401980e11c3915260608d23048a019c08d807d048a32f406180911aaa019c02d808d1ace100c6688e250a87105c6b9424581860544033805b097201c403a807319ce348c6b08cff1ada12542a9847f00d62ae451e877b018e1ed2061c0911aaa019c02d808d1ace030c65e807100ea01cc6738d231ac233fc2018d6d029a06042a98cd11bf233d2067c1df1a8d030e6538d22812334d406780670972024465e807100ea01cc6738d231ac233fc6b684950aa611fc0358a3d0eee030c0e3c14d19e902466918039019e019c02d8d6d1a8e071c0e98d0519fe1b4436782eb00f63fb47d28e050f7635847718091048a35d46bb8d710aae182433c87a0838f046c067854300ce016c18b831b1a8e0b8c0e982cf15ea071c0f38d708a87033c0338d11039e14b401c805b0026054c6b6808f0da23fb43898393204a066422a8ee519e9033e06788cb19790f7629a85fb03ce15f2067c06700ea410c6b0406780ce033c1d6c4b70829033e0338cd1019e35c40468d67063a054c18881550706385c11d83dd005e0eb46b68543082e35841e48fbd016e227a2a1cce71a460c7418b8d7304c6091c402846b816e224a1d6c0cf1ae205540a98e171a22348c0e88549011a359c20c8d6100da0eb41e48d6c87bb019c668815502a6385c68880cf1ae202346b3804d00ae32f467a81dd0742150c6b0841919ce0f7402e80e1014600f40bf900f102611aa2a1c0cf1ae207740338cd1007a05fc1be8547079a018c1d68ce701460384807846b94761b44082846a875b05540a880df047e0eb43e68d2287bb0f746b64067819e35c40468d67080635540338031008e01440278cbd1a2233d40ee85430da635b22a1c08d1ace100c6aa87730d82169c6a34067819e35c40468d670bca358420b8d730a860e142018d550a3e054c0aa80bf005e10641078d23030e339c6888067048e01140e890c88bcb033c6b8808d1ace100c6aa851f02aa17942f98727017e083c1148d11008a411c3b986c11bfe072c0ee81c319791c9e2f9808d1ace100c6aa851f0062011c0288e07197a34443b9806303ba41222f9c08d1ace0efc2018d548bcb033c6b8808d1ace100c6aa83bf011a359c2018d55074e033c6b8831d062212e40aa85e5197a011c05f8d6d029608d467f84951cf2338a2f2c51f0a8e00e470380630ed2381482540cf819e179465e816f038517960468d67019e100c6aa81510072179469180610be62abc6b083c10aa639545348e1d0ef61c9c0e2823f018e397c6734aaf9a4617cc0468d670806355418e83170832105c6738d7304c6091c4658ae28be7073c69a8d1100a208a482e45e5819e34d40e5808d1ace100c6aa803902a2079c6888d470b4e1c6421c85e504e22aba2f2c08d1ace100c6aa852d02aa416c05f45a78a5a05546ff9033041e33d402780be819f02346b38cd10b4e358420c841719ce35cc05185e5197a038402e85f30396033c69145f3811a359c2ac85f30bf612dc5d3841491970f5c6b645e58be605bc2f245a799a205540a88d2300da154c4658e550eee1dec7f687270daa333c0e2823f01be339c8078cbd02de027c2d380c714d1333e0e58ca7197a027c80b814d0062012c6aa8d6d19ea413c6884ca783a6351a465c84d197a05bc80b90431aa921361e58d6c8bcb17ec18e815306220c5c25b8155082a385c299904504761554131827a8387011c04f416f83d634e2046c4290bca10846678cd1200610a418e8311011a08d4866408d82de43746678cd100a602341f2815502a60e0c03a802f0a1210a42f284250f2e35c41ec8d6c82df05540a98ccf19a243740298383011a01d401783e50bca339c8018429063a0c440a8884d219a3ef404f8235018e0994465408d999e43742f28ce7200634446538cbd006e039402e8d3521be436c6918d470386023481c86d10d9e05bc6b987131f4a35c42fa904d01223b9c6ba86791aed437e2f284290841437621484b70819416e0278cf520b635b286dd0031a22073c69145e5885212dc86d85e5081943268648dfea1b734d48018d11085232dc0388cbd1a46073c6b084291a6a32dc0388cbd2006344401b807719fe0ebe1d78d6c996f05540a880df04b6107a2f2cccf19a2014c1c184291a6a43348018d1102a605540a8807901be00bc65b825b04d209946b98d23174e35c40e885e5111d433625b8155017e014c2065003999e33440288155200634d20e1c1c3197935ae0e7808c99c7054c0aa90cc999f10a425b80af0825070e1ed8d6c819f091c2a680ce819b060436e8fa5038a070c06684f9023a1ab265ccd2303ae35c2655c4c9066a1a42654ccab195203840718cb8995332a40728cce995732ac66180e719c5357e0a8817a9abb0d9c0bd47ab8f56042a6a9c52f0af935463328492875f11fc1d74aa79a2a33ec18b831b02a2349c17182cf154e031c5ce4d4f9a9e357c1df83d51ab9353e6a78d53079235426afcd6b1abd43662838509005d435e23f89789ad70ef46b550d5870a1082869c385083d43460a981550706013401750cf8ba2097a866c187009600ba865c491029d43267d381c4a18f208c24d881ca18b19b435340018066) (q (ReplayFast.packedGroup 6 0xd7417146cf8c761a622f9c5cd14cd179618c830d033a08d22d3c33d20d60af22acc4c902b915262ec86630d45151e21a84128a8710d4276452782ba147e38187f50d2101e603c842488fb16241d743ef8b6e17021f6c5d30a310fae365816a87d316bc1f0c437082501e672f8079083d0ebe3318f9687230d9453386a70b923e5a18ec36502e50c6e22d82a702150bb61f481c285731ea429982458fba08f62688dfc838f01dc0a2407b8a5a011403d41ad808a411a0b2c0450a5a37fa0b1c15302aa21c4439802e819f008c72b407b9c0e3f8c6ff40439ff61a4201ac035008601ea066c433084101ee03d8cb11a2a074c6934043806a0334021807b0185010e0e5804300aa033c297822b035a010c09580510bf2058c28585b90c76380c219857e82c7010c09580510bf2354c2198e0282930154021412b80b2010a067c07b03960c4418d80c3057e08ac83240cd806a01ec042c085197632bc0ea8cb28187030c6568caf039a32ca048c67505d9021604280908187030c0ec81d31a05030e68b81cf1a0d02466a281d71a2d02160ef81d31a4101ee0a5814d010a02440e580c302560fc41f584b9092a072c18b831b05c6033c06682cf039a058c03d847f012e052203dc4b7097234b403d87de82c734c403d8d0c8293054c0aa8919123a00ba066c4b9096e11c40a9815519de347c68d80cd1a3104ae0e58091018614bc04f807100ea05240958d148293033c25c849506360c5c171831d059e052412e8d311a5a337423f8aa714490526297812b8f2e109a067c1cb19f2073467d807b19ed030e06780c31a2d033e6a18cf319fa054c25b84b902aa0fc41f584711a76125469e80cd88b211fc4bc8975012e00ba061ccfd00d206046a18cf30972027c038807519be125469e847f0aa6030c200840b1a8233341e18df88187350c67984b7097211c469d8459077a31b2048c1cb009a34e42fc809119fa33cc69d8d171a8601a422c809b00d6354c69e8557077a11f46a44091897212dc0268471008e34e4188831b00960aec03f81cb062e0b8c0488d0d19ee33b4681889508b20b3c04d806b183e0ef43ef4091897212dc238815102fe073467c8cef1a3233241508d1f08b22f7c5098a9d024202c47fb408d811a3512042c1cb010a3514699807b011b343c0e68d20810b021468a81d51a4d02160e5807b00fb01f40ed81d11a2d01f668381d51a0501ee025804280d717e4297903e80cf054c0aa90d8808708ac84b4035811a359c03380351a22010c65e83f31ae201ac0ed8d4680d7019c0468d67008632f41f48d6107e635c403d8d55006a344429683b900d63fb43dc8eca80d7019c0468d67008632f41f48d6107e635c46b6807b1aaa00d4688852d008a0ee40a98393204a115467a804902320a5c54640439ada010c6b0807b1aaa00d4688804500ce0ee40358d091a8d01ae033807f008601ec1fc8d611aaa00d4688852d008a0ee418884b70da21b3c7f68e051dc60e4c2938d7508aa35dc29886090cf201aa021c07b1aaa00d4688804500ce0ee40468d6707ce35c40ee8043011e00d4688806700f63554296804507720e4202dc16302ca4052021c08d1ace017469b4035806a014425b807b082900d603d8d5500ce0ee40468d67006a35c41f983e7197a358401c80630086016c82981cb011e40ec691405b80ce0ee401a8d71011a359c6b683e71ac20fcc65e8063008633d403d8d5508b2016c25c84b708e214d4188847d1aee1824035c69d0c91016e33c847d1f09010e01a8d7100ce02346b38d6d07ce35841f98cbd077201ec6aa8d751dc61dcc36a80630072351c6828d22806b061c03d8d5500ce02346b38153096e12e40aa8035197a0fa46b68d6100b635d423784570086025c0a4802f19fe430c86b4043811a359c0338035197a35b402d807b1aaa0fa46b085470a3e061c1dc815306220c6c0aa8cf50086409411e8769039638140358cff00e600bc28382bf0361016e033808d1ace00d465e83e91ac2151c6b6807b1aaa351c02d8cf5047a0754691405b813a414a01ac07b1aaa147c2b0818700ce0ee40a98155007201f46b08385005e35b465c805b006a33d404786d11fda0e4c7718455057235d203ec07b00fe158403383a707f101ee0468d670a8602346b3806707de32f41f68d71019e02346b3806707de32f401983e11ac2018c1f68d710a8e0ee468e406780ce030c03d8ce700f201c4042407b8186019c03e8cff00e601ec042ccbd109a358203ec0911aaa02346b3807d010a32f40198542810b01f41d780c3012235540468d67010a100c65e8cd10076071a03ec0c301223554033808d1ace04ac03e840319a234e40708cbd00ea07ac6b08d6d079235c203ec12b00ce02540468d67012235542018cd1014604ac0e5811b0182348c033805b197a01f42a486cf048a03322a4c06700b602221d7c06700ea358408d8d23062e0c6c25c8d6d092a351c171847f059e2892095c067075e32f403a8d6106fa348c0c080911aaa016c0468d6708063344051814d1ada351c67a847f059e04aa1d7c0911aaa02346b383af01c2150e2018cd0875f046c03380c100fe01f40488d55011a359c69a83af197215642fd8ba6875f046c03380c100fe01f4691808d1ace0c7418b83af13b2105c13143af811a359c122c2470a85030e1228cbd0186) (ReplayFast.packedGroup 6 0x422c160819d04fe41e467c4fcb829a0b022e5c34904a2172c2f04fbd8c7e15ac3404fb5835218fc1604f9b8eb61d747cc86fb1f353ebe3ee817a9f373e5c67a8cb116e13e5e6588a849f0b32c459840db99622d1a06ac0db01a93c066588b5e9dcf0da47cd81689dcb15a41d7457194de33d458b448ba15a036c245439b85620e6c2fe85709dc70d440b545718ae23b5e5a98cad18c13b2e15d8e798c2e0404699c4c9066a38940ad45718ae205ea124c249060e0b7a2b8c7dd0ae234262ee8a668ae3306453385d30bb21c9c4a189470ae2342254ecd33075d15c604e819d03e215c428c828f0c122a72684cbad15fe09fc68440d381b2034a72bc1a702220b02300cee91cde0b3c7a145fd856217f468e860118c533d6063835119e917f61588943128e10ec2e68c630ae63b5c2a485fd0cba1672712c7cb1f51387639a86fe8c03173421d90d30ae618042fe8ed70a9209e432e809d03e2061c2cd42b199ba0ac270bc0c10639381e37d8cb116f537e639c86fb1f65090e7808ead04861d3a6aac2791e0d354e1948df8934f224c383479397a62dec2648f948c93192415f46e79f8a0dba350cf9b06dd18c616082c508e90ac6194839b1aaa18c41588a6705660dbc354875d06260c2c449461d813a046c0a742b386920d2c54942b19c0e1b9c64e89a70d4232741948d1106de1d747cf8d5f067a0ac413f82b30fce0c7c54e82251c490ace13f819d0ab60ca4688836f0eba1bec1478677013a0acc5d382c085670acc0a784a7826e05ea158cd5f067a3f441948d1106de1d747cf88931e0e083c194855b07720a3c33b84791e4a0ac47958c3b094e0bcc65c8793163e321c389819d0c3a065474542b1851e0c6419e855b1c2e0ac42c382348dcf381c350828b0cde1b9c70e89a784fa354c1dc8fd50a3614ec1cc852f134d38761458d5f06520cf47e8831f040a387413f87e7044a2a7471287f50d9217841b7834b0da62a4a712c6170d1e12f46714e1d8ab6357c19483b91c3a385c3fa86c90bc22f4a70ec33d153a0af415f81a9029a14647068fce9c2f185c391868d0d1e163c25e8fbf0a3206a429889a68dcf2f442f0875d0df61b9c6bb4e078e4e05ea6fcc36f0eba1b9e19e88928c6318c43734d6d966235b45a340d581aa00ba6bbccb116f135d60ce81f08c630e6c6aa86309ae732b45984d3199f2341618c889299f333e411c49a58516224a318c6310a0e14242818d328c6318c47ea817b04fa0d94393838f0ab6269479485910ba634f24d2c5d3134918c619e86310aee09fc0bd857702a20d943938fd10cce19e478385d31a6234126b6c1b505e63ab2318c6810c6219fc3508d5f1ad935c67d782c09adb156c19e8fd10652185c2e9851911b63efc2f084bd2105359e64e8cad16f5346e5a38b711a362a126aac5dd1aaa05ea6b0c319061e0af2069c0d3005d355606e8ff49a8f185c3208d469aa73ca42c88b7a9a930a3c30a4d478d1a1a3c2c884c516d135061a3836e9a7b22b44588518934f3a2c7838f0f1e4e06b402281db204d26964d289a70a3134de3488cdb99b61fd269ac363040203741314d338c7e3412698c92105e62232696c13302e5349e19e8fb51fa20a3c28c4d23828e05ca66ec5cd0dcd0b5612482d502cd147e19984c90a3e32c2373ca6702f5183e3398cdc87671b9c3b14079883e0ecc1d88ce3097601e41b286ab0c1e19da690c4110eba347e05786fb0ab134762e690ad01ba05ea68dc12302d13466028902a9a230d246884d159f8a0dc2300c5730c0134461a38b9e9a1f0a3c18f4d0d97a6031c56b45018a0a140433b42c3983e0b0a684c1b51d790836057818d047502ae055820c99fb0d94355439b8736302a66ec66f0a31329e26890be873730341cd8ed5171e162c5f68329194e17821cdc39b0ae610fc2e685fc8737302467e8bed065233745c785e10eba3e7c37d84c902ba3ea405786170d0215dc2b6827f046e06c41cd8d078866104266ecbed1812337467eccad167933761948cfd0eba3e7c1008cdd11fa24047d486171a0b1a0433d856d075d33fe30b8cae99fb0dbc1a58347153e2f84174c66705d133ee33382b699f302bc2ac4cf589b605aa673c4331191338e219841299bb17542c44cdb8d920dba668c35d063d333e1028588997b10fc85f4cbb8246136c0b44cb9872e32ce08a8474996313248554caf872e11d2656c76709921f2c8554ca78eba3e7c636c4c90d21307e18c823a974f04047d946698cc219a428c45cb8e6e1d6a2e3c5c70b9614623dac3550f690c6e020831a890f135c2434aaf86be4272553c4d5216d2a7619e9076951b14cc8224685808a4082303c6850c0d1e0634287808d6f060c35b472b83061caa0ffc18303fd0ff61bf83fc8e5b0dfc396472f86fe1cba367c33f0d9d156619a85588a8f13342a342ed80ea0bb24ecc06d19b52466262908891970f5c77142c580b20b1244fc1e920c106ce02c81b2912b0d643598fd90d4d224e19a84c90df63e7c0ad90731f5121ce21a8424909b0c941b44813898e42aa3f1c36101ba05ca245c41f0976157c24583b68fbf1f8c20747dd85161b4a3e6c4d70986138a3ddc5cf14cd150e26685428f730bcc1b842e9826a0ba23bac16b0eea03b23d5c0a300761eaa3dac26f1f960de23d0c0c102d5121e24d84868e4f0d9435346d3826a)))) (q (q (ReplayFast.packedGroup 6 0x6d44c949a781aa05ca4c9c0851d79179619e808506f10eae2648335063217947e0858b1ae10e6e08d90f6819b0ec4066411d8762107a042d08304ea0e6c08e83ab21e6021236fd0431bd9021614582e3067a052c0a382bb035208841658085063d0eae08e828b05c6046c772839b012a0cf4574902514de0d444d3816685bf06d4764411d93260b7c772908304ea025461d811d17a50b2e2bd8e0d0aae1a9208ec1b5069a1a0c7648d0d135226b464e8ad71c320cd43548a9d0b76106c20e811b0246048408e82cb04a2180476e8739085e0eac37d86cd0eee3ecc2ac81fb0dbd2aee038809f002a037a54ec34f20f1264e1cd8b1f05bf3b9404a9053071e429c83190a7071e43fc87e90a7071e0d3416f8a9d018e048c4c98995066a0fb43548fb50b7637e254ed0a7071e217442f8acd07da1a9c2818fb5153a04540a68abb158a021c24e8d929bf309440808df8a20316ec35942df869a0b7c063907982ce1c2c384873b0e8a094412485bb20f10b7e1a6838f10ba217c1f686a70ca60b7a831c8d711b62e7c5e48a93069e048c26d833520c605a287fd0a7071e06d487ec921123e2aa46198cf5066a418a7c4c5591f1203a287dc45b0f55414e04a839b1dca22344448335071e429c82990638e0e1bec7d981011f6a0fb62a483ed0d513b960ba908285bf0cd47da8bb702020a0c7d982df0e821be271bcee50e4d14b671b8e7f1d9e3bb42969062a1f3182444a508382f60e6c841827ea1ef04040a750f59d92365c0ec8e7ea10717544a189472106318a879c28b05c90e6e138839b02f51f262bb81f0873709c42ea827318c2067404a829714ce16ec1cd8c47066a132467c842f1c2a1b8c3e4858b0bda15840f8807f029a03bc0578c1e99f30cd467c50eb818e0d3c65090f10e161cec87550f199ea429c64a40958baa319404a835305160b9465050eb84a202662dd86a8812b02542ea8c65067a026487590ef86aa0de2875d0271d79026687580950baa31941338275193e0d648138ca115b22f5406389b51362386435386a90836174c7748a9d085e31da04ac19d0baa319413881ed033a26d44d8833d029a026404a82bb06320a347e080bb005d43b61ac8378a1d717540ba8c64a1d3379c6d080e11c4117561b382b286c70d8c2ea45d188ae3cd2134c26904020d842e85089818e4222873c66b21cb050c17350e38b9a095a870c2830575437e2688fa2a1bb1d742f05027a04e30f2691ca671a4616ec060824ea1b70ca434750058cea1aaa2e8c5d12009436637d815a8c63190431850d78c82433608a82c0a193204c6444c1f867a307c15d50b780fe053a821c0e11b6d349e0ce8273046d0ace76a82b28bb70c946a045d58bb6175469342b3a0860acc84bc28b212d42763338ecca12f0d7c172c66705c9422e31d8fc885670acc19f90431e0318ec373c4d50d350ace688904305662f543738f00a11317cc56c41a58c7e06941604f0196fa07e405b832706de3e543ae84c70df61ccc6449049042e190478046e785660c9c68886e71f6a05ec4da89b114ce1c9c2e983aea1073ef41c846e78dce420a1c8ca670b8a0e42841c101022a056c2638c889a372dc426d8d1a841308242c44079886601e283cc6530d5541de2e98588a0e73e6406382d5096205aa835c21d20c3162c2e0505d8e0e33d2821cfaf2085416e5e98ad719ea324a829c57115d1413e7df848ca0873b54821504b86c6176c12f5049820204540ad8157098e02dc5b45047815e08ea821d0430566344465083270dce153c5bd8813190d41163238caea0870cf415983ef194116f60fe85bd049d40fe06a8d22a0731734354503382220aea815c5ab0b81409e59081b517a9409657480c714dd4086329867aa02b2a1456accad15a9400e2bb868085673b541594ffb995a30e27fbc11b05c53fd625a84149fb31b4c0bd4fcf842e3c060c682c09aef052c18e817a9aeb09a41008363219d35ce09b87e29ae302bc2934d358bba34d26b6cd7317a133e67cf86fb067a13244498fb30ab23ea43488319020202bc30b8cf89a8f081418f4bb7867a06a431f82bc85ab3e6439b82d50e9d0ece1d980ec974f0ca435045678266159a3c9c071013d11f606a8424856733745db847d05162abc19487dd05661e4c1b74a7d95aa1e6454247938eba1bec7cd8d731aed11f60bd8d1119ba2edc13e8687052e0ac4194836506de11f43ae876101821bec3998f9f0d8a05cc0a581471e0235dc3c98d47085e35cc160818d043235b42ac8ae101c207cc6c78561048e17b223ecd1119ba0ca41b7875d0df62edc6bb8d73174e0ca46888cdd06de1d747cf8bb70df61e4c84582c1031a061c3b086e50d0e0a5c1588f011aee10bc07580af01da021c03f86c50e6609f410c88b115c229f426481a5057e1a44187858b08fa16ec2f68d538ac207ca23ec47d19f908662c881f9043129f61468319030e0d944588ae1034603546968a7c976f2edc3ee828b0566354a67cc58b1ae12ede0bd8cdd06ca2edc0608173028e344419e832906de1d7437d8f9f211633e418c82be976f337453385bb1a221a1c14b82b106523f3c5e88bb7085e0dbc3b086e50d8a03b42f6807f010e15846ba8ae89f9f337453385bb1a220ca47e781011fab1b9c7d94fcf9a220ca41b7875b0eba1cdc37d8f9f049e07dc67cc33d0652) (q (ReplayFast.packedGroup 6 0x15622fec0790c1a2f845c785fd036a2fd47618ec507a23afa648c0790c1a32448138ec899230d1403c860d205e0cbc83382df19223062833cc91175940be5f690258652324664883689fb703f403c8acd1a5701e4668c60d1e0d2b365788aff15ee0bbc783460d8c1a2f8417a8c188c1b0bc41798bec81fb03f41d6c35504ce0de207ec17501f90aae7ed82aa81fb0d641bc861700f203f40fb83ad15e22ba45908a6f204a0cbc04c84c919a10eb61d6852d8a5a2f521d6c1f70c2e01e41d6860d17c22aa419784c9018e0264668460d84460894102818903ee183435386a90bb2106c326c723082118361a686830c1a0cbc880906c8c1b06d403c8a9f018e38621d6c6830c2e01e45c78b9f15260cbc14284c9069e1d5c56640fd86b20de41d680fd047614dc3068889111a43e4353460d8a6e162c03c80351fa20c7c30690570c9600b41f640fd8c2e01e405780fd15e243f459040fd875a02bc03c902f220603f4296cc3d204e43ac56c40fd815e185c03c80fd20ce43f45f040fd815e01e403f814d008e027c6958fd1063e183482b80fd005a4174326852d1552031c7c4452d836a0ee41f683990a5934ae25c80671a56417432751038c2e01e45c78bd521fb0cbc26485590e062b3287bc63d0a3140be00f90570fce12e4061807d0d4e1aa40a580750c12156c24a86770cf202321d6c079045240bc02c822b002e415c1d6831ea1e702bc04ac4c9066a02542ac462b847208d405e902e8c4f0e1c1c1846e89e318ac2788626a1e302b47df802e9baf37841678dd6a06700a400d80be8347068c81950e7867e191c269869e9e030cfc78050e589a21052864cfc5109942fe6568b1ca11b07546cb425582a20954533506b884a109c21984908a630d1c1b445118a6a14c416040799daa01e2285c5110a1619da82ec3971ff9050683f82d8827f050409f802e840f39ec05f820704b9412619f908c9dcb13542e0859f1dc9122e2458cfc9f9f1bec8554fc188a212ea70ec32506dd059e7cc8ff702cd35b61ae90e699a31fa434746e7857614fc15f40858516334203cc085067e01e437345d59c3a0872042c5d50109311e21b84088b5306fc0de85a8824337947568e7b0482386a07dc0b703f2085a042c079010a03ec6328bad16a61a0c1998cb1016e07e437c86ff0e6a085c0c682c10222043409082bd0616250c4a38fc08fbb199c173412185060a2c3a7834d183103ee04290790bc60cdc03c8175202a0d443ee833103f203ec090828b20e62b5461e47dd810a1f745bd4ad585aa2b52557c6a90ba6176469e47dda0f20cdc03c808506b20e3c1bc817504f61f745578c47066207e407d812105060a2c6b6834d06a22aa26b6cf990e9e1a0c8788ad8988f22c445683ec955f0e3c46b88db07d91f762b786808bc735b45ea42b38ae61a02090c0b70662021437c873120923f3a07dc0b70662021415e82bf031a43f4824407982422abc835905d016e0cc432382b3175a318462881f9098e204c37c86ff0e6e1cd484780791566031c1a8879f0bc6093a03cc2b3066202dc5d6864718a2204c37f8735211e13542c584c71286251c31d815101f61e7c2178c471a1a1f7403c40fb86ca0544060831d153603ea835caaf20c70cfc815505d810a0acc5a94aaf82422aba804ce5f002639ea7cbccb1219132467d88fa8955f185c04282b318ca38945a94895818e17cc55947ef851643923ccc4d1081912be2e390ac824305d409084af0fde225442e885f0f3122561ac81f9066e031c04c8731066202dc835409986a21cdc04c824e8fdf235c46d87999a1a1aca31ac28b201112be3228635066e021445888ad112a1702090c1750c2e021487b90f3024207e42578ad920c63e5c70e8a7c895f021430b90f303f2031c1a884af193e365419884bd1f3241cc67a8c3d192a1b861458aae897b0cc437086f90e6203ac40990ab211e10a42178c89097a162c85f8c768f0307e405b8cb10df21bfc7cc873519ea1e6464844af8c2e389216ac3330d060d4406381f9016e32c437c86ff05aa1cd43cc8c388243021419b8b7d150a04841458aaf20b904860428a8506a2031c19a868316f222ac45783590c2e2d1c7d487e90fde1fcc7cc873705aa3e3c0b3816b0b7a0c1c0fd8fb30ab2048407884af016a1afc45588af0c2e1aa435385bb0ba61764329860904a234f43c081bf0a3613fa82ec08516fa2dc4449905ca1ff03a410b807f031a07b287bd0f7066e09dc8764e259c4a32c287ece1d042d43de042907904f60cdc8764ffb9ff62d1a75bc1db1d6d43ce5ea8b3117a23e1426483350b2202563818094a02b405456c508386a640e283cc359207102ae055831ea0cf06d487a4d95816e2df26c1cd911b06076c6ca5063816e2a12829d03904f5413e5ea8b311f0a410e05b821b8dfe1cd410d40ef80fe1b94077503f9caa3cf2686c5d31a193f0681f817a9f5f0ec424a4ee58e4e299c2ad904e9bf3419c1bc4085810a0cf41f74d718d521a9c2e9860e9a1b176485c4085810a0d6456bc36502f52b363fa868e958b04044c9c3351f65024e2ce809283ff07fc35a45e582963992042ced50109160613385dd0b01149e20e849887570cd42648526812b1fd434940858baa17940428faf183102160428993033a07b40ce8095067a05341d582ba932717542f28aff175a) (ReplayFast.packedGroup 6 0x178e1f4909d16f50fa61838d5d19621be47cc830707d2178c83c8ab3183209bc62c90a518c5178e76a8ad50bc50fa618383e92106438c63143e98fd60fa476a85e287d332c437f8735016e07e43c08a7c860f0fa45be817518ca0c1c65045f78c221c02183c33100f230341748c3d050a0bbc1a383070eb61d7437d90ab095a1d3c0fc8d0917a90fa62f983e88be32d1c1778b5285bf0cd416f45719f3e3ea430b868087d305d41f4447384b609f21f4cd6707d20ba42fb83350d0601e41a1815106ca3b5c7fd834706e20a143ad875d0ae21d3c37d8f9f0be207dc7d98fa909a20c7c080861708e617f6226844b052917de76b82ef1ff50c1e1a3884c85cb1be437f874f0e6a0c1c14c821684a3079c340424d8206041c35f421b8eae1fd4346416781b6013c1a99091163d03ee02880e98a6a06c206dced502ea03ec06d827b009e0d4c03c8167181a26c44da8bd5193e2b6406387eb192a33d4383870b0df61b9444a8c8909a203a40438c77072e35c421985b5081903a626880e901da02bc214842f081e0e5c63b4167809e0d4c07d80db02ce09ec3f5821b049a156444a80af06a61acc35385d90ba619bc4d589af190e1464268839f0b6a1052126c6f91f32416a10dc3532121081e12883030499059e03c90911815036e0ba80fb009e0d4c03c8207043630345ea8b7d15b20cb406d81f9018e0d44398873502ce3e64141816b09621baa10dc21b06a60de418687eb05ca40543c08b7a84372cc42fb859117a1081e027835306720de207ec58b082103ee841804e81b7063c07d404f80f203f4186830b06420c4406d8af115ee013c0bd8aff06860bbc1a382070fce08bc1b4875d0df622545878d3509a20f8413f420781b6013c07e817b061e0c84185900715ee2bfc1a3807915e20bbc5908683050a222c4438ae906d21d6c3ae874f0df63e7c0fd81fd1f66040c0838fa91d5a186c30f85a8809f036c590807915e203f4185833906ee2b842fe80b70b9e2c742c8809504360a9c1518e391bca013c1034acd928e250c62883af15530e7c87240db9daa036a3dac44909a23ecc7dd8fa88b9f173c3da4a9d8b0a07fa549cfb31d2e0b561538fa8835718f434040db81fa036c0bd8079068634ac13f82270c1a3a5c76481d11e9617d453340db81fa01e419c837701b6303461e82f10355036e07e833906ee0c2c7838079207205d406d82f1171e2cf416a8a9e94df34d40bd4895865a131c084815a8be32da462890c91f2d0aa6197868d210e0aa22b8c4c902123f4a1b0c75d0a6106ae6068b7d1b2a063c6f281ab1d010d560c6858b046909be1a78cba841b0a7c057858b0e9e07dc11c40fd80f209bc59080fd041a05ec12a8079159908361aa820d06f2099c85f8ae081fb09bc03c8af115ee0a145908683065e17f4574834d01fa2bfc17783690eb61d743a786fb03ee3ecc2ac8109015e2c3c783827f0b5e439411d83a1073e06c207ec17506c209bc5748af701fa43b41ba8b1f14de0d3403c8af1050a429c58b857102461c243a2902105b90d861378ae90bfa2c84264807915e20cbc07e8b1f02ea43b41ba8275214e15c438386fb1f3e3ecc2ac8101054a04240578693161e162c65790e50cf61a041cf86630af909561b0825514ce1c9c12d8611063a04b414a426f9daa09ba10dc0b7043632c21f4c07907d1036e03c8be118722d1c06d8591031e410a1f4cb3d195a3022137c07904de05ec30683e9181a2f5461e8c65050a0d3419383690eb61d0483886530e4d0fa603c826f0c1a17c45f08c19065e34441b4875d0df6036c7d98559021202bc61584d11e0e0fa413f45f180f209bc30685f11aa917de03c85f7171d17c603c826f0c1a334413f85f1036a09bc03c860d1d911d7e1538e308be31a0c03c8b8f175a0a141978d1106d21d6c3ae874f0df607dc7d985590b5e0424057823b17824394296c059203d09be1378c3d00f2303417885f106ea05d429645f1a04e3ab2137c26f0be117de598818f209d09be07e826f21da09d41ba817500f22f841978b9f155217dc7a88621185630ec853867b0d0230cc3318cf50e0e1bec7d98101195e11d41cf857c8bef01e45f0832f1876429c6198cf50e0e0b7e37d8f9f1f660a947d4426f81fa05d413785f7050a3c1c1ba82df17a62a4c853834f0cf62f2432987238246136c16e907f02d11c0600b82948bef01e416f8b8e84df01e41788175171e2a7c60581b5018e3af41ba90a71806048c54e420d84de43ba07eced501fa185c03c85fd0bee09e43068ead204e083406d8c190df634443ae8e08841b01e40da8b8f050a08322fec07915e22b845748b2115ee0a140fc833319620d3434187008bef03f42f8d0ed0a7f0dd4829420d865e2cc47c2818f21321bf207ec0fd02f6083403c83610402054418f905701f21f8a106c0fd0c2e01e47ed827f0a7e2bc457f8b2115ee0cbc68882ef06d21a0c142875b0eba1d3c37d873d03ee156415485af041914fe03c80fd1fb609fc0bd81510c2e18346488a670e4e3f442dd85c50be217dc2fa85c90ca61824391853f181a2f5461e902721120d34142906f05b514fe03c860d0bfa0cbc29f8c191a2234841b4453f865e01e430682850a7e0d340da90710e8e1d1439d875f04a20da444a453f8d06236c5d685191a220da429f875b0eba1d3c37d81f7208e))) (q (q (ReplayFast.packedGroup 6 0x1e43e5420d8d061d747cf86fb0eb615647d98fa9041a31b2111c05107de08941848d11064e088c1aac36f0eba3c1c17782df18790c26112822300a20ba45e982e907de0d24156c32706de3c1c375875c844b059c0bd8167044601441f7822485570cb41554225975a0c2460c834d00f22fb4142836502a2251c63282ad18a2134411280c11a5a0c740a581ed025a12ec0cf85fd2025089603c8bed061230641428bad069a3194156822518a10ab62648683065a188444a81090df21bf4381874f0e7e1fd40fb82ac844b0c242688a670b7631943418bad18320d3403c8bed050a0d940a8832d044a1482184c2e918c50aae15588948553009c01080de85130d7c39985d30d55088e11183ef00a10a1e33287c68447059c0bd805104e6059c03c87d1044630345c78bed17c2302419a834d06de1d7437d870d016202d4127c33500f22fb45f08b8f069a0dbc3ae8f9f18da16342c7875b0e6e1a0c47f88fb14ce16ec605835503ee1d3c1258289050e16a2111c7d102ce01e4196822317aa319461e834d06de1d6c3ae87370e821bec44a8c8909a20d341b2815114ce1c9c2dd86530f06046c18e80c1044a093a111c7d1044508960fb874284471a0c196816700a201e43938653044612b45e982250ab23ecc05780b1016a040c61d8285069a318c1b7875b0eba1d043a7873d1f3e0b6c0c181f703fa0aa430f861b135a16a2112c32d0df61d741b58c6284471c9c341832d00f20d540fb8225040a088c25e86fb1f1e1d743f3828506120d1c40944bd8d7e1a0c1968fb3159a34441b7875b0eba1d3c7cf84bc90270d345d647e7973e178460c43558e4e19741b281511fa20c7c1aa829501f20c7406083ed034215bc0f8807f1f121a04057853704751f4603c85cb0f970ba460545cb858e05840b38a6705d204d418e80c1194216ec1968bd3135a26a463183490bc2172c3ad875d0e6e1bec375824f0ab23ecc73381fb016a040c03487d08b030d642c0416780a20ce41f7816700a21e0619c827121d91dae2c582368ecb17cc6044743863e17f425d473982720b9a399c5190c1e176435547318b76081a309c61308a20a52392c6fb1f3e1ed2256cc63095a30ea386c55918190d5628a802d05290ab6349835505591c062c685a88dd70b7c65046bf912a1f2c48c468d9f8a225232ac34107dd18ce16f87648c5b061c0f74607883605ca2f8c2df21b9178e2698cca8557042415544bd853e3ea2028ced500a112be2d58696895b0bbc605406d86fa01b2222c1eb0cf90f8604e814e860f04d470b429b837e0eba12dc38320662a9a0dfc4d5037d090e533825b03e704d418e40998b16427a028c30701322cc40288a8502f60d6419d8079167a13542e0869b0b6207cc38386fb112a2da43198aae83e733d45b890c5155d0266028809902f506fe2d886370d2d055e26a85c10d36167c2d8862c813302dc19883070676014403c8157153e2e3c06381f906b202648308731211d055e0ab830706760d6446d88d70d521a9c2ec85d30241055e028830706760d6435486a70b7617642e981f3037e0d440ab41f3818e055e42e885f024313542464051860e05d40ab8b3100a22d4c1a48079167a0cb41b78079167a22b4458875d0df6225426a8b690b5605440f9405182ae05d403c8b3d00a217c41748b7a80a30c1c0ba8157166209f45a9834900f22cf419688ad11620544704875b0eba1bec44a84d516d212ec2258051015e04845a382851a523ab4121874f048217642e98e1b1a7a106c3ef412186ca054425d844d026a05cc4d383a11fc2103c2cf85b10836183c67e405182ae0c1c0a88b3102ea2d4c5bc83491c121d6c03c8b3d065a1d7437d889516d2135425d844d0ec21b9413e88ad11622b840ae84ad00a22d1c142874f1bca0a6c090405186ba04d46f28173134e0304028805301d63a0477a842f00f50b9626a85ab07c1087631c869683e710dc1f0840d09760e841cf844b1cf612ba0abc5f302ad06fe0fc81bf0ed5055e0ba827d060e01e40ab8af100f22e3c47e890117da0d946058a670e4e16ec32e821d01820c740a583ed0ade07ca10ec1f9069202dc198807905ca093c40984d50e722ff43998639043a162c34b415782ea09f40ab8bad1e0e0bbc5e982e9173d0c36023814e837f02dc37d81bf095a42aa0abc17504fa055c18342e583f202dc19886ff0dca1cd487f429b80a2011c0f6415782ae0d241a68c19128605447728217861a1b4a0abc7270ca6299c2dd81f9016e0cc410b90ab02ae12b40df87390e861d7412780c1063a046c09a829b06d23eac60c421783f20d9437c86ff0e6e1cd4691821705ca0a8414e8d290e9d0a6e150829b1fbe085a172ce3919e20cac17241bf86621bec39981bf0d990c1e18381bd07d341e40bd41bf82ae0a7410b41bd860e05ec0de8b7d193e0c1c56c8d95037e3b545ea406d80da1c944ec41bf866207e40638351097a3e6439b907319ea093c61e8c950b760d4c80241bd9daa0c1c1f48a850bc62d1c1a78079167a2cc40de907916a617c4704875d1f36429470341bd966205ec5bc8b7b06b22a140638079167a2d1c142834f115e22ac19a84c90d0644048538d1b16e21c1c385870d0df63e7c366873b0ab23ecc0fd81fd040e02d408181bf037a1aec222861f0c361dfa222c6930b1e1dfc32a84450c0d) (ReplayFast.packedGroup 6 0x2abe1948591210238722d8c6c50f4d167e2d580f8824305440908a670e4e16c42cf85d904a90a6e07c87270b3e0a6a553c33b2055090e12187628c8716c4321869e953f0cb40ad485d822a41122ebc32710b912f61a084bc8413175c1044a85806e3a7a021c4c100851e6e193879a94fb0ccc3474a658662057242fc1150c82435442f4631822a18c242ec33110b9287e24f84a11909276e4d78961093625724d7c49f094225e23cdc79b02b926ae6cf81cf1d65140e063850293531bec2ac80af067a250e68282388dd71bac4e34921818e3b8a00ec7a509c9004e00e8013017d247e5e3849b179d23ee62b849b18bd217e19e87d10b4e0afc0d4885e91b7235c581849b1609235e250849f1619024e28c8205012522c62d590e6915f0cc40ad476b89861daa455c32711170dbc7db875c910f0c4c18582bc90bf0a3c2e347d1830e1f4242ec33516b102160a880849027130c3cf47e7a0a208a420847d1831208d23e5cefb1b4207647434783869238723b5c3270d791d96564849b15a11d361938aac8e8f061c0f84743830e07b239fc5cd21591cf6145872386be0b8a386c3270e030d2c1b746eb93fa09bc5014015802a004c06f46df9f220dba349c0750096027a32eca6502d1087e26c821f02d119361678ffe8c930a2c7dc4637968a42cc50f41dd8c6e193432481d103ba360a326c63703be07546c146499b0e075c73b46378c6e19240e681d91b05192676281cf1b6118de7498e7d03a6362a086c111021a0352308c32702b90b861708c5c8c1b04dc24a46099bae37922fec4c121b517de7d883708bcb276c52545218652336c86d450386a20bfa256ceb5059e3982241c34d20e10c26364837085c3126c62a424b857e1824373864884871d64273421d864a0ca44fc421789ae120a106c8951c3e09ba0e3c62f21ed055e1b284ac8243134c2b486970d3a1d3418585d90d5103e6269821c8133152404c859f0ad102660ab829b06161a9a028ced501f200944f08a05142e0d6435386530d6616ec04c8a2705e20a141a681b520e21d1c39d824b040e07dc0fc80c113ea0ce402889d1050a0c2452790a714b101460a8805102e502660128120806b12dc04c8034837b063c7454167866a1bec7cf855918da02bc3b540f98d6617642e98ed5004a295c5028121144e285c1ac86a71052209453189f502ce03e452d416783f20cb41a682850d0613242c8874f212a1be43f4820d054e3eca090d09d14b103e619d8120819f0aa4067851881b70b3c2f2405180a20c7a00fc01f038d014617080f8809f1b7c711402581b605ec028824306ca009475e8f07039607340ea8e8b05963c9a012c72706ca054402881cb01b6090c03c81bd214e0ba4306804f0d0e0d0425e8167004a3ab410b8e80809f0ba402881cb009d00960128521075d0b2e29a82ca804b140c6a385f70361007e012801f01bd09567df8e0e8487090c06d817a819f033c01480de848701440e581bd02ea09fc12182548b9738c472281d11c59148600d81b084ab01440e58079009e0d0412a40db81b606f225ec5b30c6e1a621f7c2a3054238f20dec05107de01e40de860d03960a04783421783a2073c77e8d990f5219e40a5814d1dee3c0c77d8e5b1c7211fc1538c02837b0fbc0bd835f037a085c256c1511fa23b921f7c359037a0cec1bc83ef00a103e607c829487df072c1aaced504f50a56308829486130d3c39142dd89a611ba16ac2a11d150ab62688ce281b7195406d42ab818e1dd214cc6170555086e195821105460a6410d40db80a20ab406d42b18676178a156c1cb00a1093e6d08da307923672118c1f906561b32106c32f0d2507be3108f5082cf3f441a089b082670d0418f40519daa059c0bd81ef00a208341a08b21061e299c1b2815100f22bc4196816715fe2ba444485e10d7e1d7458786fb1f3e156463680af0b1604ca106c5f302ce07bc57f8ae900f22bc4028827f041a0fbc590420d86920cb410685e0844f106c209413389a212f420a813302da04b41d090f083df059c0f7817a84470b547d941ef80a2088c1a083210616059c03c822703de2fb460682b100f22e3c5f683490be601e45fa8bed0d5216ec604842f06de3c743b086c50c0e17b40a58d5283df01440b38223044e07bc1a08321046234441aa423185d20ab41a48bd283df0c2c3538c631286251c185865d03de08c42da83ec846319744a18947046e06841f641ef861608c40f7856f07d9089e111830b0d5216ec02883410642059c03c8273044e2e3c5f68c0d18120d24158836f17ea1d743b0842f1f3e1b142f68fa90ac2185c3408c0a844f059c16e822300a208bc113822d04e60c2c35386530d520d041908309049e34441b7875b0eba1d0437d8f9f112a2f4c2568c3d19121e0c268811b097b181c20944ad80f212b461d85591f663ea4636828505b602c405a81030c3e186c64e89ad13521c0216ec05104460d042e5424f85d2344417482dd1242247c12742dd8d4e194c354828505de0da43ad875d0e821bec16e88950236181c209841109a20e0c4bd824e8613088c028822f044e08b4185816718c6250c4a3824f8d521a9c2ad85d31c6e15bc0f8814b0d02181c3264225834207ba111c16702f608940b3805104460fbc03c8c0d06122e3c1a4832706de1d7437d870d016202d412787648613)) (q (ReplayFast.packedGroup 6 0x30443468368837b19e42b5856f02b231a459185351e920bd41798c1118820b041458bb7029a2c8c14087ca82bf11740de415985ee15ac33c852f15aa15b40af853502b20aac3338c7b06aa297c0438c4105e230447e588d686ab160c64c866b18820bc460890d702f232342508b1e85570bdc2b586790a5e2b542b6815f18f6056429a85330ade297c04382ab0b06326433583551d8e364475f8457077a32347608475022640622c1c49f02f2327a1aacad518f631040da8bd9168e160c1aa90a88b073f2c6088a5f00262e040c780b71bb90aae17b856b0cf214bc56a856d02be31ec0ac853514be021c7a38e911b5e3f2c60882a7037b0534721415f943e3d2450f82ab0cf2146c2b685350a5e14cc2b7815905ee06f456a817914b610ac0af8582943f0aac33c856d0a6a14bc0ac82f7037a2b5450f8aab02f2296a555c4a1093e293452a90d70cd628741788a2c943f0aac33c85350a5e056417b8ad51d4607646e58fcb1f020a8c50e42ab82f20aaa443cedd077a3b3a3bacda9077a36aa155c6790ada14d42b5852f02b20bdc0de842f010e2b5401286670cca1dd4155849f143e30dc86b82f1180d0aae56a88d71f96009476a8175110e0bc45d28c3715560d4426b82aa91af36240e68d92910f130c6038be509ae13843d18f9904de05d455247758ad600940ac80870a6a14bc299856f05ee146c2c1cf4d1e9236dc7a18f351d2e12841de80451e7a0e5417684170eda37b47a787bf042a160c2cb41bd95aa1dd446b888716ca06f45fc477595aa290c329817902ea31dc56086670cca309c63a834f024609bc383870b0e121bec39d8745216a2d941338bbd018e06d412444ed9d3e371c0ec8f3e85ef2dc42b582f709da2c0c250877496e319e42b685350ad614cc0ac82f709da2adc5b88fcb0c422fda5b8c6790ada14d42b5853302b20bdc2768ab71f962fdc0bc8b1f1606126c6398f510cd60bc46124ab791b62cf422b8dd31d5607647a844ed85ee0564299852f0ad614d42b6867909da2ada59ecb3d1b7d2ade46d8ab708ea040486b8179163e13045b88bf7065e056c37d87a516f2139426b8b7b8cca31ca5bcc4290f312dc60bc8b1f093e2cc4043866514a12ade6388a49010e372c6388179163e127c3328c8089db0bdc2b584ed0eeb05e458f44ed85ee05642b7852f0ad614d42b686791f9613b455b8bff0eea2d1e13388d68eeb29245b58013031e02dc6ef44ed8ada01fc2b58175156e31c45e18a49158e10b41a880c709b21dd2265c4cb09d92ba65748f82963f009452b4ab78a6619e40e1c14d08e9004e00981c2910f0cdc443837885ef14d42978159163614d433c851b02b22c0c2c88b1f05ee2adc570ce971b6e073c7644ab796d236340e98e7e85ef19e428d856d0a6a15ac29785330ade0564581859115c2235c58f8ab704ce3f2c5a38b691cfe3aac22b82f7071a0e5456c803120310bde1b3876f03ea0bdc152814d1c5d0bde4fd81b505ed2da602281cd16d23bcc21cc71908ae10e41ca4b479d2e3d440228457072a1dcc360819b054e05347234ab78ad619e428d85350a6615bc0ac8b030b2205e40128ab7085612845a38b1f16420dec1de814d02962d4c20c82ed203200c41ca87730d822dc474b8f511c8e0a9c0cd4b7196d239447008e7f1bbe3aac717806903020a9407890fa96d3066c0e682a31de52d4e56c8edd039a3cf255bc56d0cf2146c29a856b0a5e14cc2b781591606158457088d704ce2adc58f8b5308ae11647558f511c9e07645aec14d1ba52d4e68584a4963f056429985351d323cd4562c1cd1d9d2ade012849b004a135c21884c109ca1e8c3d38f990d8a17b42dd8ac5176a33d45338ab6958b009426084e50f4a1bec562847495c316440bc8b5309822b844f784310cca2d7426b849b16b6134420a80af066a42bc0ae4ae18b222d4c24f84a115c22c7c5b4866516cd2da6268847502261054009809e95c327c457089f296a700944fa4b1f8b22021c6df8d8d1b6e374c022845705462c7a5a3cb3107ae2cf674c81d91e692cc66c68db7039a365a590ce9f1ebe3dec58e804508ae2c7e7058394963b3a7c7bd82a31e852c6e7a68ea7039a3bc2587c4571c21236e7a488db1d452c0e0ac853515ff3d2457dcea3039a3bb246dc1d91b9505662a1815891af0ce46fc415f87ae3cd20acc5610cf215b429a856b0a5e14cc2b781590a362bec57f8b0f02be115433288da82bf2c3c2608b03015e235c23a81010f3210a419a815f0dfe1b1488085ec9607105426888d79606199446b4b0f804a278257fcf631f022c3c7b186211e923a8c1b380452046066257dc6790ada14d42b585330ade05641b3851b160e2c7457f8f6316362c441c58ea31f023d243108afa96372c1c58e8aff1ec61154587cea31f023d24586c045209a2c167f1839495ff128424f8b1115c22c6257dd02320992ba67bf84571ec929d671a84f082b315bc2b686790a5e2b54585856b164614cc2a18b2108562ba453a8b1509a211d423781010892105458d80af09ae130c0ac8af19fd2138253acad5164212fc5858ae9164610ac1ac8667214e2bec58d84d709c21e8c7cc826f02ea29d2574c49f09422c6c58a8ae189a241a256cce9d077a3a62187c30f061610641314ad586761a62161c33d033a0b0a566c9931c3e05a2559c28b2081) (ReplayFast.packedGroup 6 0x3bd477d82ed077a3bda0cdc52f06d219e429a85a7035a06fc03d85330a360bd41798be50cd6301c7458f2b1e1e3c940ec8457077a066c24f8da709461c5a1c5cf0f1e4a0f3c78e4369835a06fc03d80a702b215bc299852f0ad614d428d867905020e4c2e883690716132c21787f714b5132e2768f2f07ae36b21c5c2f505e61a342658ab718020e2c618436986d2165a346cc0d071630f22e8c393037e01ec05385330a6a19e42e8814d0a2211d460082f508ea29342178e9f1e820a9c72045d18ad614bc29980a700f606fc1c983690fee17421c9c6790a6a15ac299856f02b201ec1408393156e09fc1878193037607344438eec8c4714d433c8fca872719e429a853300f606b428d85970cf215ac2b7815900f606b4140827f061e14cc29a851b07262b645a98887077a073479a45d1804a296a187c2010ade14bc29a82ed082e0c3c11d419b808a066a251c7050fae128c27884790f523dd21c9cea31ec63e047a4804505460e4a2cbcb3d11b60f5c6c68db71ba6011417a839389e238d40cd4369885612847bc41ad82b215bc2b58535041e06b41b48281032301ec2b785330a5e146c33c81911dfe073475c41918322063c10a85d10726165c78783cf1e49165e78d85971e15174685481d91b3636942cbc3950ee213c21c9c597072a0e4c3b78f230fae13c22cbcef5039a3aba1c9c3bd072a1dbc3eb84f11e2a0bb46f4436985023a2a0ddce991d56115c75141ad82b215bc299856b0cf206b47928f2b08ae3c3a0d6c20f050104466cd84571b4901ee0ac856d00f604440df8c4c822301ec2b7856d022206fc58541118cf2146c2b685350a5e14cc03d856f02220bd47a48f511e6a3d3474b81ef008a063c1c9876d0ede1efc3eb862309f6165a088c51b035a1b3c0dd8b0b05e6199c08841bb9e923d4479a8e9703de01142788771072506b60df8bf88223309c3678bdc80f7029c0ac856f0a6614bc2b585350ada146c33c81110d1a199c03d8aef0ba20bcc5ee407b8cce19e42b685350ad614bc299856f02b2029c088868d035a2bd41778f351e9a3a5c2c8807a835b029c33c856d0a6a15ac29785330ade0564088868d0a360bd479a8f511e9a3a5c1bd861b0b1a05fc0d687690f5e3b240dd86b708f20da235bc1cf0aa636dc3d48f3c8d1b146c333893115fa2f9c4968c1305e23cd47a88f4d1d2e186c2c681ad0ed21ebc0dd8ec88223044486b8c4315d216445a685a70c433b5413f45d19e6a3d3474b8591008a4152088c2c10202435c08883470b070ca47ea419383de3d22088c543032604421c5c28b176d064e7c386fb0eba1e942f0819305560da6333866518410aae24d87cc83273b545da4111984631bc1458ae9176e16445af40a782b215bc2b5856d0222029c5838c4905e6199c61240a78cf214d42b585330ade15b4053811103263f2c7b18b3d06d22c6424e82aa86d319ac57c8dbf07963d642488e6906ab0b3c76741938a6a19e405382c10326160c0c9811105ef14d457d419383260e2c08886790a6a029c160856d0ad615bc17b83691b960f041aa8af90b273dc42488e73059e3bb21aac2c706aa3ffc75143698cf214d47e580a685ef0f5c22b8b5c8557435c58841938a6a15ac2b78159014e044415590d716220bcc3338c2c822304440c942aba1ae314a0c9c6790a6615b42b58f49032631c40f7c5d11ea1044605386790a6a0b04299856f1e92044479a83bd07ae3cf480c8db6832714d486b80a78ad615bc0ac80a717de2bcc0c982f30cce2f8a0dec6fb1325064e29981930ad615b40538bf70a5e15bc7a48f35079e0ef41eb8f431e7a36dc17690e4832715ac2b780a715e605645f7856d0a6a14cc5ff8193037a17447a441bd97fe2fdc1798be30cd6301424e8afa832715ac2b680a717ee15bc579815917de19e417b82f317c619ac1b48c04814f19e42b685350ad614bc299856f02b206fc05381bd160e312417a819303de31c20c9c2f51ea20bd47a4862105561a245bc8e9703262dec23a8101161e135c8578f8685570bd47a641bd8cf214d429981bd0b260aaa310cf3505463a622c9c4750c42164c0a68b3c8c4311d40a688da8b2711d42c1c3d7029a2cc2155c5330ada14d42b5856f02b22c042c1859315f20bbc15545938ade15b429a85330cd6164c15182ab9e923cd41de83d70555164e29985351d463a6456c83d70f5236322c1c56f0ad6056458082f705de199c57c41bd8cf215ac2b78159037e029c0de8b01162218841aa8af905de0bda1aac66b06d22c620dec6790ad605640df80a7037a314c310835505e2306c3358c5b06d312747c043559e9212842a18c60837b19e42b5853302b215b429a856f037e029c0de82f51e920ef41eb82ab05ef19e47a842ab9b6e3a5c79e82a700ea391c024809e837b06f462982f51e6906f63108f631e66127417a82f118b619ac60d40a782b215bc299852f0ad614d42b6851b0cf231a459181bd05560bdc64690d71822029c3338c40814f2c8c17a832318f60d1c14283550eea36a46d98d87196a0f3c0c78d911b5a06d41b484190eb635f43a78585014e1adc3e1859286ab0f5c74681cf1d7d0bde63d849d193219ac62082f305ee021c52f42f79b52115c6da42ab837a19e42b6856b0a6615bc0ac8c6918f62c8c0e18c8d093a32643358c41068e0bcc0a68511064e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c38284a500c615dc0958e7b1d2e083c01b81cf1bfd013e03f8ded009e039c20c8f4281433a5c1ee8f0680ef00fc02a805b07c601fc76c90b7074a352c234406388aa116c1d280571c8d016e02a805b1e7a0f8c248405b8cf23d447a4805b08b603ea02dcec900b63a243e9405b80aa19e47a8803f0aae40ec02d877b1ca9016e03186db00b6388c78380771e8603940508ded02923a5c0f380f4829300dc6b5412b84520b12050c0e50066403c05181cb039e3a5c81b82c480ef100c5468ded0396403a02dc0770db60e0c0b6805b0396073c7838e97151a061c162805902563d0c107822903623d346f682970a46039c01986290172180c05085190412037a02dc06300b503ee0a38e4680ab0154783408f88fe129202dc147201a391a02acf351e9219e47a881591b6e232c3b986d50072016c0bf8f4300aa399c02f808f0116072c0738ded1d92073c74b80f58452346202ac17f1e863cd47a486791ea205646db88cb0ee61b543b48e050072016c01f85570ca6046c07a83f70ae615dc1d383851d92018402a8f4f083a388c072808a80ab018479a8f491ea2232c3b787d70e0a1bbc3b48fa5007214a40f78d4d1a9616ec2a6815f1d2e061c07d82970c5213ec30186050a320644723814900aa0ad41578589035e0c546a341919fe6042c25484c3001a135c397878f091103ee83280fb0456104207ac49101ea3cf20bfcf351e9219e47a881591b6e232c3b986d50072016c01f85570bf605fc2be81cb1f423b220bfcf351e9219e47a8815900b60f9c79e8db711961da470280f482bf073c34281c5041e08fc13d415980b619e47a481ef1e6a05647a8404787e6011a0acc52902be11e4764817f02b21dda0bfc7a9207d057e25285291a1505667f6838c8223154c71d40f59caa3b2202dcf351e9200fc2ab83b907ae0f3c6db8f431e0e011e0f5901c807f14cc03d804700b600fc79e83bd1e6900fe02d80f5008e00fc03d81590ade14cc2b585350a3619e456c827f050208fc1078111077a01140b284391ee904467ac8f67054606543888fa513b23b3a053cf5f077a3db202dc04700b600fc03d80a70ade14cc29785350ada19e424887a9022219ac0af83cf1d3e01140bf86011ffe3dea0bfc07b008e14bc299856f014e00fc2b684910222016c3d4866b02be0f3c7a1415f9cd23b3c0af82cf1e69057e7af842b0fee2bda088c0f500b605642b7856b04fe0c3c14040f5807e14cc29785350cf204443a5871302be3d347538f6501ea3e0a0afc56f00b619e428d85350a6601ec01f804702221d2c389817f1e1e0f3c0af417f95b23c3c1de80451e7a41347ba41118222011c01f807b0a6614d428d867915b23c3c1de80451e7a3dd421c904c81e73cd47b38e991cd203cc767415f9d1601140cb81991bd60bb458e41118ada124401f85350cf23af47328f071d163cac079c2cf05460be2068c62909ee40c2023cf250ade016c06881590a6614bc2b5827f050240641878047082103467b8856b0ade056401f80d10e223e94792827f047e276477640d18cf214d4299803f1ec6034407940f5808a4132079cea3008a3c1c8268f2281a314d42b585330ade056401f8f630502083c0b28ea280b714cc02d8f6300b6372c2b6807b00b63d2401f85350cf200e41e08ea31f02164c7ff405b807e01ec05385330a5e14d42b6851b0cf2016c06880f31ba636346db804508ae0a8c53a904c81e719e428d856d0a6a14cc053807b007e14bc02d8dbf01a30f2c1eb8e991ece3cd401b82a303321c4438b8fa50fae189427b8f5909223b3c8188e6880b7016c6e783d71ec9016e02d83cb07ae3cd47ac8f671d32124401b8e6906aa3ffa02dc5911b1a374c6df845702ca0114582403f80f614cc29a803f167a236c1eb8b30807f00fc17b805a807f016c2998535007e2b1474c403f8222029c068859100b601ec2b785330a6a15b428d8679079e0ef45908b5316d239fc24882ed0832105c0dd8ddf1c0239440348ea9007e0b3c123854d072a3f340e440d18a5e14d458d405b822201ec2998f491e6a0f5c6db807b0cf214bc7a485331e6a0ef41e7837b0d06029c2b785350ada146c0c98f431e7a3a5c7a68f5108321244176817f008a16342c8868b0d12388c73384171bda0e5403280a31e9e1da43568ec90dba1cbc07a80f3048e0344395805a822306fc03d8159033604440af8db7010e28e20afc111033606fc03d81590a6a236c0d68190822306fc0cd811102be01ec0ac85330cf207640e1862318ae2fcc24e82f118be19ac60e41d9822206fc0cd82f702bd06b6250849f18ae317c86b866b17e60bc460e415f82b215bc2b5828100f6029c0ac856f0a6614bc0af84111472011c21790191e5e3cfc1de8f3682bf056403d856f0a6615ac33c827f061e057c0e18c5682bf06b40ec815f1e8d07661de84571e7506b679884a10323150c63241119e0e066c0df807b02b214cc29785350cf23c940d6811116b2169c5f982f1183a19ac62f849d18ae070c6c282a31b49044629a853300f605640df819b1e4a06b4088862317e6063c1788e83183a0ef433587a91d09044629985350cf236140888190835b07641eb8e82833706fc03d8535035a0da40cd8f0705ea0bcc5a18b4b21ae19ac5b78b77093a3c920cdc36900f615bc299852f0a6a08dc1c5819b2152) (q (ReplayFast.packedGroup 6 0x34041ed82b91b01007e0188ffe801b00f400683b90922004c0e580010cf2155c00f8d791a023494019816f197d00ce16780331ffe34e41ee8d12803f0ee4006801f001a0ae41dc84911db100f62018de3080600041dc800d0922376466a86791bee004c0e582cf003e00c402c8fff1bbd007e01f86790aae0e9420083ff08d23e8c3e28021082e016a006c403002600340f58deb001a004c0f58ebd001a004c0f481eb003e00f4745401f801a004c0f586790002072c00f8f2b01b63ffa00fc01303d200560f58e8a801b19e400080130806072c024800d01f600cc00a81590e3d0056006840301f600cc33c803f0002004c0e58049002a007c1638fff0255005601980e900c201241dc83a520a2015c0358111054614ac8268fff0e2e1c6416787d705d602240708015047e07144ec84f71fae3dc200ac0f50796022c00a8e2681eb39cc714801582da005200fc00d080603ec33c80010026072c07483ff0092155c22a801f020200cc0308181077203d41ee806b054614ac8268fff0e221c5c16482cd059e07d43eb82fb09e218a4341832909fa18141b7875b01ee1ab4052874e803f115401986790092004c0e580011f460444152801f09de13dc31487db0d82052200fc03300c2072c81881c5047e05fc1e58e6d02be0224070801f1c4d05fe01981cb1ce6057c04480e1003e38a20afc03303961b440acc71302934134095c06b03ce03d2088ce4d0796392a07dcdf5079637ba074ceed07963b72006c679009200fc00080130806072c1dc85571b9635ec6cb8dc51b4e0f7403582a30a5600f4074819905920b3438887150e2e3e9436c86ef03ea1f5c4ec82fb19820034120832720b100362008dcf042a32fc214800d1afe015c82f400d807a116c18d84f1001a17841d980b8803f05b400f40e996123962024cf811ba60f2c7ba40138026012402b804d0aae0ee40748a8d2196369c07acf1707963c92074c3b92196024e04980e91ee20f1c7bc40e987960f6c7b640939b9637241e18dc480d7363475183cb1d39015687a81d3039a3632024c0130032006c01f8557077215f4000867900d601cc024804b00ee1ea432f866b0b8e024c212851900aa17e4104801502ea09e202ac2c108ea015478e8f0f07720f3c7c08e4d1d46164c151845d17bd01de02a8f6d1eb20f3c7b8406b802601ac01f8557077215f42fd804b006201dc02e40a785420a8c727408b9eea3b743268e6c80bb3c9402e8f1680ef00fc2ab857d0bf6000433c84911e563af47458e65059e01da035c03f0aae0ee4045857c802700fc2ab83b90afa004c0358073011717ec0458f0f01430f5c792408f9eb20f5c7b8408b807e155c2be85fb1b4d01ce0398dbf1b960f3c6e4407380e60f6c1eb8f5e80e73d8c1e98f7880d7155c33c803f0002004c03983b90afa0e94268806b1b963e047b884911dda39cc0e982cf011e022c21484131e4a04ac75180371ffd023e2fc8f2480d70ee401f8557002601cc03583db0117022c01f85570afa10dc78e408b807e0e9426885570afa000433c8a8d0bf23db47bd8413092204ac3008ee9150a3a7c0e98ffe80d700fc1d284d10aae15f400086791ba637142488d971b0201a41678da7151a01ac2fa84131ba204ac2a68d8d0546073417c871d202101ce1dc857d009e01cc1e183cb1b922a346d340739b960f1c21b8f78809f013c6e583c11ec5013e1de83cb1b7d004e01f85570026013c02a80471e4a01761de8f0e80ab01547b183bb1ef101561d383c3014d013e009803f0aae40647ac8f71079e029c0238f1680270ee40278013007e0e942ab857d000219e480c90171dba3dd46f780731cda0b3c02a889f00ba00f403bc1cd1ffd015626885570b5e3c5c54684128027013c1dc803f074a155c2be84030816004c02e889f01d204ac2ff879310bd004e02780550816000433c8013041e406480b8edd1eea3dcc0398523054639b40ca82cf0a39004e1dc801280c73c5c69c82b880ab0154000405f839a3af202ecd1305723a7202ad0191dba073474e812b1e2d013e1dc803f000219e4027840300aa0f0c02e805f1d3e04ac78e405f8806018c80b80731cde180402f4055807e100c1d38f250f2e1e4c211404f877200fc1d284d10aae15f4027807700aa013c7924077808e3c92027c3b90786013a02dc4d10a960952027c04f00b5018e0e68ee880bf0be43a48fa50dea3ba202ec29703622c7202dc03f074a13442ab857d1e3a01562fc8412809f00fc2ab84370af9000601f85571e92352c02a8001009e016c6db82b91e7a0f0c7a180471e0d016e2ab83db01e9013e00080551e92072c1dc855700b636dc1ed83cb1e863cf42018401083237b40278f4d1c4600cc02e80890da21c4c0cb80a080b707ac7834001800236dc02d814b1ccd016e02a8d4b000236dc15c8f3d007e3d2433c8f5107e2018c76485532035000602a855700b6399c02f808f1bda00cc03b808b0002039c0e580f59e862a3478340779e92016c73380771e7a11fc02f8ff0811f01547a4805b1cce01dc79e847f0cf23d4401f80f500c6023c3c88e0502223b2207ac0f500aa3d2402d8e6700ee3cf423f805f0aee3b24088877b0daa052474b812b1e0d03d602a84031e86014c7a4805b1cce01dc79e847f0cf23d4401f80e51e0e388c764840b02223d343bb87790a46) (ReplayFast.packedGroup 6 0xe0c1c28d4f01f603dc07481cb002a3d847be85251e3e07947a28ea11dd601142a981111bfe1c447d29031029639c2088c387042a37cc20384ba81f7101407480fb1f7d03f60a5801481f700541c2838302de353a07bc3851da60e1407b8e9b01d2005479c8f1303d63dbc0a5814d1cd639247c68fa70e4103de1c280e9002a079478940e98036008c1dc809f0029034678c83bb1e19023e0478f5b077e3dda047c3c507763d82045c63907060e1c16e4073935e265424e897e802b0e0c1c2801480d715cc1fa405b937a10c441c405980b60164031c063070a01ac6b783bd1ac501ae1c28383070e01dc27584ba80c70e141c18063085201da02cc383070a01ac039808b011e016c06883cf00b20f647ab81eb1e11034602c838507063d4c1ea8f6b03d63c42047c05b00b20e0c1e183bd07923d740f58f0a80b301641c28383011d022e045805b01a20f441dd83d300e60e146e18f6f03d63c4a068c08b00e601ac02d83851ed20f041df8dc71eee07ac78c408b870601ac7ad838507063d54039805b078a0f1c1c18dbd1ec207ac786407380b60ee4011801b013e01ac02d8385070601cc045808f811e36e41e18dba811f0f3c1de8dc08117371c1c2808b0776370a045c3831b7901ce035805b070a0e0c03980d10f4a016427383d3078e3d5202cc3d700b101ce02d888d010e20a2035c06b00e603a44bf4073885201ac03987a50df615640578f9f1956162c4c9838321ca207465888a50f5a1b243d386c50dca016c1dc80230036022c047809f1102021c4c58881213a35d448b88d3036a365a047ccab0b163ea41c283831a4e23cc152898b0aea3cf479a83bf1e95022e40e8cab0b163ea430b81010852016c4c2808b11020b0c47982a50f020dc449d408b8aca021c2f680ed0b760304357407380b6139c24f80e9131601ec4bc403786a200da035c05b00e6128404486bf0852023c03587a509ce022a02dc05d01d2016c4bf80738d7e022a02dc07300b503a61c183871ffa39e407b407b870a0e1c6a8405d81d201ec02d84c901f6139c272806b09b2135c07e843300b903f61c2838710ae18344bc40fb80b60e0c3d286fb1f3e156465580af0b16341a049c3850876024a079c385070e03ca07bc4d10c4d03d61c283830aee02741fc40f39aa2216a074c07b07063d7c219805a80c703a4275806281d30e0c7af4073887a01ca03dc07b00b5028604e857a80e71334039407b885201ec03984cd01161afc02e897e811720a403c890080f710a41c1808b00f602843d2408b88520e0c1c283f70116052c861408b89ae10a41c2841f0b9a2664218882280f710a41c1838507ea1324271807b011615cc02e80db81d2036c4cc40e98936261406dc431218d022e03d8429011601744c5408b8556267203dc42907060e141fa83f70a1a141c1c384930cca02742bd85cd0239016e1c2808b12c6205402d84290862024c4b3405b8116258c264838500b6139c272807b09b2135c4ae885112c204dc83a405b87061e9437d8f9f00b6264c7d481010c2e11d44ae808f011103461c180a18df63e7c2ac8cab015e03f2049c5cd083d023e37d8f9f132611747d4408b87060e1c266808b12ba11bc73c8ffc81171334031806b1ade3efa044c3831ec501ee22a84c100b6276c3d284e509b2430c09b885080e70e0c85e840f0b1601b605783aa80d7115c22c8d3280c70e0c6ac8fbe80bb0e0c1c384d108de1e6420786170b1643ca02dcf9f0df60e0c7d489930c2e040422d847512b901661c2838307b60f2c7a94057866616442608690809f29cc2b28ada809b0cd47e18caa8093060403640378862031c01b403d86961364378403986661644021403789b213041f5403389b2010a018c57f00f6155c2be401f8eba1d8c37d8f9f0eb2004e3588fa8801b0d643534003800219e400981cb001a000c00f81e91d9e3bcc7768e7f0a52115c586401f801a000c7678eed07ae365a00ac04f011e3712001c6790002004c006800303960ee42ab80151ece3d7c78781eb07ba013c6df8e991eb200dc2488fff059e39a200ac6790002004c0068003003e0ee41eb83bd002a12446e281eb00b9005633c800100260034001801f07ae00c400a81e9007900c633c800100260034001801f07ae374c0f58f2a802b19e40008013001a000c00f845707ae072c00a82a3006636040f58e64802b004c00a8d8c803f072c1dc85571ec63e047bc801f009e372c7b88039092239cc16780a11ffe0f74751401f83d63c92001c1cb077210a4039807703d207ac3d4849108f2007c79283cf1ece3a640798e690e920b3c03486f300063ffa00fcecf079e3bb2006c00d003e3bb477483c31dba00c469282b880630f6c6cb401f801a004c0e583b9000200fc33c801f012601340f483a500622c747bd84550066052c7374031801a007c049801303d63c94006801f0126004c0f583c300c5007e00680130cf200c400f80491ad235bc68983db03d232fa024c679001a00c400f801300923a8c0f38f24809319e40068031003e004c02483db1d3e079c78e4049857219e40068031003e004c6c6803d83ce369a019c2cf05f21d240198fa509e900c67c08f7b1af20f6c15c8dd2803f000400683b9092200c41678013039600fc151852b003e0e9422a82f900671d2c3a487d51f4a0342018ce6f1ce6))) (q (q (ReplayFast.packedGroup 6 0x3aea12cce6305a2394a023c1eb0aaa09642848047003240640c4802103160a2418f81eb05360ce42ee827e855f0094412429b83d6123a144ccb70841096612c835904fd099e34d84b70d4e3f440cc40938ab61a742c3809284b7161c2ae8088848f0ca43804245897e138a121c7e90fe63e647c7816b046f264c3d585588463156465580af0b16151a0fac4d90cba13820f7c6490ced005600a829a82430054090410d802a043204cc0150131071e00a81c6827f005409f41e9802a159a0f2c0150e65076600a8288839f005468641c9802a11f20e2c0150b8d070e00a83ec837700544d340d5802a0352069c01501a506c600a8362835b00541c8419b802a183a0ccc015075d065e00a859c828b005433440fd802a400207ac015217503a600a859a81a3005485c40a9802a3972049c0150919022600a8518805f0054017407380ea0f9412283b680bb08c43ae405986960c9c26186de808b1734245402d88621bc2014c035063d006e00a8239046a02a436340158052005402280890036267401687630eb21f32016c0450112006c06888670e1a0172014c0450112006c0688385070e125408d814510ce0054022808900ba0d2c10f4015808a022400d80d110ce0114044801b002a03a426c805d069600b41c284c300b200a40808f870df21bec7cc87a502d61394060819680530114044801b01ea03f40394015808a022426c8093003601741c28387092a046c2748f990f4600540148429028a139200ac015008a022400d896a832f10a421140d1805a299a02ec0d1008a05ec0a8805d1f7d06562188242832310c4273405b86b2016a0a2c04509860222088cfcf0f4901fe3d9807f039a3ada07ac5070a2a0e0c08840e99316126c4ce40d1805a1aca050c3590d49022e4d58e9e80ff3ab40e88efc805b00b40228088805b024c016407b86920dba035caf102b900b6016801500b201ac219897080d700b400a84d50322106c2ee84331f7e233440a8851018e33a202dc33b06f100b600a802d12d600a61c28383005100b6022801b011100a61fb850d0a0e0e141c180a107e9008e26181968037024c02c801b137a008c26a81908047024c03d801b133201644de808b130a126c26184d710c6008c01484e08047024c00d8023129601644de808b130a01ec4cc87a30f4a3e6437d826f09d22254491811b023a240a011c09300f6006c4cc8059137a022c4c2849b0986135c1b3817501d2225437d80291dbd006e00a807b00b6022c03581750046006c4ed8194804701ac02d817501a2022c261807b218e00a4045881d09c21e943d386fb0d8a22540cd863b1011006e07a81ad00d60d6402d833b06f205d4068808b098610c400d86ff0e161e9c270849b0332215a00dc43101ea06b402d806b02ea034404584c30d8a066c31d801b10ae06c4422401b8036016c045802d00d610c4362819b0c76046437280f5035a05d403d802d0046427476a8145029e01fc07680c7118a234c10688c28363126c0d7caf1112906b6035805b011601ec283802d003625e4442882308623c0408c88f90362225408486ff0d8a066c84e800d123a19e417885ca83371a0456a85610b1644042f44199a16a33d4452826711a501ae02d808b0986005403d819912f2257449d832709ae03d403588810f5a1b243dc836f122e0d2c17488568333016c04584c3002a01ec1c1819912c2276c49984d700d63d8c3d286fb112a3e1c0cd88ee8333016c04584c300f603d40d68941110a06640d786fb0eba1e943dc806b123a0ba406841af870622547c388f908b6116431d8f66835b126c0cc419b88ba18ec7c0419981ea024c3108f2480b7016403d89a3035a126c02d819b12ad016e1ac807b00b2268c24d84d70986024c02d883909c21e8c3d28f990df6066485a8175066e22fc436837919ea099c47241ad80b201ec4d184c307060e1c4c88063121a13447fe8191020221b454f86f91f3209bc84e892a8337016403d89a309ae0c9c26186bd0ca20d1c43682e91255066644a890c832f0c9c01e4195812606544b0885112ba205426b84bf09c21e8c7cc826f19ea244467d88cc832b0654416842d12cd0656218842b1029064e35c836c8127024c1b384dd19b906460a88fbe82ff0d9485340938b9a024c3598015126505be0e88e2a82b30d042d640898112056432a825a82cb0c2c81c415f912a41f42314159804a20a20a4c337210904ae31d833f057d0476145835f0fb9044623a864b01fb0e0c1c384d308e103ee1a982e281ef067416040f388621392074c3831296240c19b835900f605d41bc899901a2218c41680e90052138424d8063130900a61c28023005210a476a8e1281d31e8c3d28f990df633d485a88dd04ce22ca06dc7a51f3e2462035c4e309ca276c1c28383085201ac06d40d189b2135c079408f823613a2039c0731322270c24d807b134501ce1c189c300c71904659405d808a251c00a805d09aa255a022c435070a10848698023005205dc2ee80de802b018c022808f00e600541c18387029a3ff2047c385070e03f424a408980b226d2022c015070603a407b8045011e07ac068404581d2005402281eb01ee072c77d8eb501121c447d28e59029612b2044c38301d2005402281eb1e1a07a474380fb1e42072c0b28197041e40cc6f34045808a03dc1df8088808b) (ReplayFast.packedGroup 6 0x1a54041831f08a60e940b880cc81c3150c01289b708620c6c6f8409d859e00d619d823306ea3f4401a809d04d60d5466a409d848608cc1ba833b1fa200d455382bb0a12006413d80e1029a052c0f5809d057203ec154831b05620e94701842905ae0c441b4889704da204a188cd1719e6351469d87b71a850b5e05b889885530aa40c38ccd19860e1c13640e184662a9c13d824305520cec2e0803509aa1a6c65f8ca90e8e1004219850f0a12006401581870af20ac431d867902320b5c0708ce519b2338466b8cdf07ae40a216bc187199a332466983870f390b3e2a1817a857b130c7ca42bb8a8606240c5833b06ea0abc13b802911110ae60c581871fdd0a8e1aa8dea846706240c3833b0466022a121c15106ad023e04788ea8427135c19a84c106de222c29086bd003e040430b849f10fa11d41cb887a82fb187c30d84fe827b062c0c3833d0575028e19a809185e60db2047c06908aa150c47e8909120a0a8c04887a30f4a3e6437d808f11ea135c3fc817d014621041a5816b09d2019408f823681230a8c22a813d0122185c12185fc827b04047c380a30df204f44208f9911ea0d2c1af838481230a8c10986f91f320244047c391089219ac420808f092d084e1518455064e084c121c7f902fa1fa47cc80a3027a210447a834b09b205ac2748065023e090a151c4c3064e239c1a3852106de222c30b875d0ec6040437d8f9f0eb2084e3da8091812223d20dcc49f0f9902463e6849f195e23b2034c2a30a12145c3278327057201a44c68909112a1bec3ae87a50556267c048836d05de04f449340698056006408c806911e20c9c0dc88410146239c1a3888b0372210405188e7068e0c9c109836d003e135c0bf88f48483199409b8a9b0a4e33f2109c1b91082028c473834709860c9c179887506de1d8c3ac85210556116c47a81370cca12b4222814e83730c9c1a584d90287007c1b740698056006408c80688147062c36940698d7e062c051887d00d20b7c17787070f4a244c09e86d312ea214c3e6849f09d218744ac40698d7e028c43e8327031607fc0348aad0a62214c369891280d31afc3fd8683064e05f40c581870eb61d7437d8f9f1f0e15642fe8cab020e040c30f861b053e01a43698819122642d4058834711421d3c1b0858504ca16a446840a385ea07fc0518d151f0d028e17a86bf0ff61a0c193817d0316061c0838103057a3a5414f83710eb61d7437d8f9f0ab232ac03486d31032244c85a80b1068e1d3c2c281b880d33e643fd817d10a60d2c26c814302d61d3c03482410146084c54e42bd85ea0a9c2fb85fc83ff061c73b875f1d8d06e60da81b903fd0ae62a189b111fa1afc4bd409186960d1c4348091124d0a8e4df89050d7e261a150c4c9064e0dbc150852082bf110c0af42a18c2e1d7415c82c084231d6c3ae874f0df60844532414389b23b9a053c151014d02461ae818b02860242144c4c109c5097e218871a84bb130429040a786ca3f4204fc743014e052c1b188310296249404f831b0c11029e31685770e86072c0a6814b014d09662568efa80833c1c0c38e651d7a3a2c71f8069059e0a840208ff91ffe3cb433c8f2a814f029c33c8f071cca3c9475e8f2d1c7e12042a840a7830e0b0433d81870002000c47680a71d15063e0c7825d04b2396a12ec2d705123ab20c7cf050512398a02fc1871d16017c78340df86661644215804281170d6404540958316061c76582bc811706240c5808b06760252045c08b0b16063c06f88bb09920cdc44b8311030e027c2a188ad0d7e0e4c45087a509a2104c11e8429114e135c272418f8312062c04a40df8116027c6f58187042a3a2a04fc019004e02fa04acd39063d022e69c8fd101160cdc04a8807013e061c401814b031e03ec40682f11d2d027e19b8095100e061c401818f1b0a3a040e98e74812b1ffc1908831106a18b42bb85750a8605d4412882b10221ff42158032811734e47e885130a123ca42dc84371e52006401380bf066e061c04f87430116376c6f08de5039a21d444882a30129022e3a1818706aa022c0738d991b0a07346c7409f8a2614242dc80df0032008404f8027017e0cdc28481890a2e05340ba88c90c9e0acc12e83b3219e0aa212ec189030e03041dc825d04d9037e28985090b72006401380bf066e008428b81870c5a097c2ba864b02ea053406f83b304da0ee61dc8e9f07de3be21dcc7cf01c60fbc6f243b38032009c05f831b1ba90ebe2db83410fa10d5e1ab833b1fa106f60de875c86c3059c1b043a78eba08c637d8f9f04610e4e7cf86fb065e0b7c54940fb831603ea1c8c18b1ad90e3626784410b56104a1c5c09d0f910e1e66282a1198d04f609e8476870b136c0c5826f02d23fdc47343838c723e8a1b4c18706d20a8467b82cf1a050da667782cf19d50d8e0c5872284db210406388c084bf0624136862d0bde097a1aac0b710dd0c6e05b88b4861f16642a542fb8ce21a8a17cc64720590bde34184c50ea10bb61a586a112410bae24f842d09cd09862ee826085c7024c35342dd89ae0912168c6710cda0222166c4d912410b2605b85d521690b1e1948d3684b7135432181511bf6112c2128421058e096c233869e858f1094210825b0f310ae608081bc856b1bec7cf89931f761a3a0afc4c70212057a14dc5d90ba60222144c2d3059e)) (q (ReplayFast.packedGroup 6 0x126c49c41e586f60e0425f846083b3172417d41d386ca19d43f741d1934208cc4aa41c9839221640c887a50f5a3e7c36480570bc222a469a88d4839f178446a41cd87020dfc26c8fdc839313640e441cb86ca2a6a0e4c37f07021a0c26087510f4a0a220e3d02b10c1064e1c0837f09c6064c3d183010ea907160e28dfa83270e041bf8193060a3f720e2c44d013d070e70e88a2837b0e041be82171fd60b720ddc025104d05564c984c91db501de6fe844902aa054c03b813b076a41d203bc0771a5e00ba0d6c349069620fa0cdc8f72092266a036cca70b1601b4464419987020dfc259870f02d1065e194852106de116c0de418b874e1c320c4c3b11ee1061e06085dd10e505c619b8e3280e7157c039407f85161b9c03f903c82df3d2c6e681d31ddd059e1bf83810ea1058e19a804280070d6419d84d50005051621890b08007000c136413f80060ae209ec003038d0486001825a8233000c14d410d80060b42049c0030125006e001801a802b000c00a40fd8006048207dc00304a903d6001810c8133000c04c40e9800604fa06ac00303d1034e00181e481a3000c0ec40cf8006073a061c003039102fe00181c4816f000c0e140a7800606ea04fc00301a9025600180d2811f000c0d6408d8006066a045c00303310226001819680ff000c0a2407d8006434203bc00301f901a600180f480bf000c07440418006034201ac003011100be001802e8033135425740038032000c02f4019830e006400181ed029a052c03480410006006404f818703da053409e8035120901a600c80030c5900d600181871e0e0b5471f40278cca33f200cc06910f200d403e88910316006403b83470da621da00cc7ff0006006401380bf054501a60c3800301160ce40c482350b1601f4121889100da01a203ec07d006b00d43ff407d907601f443c834b1122150c44484d909920ca4290836f0426222c30b801f1106040486f887c80fb22440018189030e022c0348339015e08d42c583aa80ef0ca4001818706de059c3ae4069800606240c38fe50115015618b86a8808f01545704029839a3bba010cf4b1d92074474b40039daa150c04a82af008e01fc03e80a700520cf4116822f012a09fc05b8a670e4e023c1b28d5f011a01a40018a9b026e107483a40038a1e145c0c386770716143c28b867700420edc0018965102225b44af8b9904bd000e6af81870622000c0f88d770836020c03b408d830e2524407895308621afc1c989370f4a0ab411e84e7125e127c49e407d82f6011e04a807f0052061c1ba837704e207ac15780a70d52033c061807d008e0232067c7ff1122046443840b7812a01fc01480190042061c2a180cf06ee09c407d82af0296029c05b80c302c61ffc4488119911e00dc41d40cf8a86062c7ec40b786be3f4204ac5f300fe09cc13a809510f2231c40785130a1e142428b8187019e21240638e19036a243c1af86a91c0217d40b7409580fe09d4014854302f6029c19e822f045a311c034407f805201fc08c8377016e20d43fe880506a207ac34188030032061c0138d131a9602fc66a8095042a201a05bc11906ee0dd400c8027016e3f4405f846b19a902de03f85170a12144c28780cf02320dd41bb8171018e07ac41e8019004e02fc05b8cd482e333a47e84119859e01fe08c817102a200a403f895282e304640b88019004e02fc284817504f209f444e8e250a3e185c2c58437188e10441d29003129905c60ba880e82330d9c2f9827c81671364176407f86ea0ddc7e84049886200e2015c4c1058d00a601483750a862b5a014c02b006a01fc01481cb02320c841bb8341067e203c401827d100e08fc1b88831006a1d7437d88951032203c28780210316061c2a18639104a05ec2618f870da629940808103020e203405982d7195e07fc0248347050a0edc7478d3f042104660158d4b1fa100ae01a80290502203c135833b048609c44028fd10ffa200c25b835103f20cc434d8171005618e4418402b900e006401581871032046444a8109194a1be484d8cec82e300d40b84281806a0d9c140817182e220c203fc02900fe0b92140c80f0316201c177880d0da60b3a014c543050200d43ff818903160b9c1ba802885cf0a04053817a850300640138377068209e414080bf071a3472043c565010e0f7a149c66105260b9a18dc44b1bf506ae01f81aa862319ec001868084af0c9c2618650838f095c33385c50b92071c33d404582a20112171c4d1197905c619f817085af134c1c142bb86a61bb210dc5a3199d085610a821a830306042d44249869a0922111c32d0445011621b8044845708ac3f341e586be079210cc33304310ae616886a6855310b42188b0684db0b8c359423386b2429a0c9c19309c507ae0c4818b06b20c7a0b8c18b030e424a070c32706961364011836f01c63e7204ec3270212222a03fc019004e02fc13983ae806b195400c8027017e150c2878509030e135401a8d5f013a0b9425d80e11fea103c21980a70d2a05c413e807e82e300ac28b87e31ae6051c23a845281c313542a180351abe12ec284801901c210042e184670d2d038626a8543006a357c04e841302e21a6c18582e50976143c28480210056145c0c380e1214e114c46483b70842107c239807f813e15f403f82a282e3135425d85090032062401585170316) (ReplayFast.packedGroup 6 0x3e449f407d8376245407c891a8017028c00781bb017e194c193800b0a620bbc03e80f9131e0d1c32a81c281f3126c0de407d814601f44d040a3817e194c039800f001600040dd83350146135c49f8d411235028e19a8683000206ec261838106fa0dfc0aa8fdd0eaa1d4408081e90df21e8c3f4878d1f521ac44bb8915093e12241a380a312b6046c1f0887e817f1c9c002407385d20012007c00f00e600044aa8327001642746a0892880e70054002400f801e002c0028001037601cc26b893f1a12073a039c3350d0606ec261838106fe1d5437c87a30fd215642728691015e10a412d400f845e0012005c7630eb21d7437d875b0f1600140dd84c307020df41bf800b001e01cc53387270ca602fc26b84890eaa046c6b2841d063902fe002817f12ee225403ec4d5033501ce00283650376263c15582411341003e005875d1f3e1bec3ad800506ca06ec261838106fe1a0c7d489930eaa135c2f98241000206ec4bb893f132e116c0e4882080171d747cf86fb000a0d940a8822f01f2002c7d489930c2e040423a8dfb195e0e7c1d0831b089a027c08c80a7084e124467e400b8ec61d643ae86fb000206ec26189551342184426b81b9015e1394133896e800b01cc0dd84c307020dfc002800b10b207ac26b8865001e1d6c3aa8683050221aa007c073037600140058859093e213c43281eb0002212c193800f108e14c417782111085003e03981bb000a002c42c849f109e219426b81eb0002212c261838106fe199c00787550df203e415b81ed10d5002e0398865001601cc000884b064e428c0d6836e801f0dec1be8d651ab60f8c33f400b80e61d7443280730002212c0dd86fb1f0e00141be8665001621ac07c81ff10aa1a8c2a483b10212116c2e9884300823dd2005c0730002212c0dd86fb1f0e3e7c00283271f52116c3928854800b01cc000884b064e06ec261800b10b20014435800f0eba1d8c37d8f9f0eb2184434884e7015e162c2148413096a219433290a50f622184215884e801f01cc432807300162164002886b0002212c85181ec801701cc000884b0376130c27e800b070213e41be84d70f9a064c3d187a50f161bec24282171f0e0b4c09386f70fc2196a002c07700e621540df8843067e06ec00284e7001e213c21581c6800b01cc000884b037e210c0dd84c306f60e043d286fb0f0a3e1c22f81010c2e219415f8313214d0006039800102ea000c435400182ea06ec261838106fe1a0c0008fdd09ae01cc0028858801f0df40c4400180e600040ba800584662192000c00100e6097a000c6830376130c27e800f000a0e04279837f09ae126c24f815509661d4c0b387030fe61e942ac8fa909ca02bc30b842900fa1a0433d8001054a042c31482530fb101f64c488c912d101d6219806c80e706ec2618073039a1a0c1448837051206ec2618073039a1a0c14d8955060a0bfc06084d909c61e8c7cc90b3059a22f413088e280e706ec26c84c307020dfc03980750d060cd4259875302ce1c0c3f987a51f52139435882a3127209540dd8431103501d6039828903761364261898f093627044d081d1064e0d2c03e4073851201cc3418305060201d44e08289134206ec26c84c303a201f605f802d106d01d603983010d060a240dd84d90986127c4b780750e0e3e6437d87a302ba1394057826680eb01cc34182890376127c4b789c1060a13641bd816904de046c240892906be199c1498d57073a0342039c28903761364261838106fe12cc3a9870f0fe601d403986171f5201f413789c11252199c31e862f01a101f61bf83810376130c26c87530fe601d403986171f5212cc3878289134201f4274811b050e270203ec28906fe0e040dd84c309b21d4c3f9807500e6185c7d481d1138101d60dd84d909860dfc1c084b30e060a240808155153e045448540738376130c26c837f070212cc387828908ea0ab417e8327065a0cd40cc89551216046c0a4892904de268422487c7029e433424a807500fa150403942ad88ea0dfc1c081bb098613643a987f305120ab42c58cab072e402c4b78449093e2682156c1bb098613641bf838109661c0c0ae80af02ce1e94272842908110a8e1bf83810376130c26c84b30d921c0214dc1610a863572144c1610a8609e6001817a81f318e40dd84c30bc603e4185832102b6040413c847485030ac416742798a7209b61c780b684cf10a4464425f82ea216212dc58b081104fe2e9813e84ab41e44c1422d8376130c30b8041045a241a0d5c3590f2a02dc0d586a683cb4124367833f0c7612d42d2859904ce022c18986150d46172403441bf8376225408486fd0f0e0792061c06321ae19042a0867b0d02022c2ba85c504360b1205fd0a51375014e0a881bf086e0b9426a85ab09761034227845100a602fc0614243815e0b920aac38106fe05520ddc543135a150c0dd8099136508fe1af866f0d5508b611687890e06225211ac5c5061d08be09b82868377150c413807911fe08bc68488d9037625141a4836502a213242f082c70d7e1d742c5897d0df6134418d8dfb0c2211340578415038b0e7c1d08119038a029c8358cfc845f0b3c0ddc54320f206ea116c37b07020424232407789a201da10ac3b10866107a109c433194d08463208cb883ff2154250884e83db178441f41eb90b2126c42a41e9927e)))) (q (q (ReplayFast.packedGroup 6 0xca407d8149035a0dbc3ae8f9f02ce2f2c0598ace82cf015c0b38a82829305241a48bcb195a2cba0a4c4c1065209741b786170ec61d647c9888b16e604040c8845b03d62d9a07dc17b01de00140a48c97179a0d243938a6709820ca421885bb1c2a162c12e888b06de1d8c3ac819101f6116c641414981de05241b28d5f01de0014260832903760d241a38bcb171a2e7421886bf026a199c5df817319fa134406085bb03323854057858b044d06ee002832904ba222c1b7861702021d8c3ac81ed0322116c0f781bb03d60ba461441ef83d62efa0f6cc050d7e07ac64041bb800a0ca41b7875d0df6156405a80b10ec61d643b086c50eb61d044458101005609742918617086216340c8845b03d625cc5fd861b053e040c15281bb03d107ae0e2847483d3060416d41bb837616fc2a285ec829307a40a4834703a22e720a4c32904ba00ac445836f0c2e162c08081490eb907a619485e106921d7412e802b1116185c2c58101029107166fd844d06360d940e241bd828e029a077ced501dd06860de81c2824313646848ab081df03bc83c812083371bec69841878672066a090c005175631640908ab1059a1c1c37d8187216a2d420c3c005175631640908ab1059a3e643d187071f3e1bec26c80ef0b5e0cd42ac8fa90d6202bc6238c4e824317cc0774117885a42c207ac273044901fe19e8151051604d41ae81f31a8e03d403f40ef830e05d40778c93000a048456840ef82ea001401280ef022d02860da8207049216ec32980a0822f045c0b384d917962dcc0bec92102ab387c85a40ef86b21a9c136803f0d66427419c878106f2001401280ef179630d458c81b502aa3b241788c0481df16d42dd8335086205f40d080af045215640ee80ef0dfd068621881a10d01077e0ef908c8343130430b853d0d1e10443f887f308661b143ac85ed09ca159426c8ab8830f061c62e40fb89a2156c0a883650ba60c6c07d8677073e04d4303840c830f316c62c8005030e2ac40d08365000a31642188f1d0e4e299c13684330c0e105c01f8c4502963c5c79383cd049d068662d8c59000a061c5588365195a2d44218827f0e4e0ba4533826d182e00fc0d081f10296181c30041d1826a04720e6c4d90d960b320becb1715ce00dc5364001839a00040be41cf800208da0e6c0010499060600081808393000435a4011800200420e3c0010d59070e000877e837f00043d741bd80021aea0ddc0010cb106b61a583491521066e13a90ec83333e2c2ac4197868e2e720cac7a50f5a0b7c1844193850a120a0c6cd0f03dd062e214806c831309d454740bf8696136405f8e1c830f2eac01b8c5a81c30ca4059405981c201620bbc4d9193205145bb416789b200dc0248b2e8243325c01b8bcc822f2b3c21884c115060ccc2c886b30b763852005c7671f622132002c00b139e05dc00240f98eba020e37d861100fb02bc0074017897a09b2007c4d51f9216dc25d860b1fea104c041853d0b86005c229400581f22954529800b139e00145278d091406003c518811713e601f42f0875d0df6156405784ab06920b1c2c588ab0202097430b875b064e12c40a881210292285435f829f148a1d3c18d81f7023216240458cfc82931bec2ac80af067a0b0c13f894282433ed450a86bf1552291208bc00f14620d24002800b139e0d942558aaf20722942051c647067e045c04f8120800b0014527800b02ee273a00fc3490de100160a480050caa2952002c0a3001e28c40b38429066a01f452885e10856007c002416786920cd426186f08293002c4e78727001e28c40a48347144a199c5294149801e28c44f9800b139e052452a8157067e285426a88ab021203f452241498016273c03e8a5100ae1fd43648d09140617840ba8a3080fb002c2f989ce801f002c0ba89ce801701f432a800f09b2293c52a800b031628c2093c75d048d002e00784d90015003e52a800f149e05e4518834b024e280c5d3818702d5049e1d385e0801f003c52a40738df601ca007c0a3066a0d440938a51001e28c401188ab0bc209742158101003e185c51e8caf1489003e03e835914c6207c107800f0b1615a41ac86a713be01f40a48a25036a294c764808b05e200fc50a81559f6a06a40a681dc82934274529400f80020d441d58cab0fd21fcc7cc8f8f02d605a44c980650192003a093c4dd02c20fa203ec07d01f30264529407d93e62954264807d14620d2c5578a5101f2136452790a10462437450140f989920d2c5578a5101f2428450140f98696178405fc75b1f321e8439f407d93e62954198807d142a41e452887670fe21fcc3fa87351f1e264c051868306a207e410c829d0ead01f6198907914a21d9c3f487f10fe61cd47c78993020201f4051ced5140501f619b868306a207e410c874f031a4382039c001066a13244c9815d001f03c401d9034801705e45274005947a01b45224001801e002c00280010376130c4a7807300fa262409b8d73094220cc470896906923e541d88197116e12644e082151f9219c42e9822c80fb01cc0028151047901ce00581bb1336135c002883300e617cc4dc4073801600044a78327000a06ec261802d06923424470400f8016003c4dc8001129e0c9c00281bb1a1223841a4836f032a20ca007c5f30009002e002817f001e00040dd8073017e194c03e800b1272) (q (ReplayFast.packedGroup 6 0x27c408a81ea834f0d24193836f0ec61d640a881a7115604040bf80b7055605360a68a4c834f065c0cec17f09ae02da0cbc431064e130c00f414d8c8207aa085c10b029a060e2f98b90829b053403f80ad02de2f645d083470652130426b86bd0de200ac24f849b0852162c5dc8ca7178505362f98a0717b22ccc2608f93068e07445d0410b829a02b4085818309ae0d242f98c1109820ca438d802b0d7a10a4216858b09362fdc6538bfe821705341a4810b02de297c03f8a29032e066e0ce82a0832f0ca419e836704fe278c014875d012106163938365035a09b2085c14d067a02b4107834902de042c26b876b09360504646410b8bc21d7437d84c10692135c19486bd0936148401585230ec61d6c34188ab1126184414180b501621d3c0fe85950f7a1f0439786ef0ea6111c085417189361daa0a6c14d02e2060e2f98a1882e3053410e834902de0dbc3b1875902fe02dc1558141149105be7de808e829b17cc1a48151064e01ec3ae87630df61d6485a8b81098214844558617020205fc05b82ab03d62daa0a0c0dd00c504fe14281b504de048c0a040938696043202ac4b701260152087c3fd039103fe148810f01fd024e04986a680830764020404f846a3b34339804e8253081483b4121866a1a0c14281030c360a9430f86cd05b207f40c041118d8609ba086c4c9155d0046008810a81e3060c0c2874e81a3199c06840918692024202ec3350569011e1a482ef050a017402340eb84020d6c075406981e2073a027c66f011a01a402740e995ba34d45ec4085867a0214101835f051605446a381a9034e0234074903c81fb185c2fe40fb8222139a07ccfe90135021e217808681bb05440e240d586a605c2056c02101a9027e19882c88137130c270409789a603f2038c34906962a5a020c235067e01c402084b50d321694034810d1a9101c619f80410d350046377801080cf0cf4014404f867e191434c4047864a0daa014cf9f009d008604f907900ee027c1ac86a9027e1fac11981db00520ce403889e5008e025c0a5814d0136019c7d780ad0352144401040718bca065c0d48aff13c9013e83d819a8053027c2c0809f00520ce4876404781f20b2c023402983b600a410a80cd076210cc04f827503e205d40ea804f07ea0e6409f404f825201c2014c09f0caa01dc26183590d5216ec0ed817504ea07c42bf804f005205bc20d822b03b900a60f8865503b6027c13a817500ee0d6435485bb0986013c353866d0bb203ec2bf80f900520082027c2a901ba04840f7804f094217b42d884e683b71e0404f413f86b204fa0ebc24b0c6907561fd83f70a663832099c44f026505be0ba8aba81bb2b8c0e68a68809f013c0e68aec815b114405481ec80e30fc40388e5f082100a611082290d2641440258ff5015a0372010c021005207540ed8e7e81f305bc07c8db703ae3b22014c0291d49004e3838f990df63e7c3d1801283e308cc04f41ef95d6073453841ed8c260c7a07ac57501e9077e26982f883770d1c1a489fc835b18fc0bb409f801217cc04f419f912a292a05fc7a50f5a1b2405f41978caa292c0b2ca1b0d7e298209dc895141d04c653383650c0d027e26e817b0262059424a84b9096a072c04f813102ca125422784990ce204ea0b2c4dd02f6072c20e8a66827712d407d80bd02763fd4113816482ef00fc340413b9ae604ec54d416584360e8c01a413b86160c5411c823b033e09fa099c41f0fbe0462098c4dd094d04865728a6b162a00dc58840dd81ba125207dc5b50b4600d207cc1df02dd027e7e0809e81bb04ec06e40eb852204ca06ec131005d035632a80b6817705d4011c543004602dc0b2902a8047008c0128004801f0d940a8800f1bf602f405d844d01aa029a011c00501d6008c62d84c301f234d45b98f93068e03740f98c3481f30164567402381d602dc002843101f2342404c802281f3001421880eb01f22d4409090b081f329bc075c0b7000a03ac2188c5b17960c9c261805906923e54567836f16e6054407c40eb82ee03ac0cb800502f6130c0d68b2f102603ec7c941ad89863e545ba4197813202da075c177000a02dc0cb802302a2003c05780bb017a035418e80c101d61b8c37d84c30c2103ee18380fa832f02dc56b801682ef02dc04c8c5c82e716cc2d080348047008c56840bf86520b7c55640b78a8602fc83c8079192a001405f80b702ee05d456940bf80f2325462f817300f202dc5bb81970f7602fa0cbc079016e2ddc00282bd179d02fe05f8ad282e701e405b8005192a317c64c843116ee05dc261879f15a63e4c060834703e630da05bc543016d059e196815c816f02dc83c80b700f232540028c5f02ce09a402c8ad282cf01e464a800518be2f3c0b38ad309b20c9c17641678be602de05b8339075a01e464a8005098632642188bcf02ce0734569416782ea02de03c8c95000a32642188c5f016e34240b340b780f2325464c8c5f000a10c405b816780462b4a05bc079193601e462f8bcf06920d94455810102a2059c6038109190a07ac18d863d016d059e1b281499f6a09b2077c5051dc100c633d831100621a02059c58b1fe901e62a1807906ce03ba03cc17b1a1205ec05984c9000a01e46018d5f01de2f241a485e10a421afc3ae861718fe1bec4c9810103d503ee1a48196816733746af80ef000a) (ReplayFast.packedGroup 6 0x2eea020c337008202b424d84d9048a013e3d187a51f32224c137828b1745010650484d9166a012483c8bd68077009c2608007152e136446f8bb106960ca45d384e902d600ec01a86fb024d00ee1948142806b0194034815a804f009c0018bda805f136426184e30f463e641ac833700aa016c13d8035051603540d1873d028e04e409786e7005e082c04682ba806b136437590b3165e09bc5934027804e00d45ed8041179a126c4588bc4806b009c00380350136013c5ed401180760042027c2571756013c3d182ab11622ea2027cf9904de013c5cb409ba0c62a6201ac027000e026c26c80410069026e0208a98804f009c04d8bdb179a127c24d8bbb10ba2f1204dc00701362a5a01ac0351765026e12b8bb080a7001c0044027800e2a5c0138bda806b0d2c3b5402797ae077c0108bb1178a282459a84bf08620c9401e401da13a2e9200ac9c708622a52003c007002a00740ba8b86803b05d45d889ff09863c045d98027015a05bc26b801d175d009e4ff8b29195a17cc5d74017a16a2cd2003c007002a00d40138007002a02b42f9817517de2fc426184d7086213943d28f9f0df61e8c39b88e906ca005c5f98163132615647d4858d0b16163c01d80af0162014c5f4844305ee041430c872d07fa070c0e485bf018a01f60e08206804f001c00a8027006b05d45074027800e00542f9817516762fbc26184310f3e42c406084d703962faa003c175000e00542f98035022a009c085814100f9009e19e802680fb299c1b286a702a2140418d8118806b042c0c282e118aa28dc63384310046135c04d87a30f161e940a880e5006a030403e86e8806b0cf41b2831d023604b40a384870ca633f40678035057e06a4147811881cb33e4635401d886233e400e406b8f4a0aaa003c175002a17cc035810b000e008c26b8a3716ae319c02580490b16439c635406b802a17cc085800705c2008c51b84d721662d5a003c27d02160d940a080070c761c9c0bb826c800f074401184d7000e27b451a8a39145e015c24d8fe70489001e26b800709362d3c629804918ad001e2eb84c309ae01ac060816d000e10c412c8c1a800f175c26b84e110261e8c3d287a711362d145aa8b59169e1cdc37d86e5069a16f434181990886056c0768fdd016a02c40828007021d01ae26e8d7721d238846d080af01ca01aa085c02102ea17cc0bf81cb018202ce51b8b57013e319a051c4c10862058c272858b0f4a347c7fa409f8862204a042c559195602bc059408398ba127c625407f893642ca014c43f00d9009e0428fc6802b009c00a80291725014e06e90e48053009c00a8a09004e00540148655166a0d9c26190b51f261bec18183470be61e9404f8ba317ae162c0e9819121ce008c24d8bc48053009c00a815117b6130419483650be61a9c5eb8a67086216ec2ec8e150b222cd4010833d015a063426b871b09ca0d1c3d28ba31f3e02142fe86171ac1009e01380150052054450d84c3064e3e5403d8b410eba008404140278052009c00a8a1a806b395c0de82c08053028c00a802714c20d2401480ad0042135c19484c309ba097435e8617093e11b465c8a40805329841a484c313ee2abc2f98a5c804f005401380ad00520d2426084d7065200b435e85e10eba1bec24d871b085200ac2c58611015e10242f98c8a80530d2401484d702e2323a014c4d70692130c193876b031e1bc424f8ca3085216bc6538c7c804f0d241938015004e130401480b709ae00b47ca85f316fd00a61a4832706de1d6c39b8367026e072c2f980c104fa299c09885bb1e3a3ac42188b7e804f0d24193836f0eba1bec85a8b82802b005432a8026802b009c01480151e0227ea00ac367006a27a43c187630eb205fc01182ab002a284a01ac63b067e0d24455810105820afc1478a670e4e1b3c33185870a7600d2014c3670052009c218805301462c940bf802309ae42c2029c34906ce063c26b807e8053009c0148053140e07944fd40538052009c0518a1913d20d241b38e1d0ec6014c3ac859f00460aac50940a3867e055a014c0270052060c1b3817f0046079459990b50df61e941558015178500a6013802909860c9c7ca807b167e1d7437d82430c21012e0fc809e80530d241b384c3064e22ac7ca807b02021d8c0958759051a00a401184d705561bc421481e501462daa014c12b051a0c4c31d82c1026e053c02580a6804f042c0138029015a135c0a68a1d13f6130419483490d7a007c24f849b085228440368a12829b10c40cb8b950e360d1c1748b848053042c013802913d228744fd80571f621e0a014c10b004e00a45ca8cad164900a62188367069200a438d807f82fe008a014c3671da201ec3ae86fb216a2d0a013c5df004e01fc0a6819d03760ca41b7875d067a0d9c1508fad0051067619484c1015a135c2ef83670862010c272858b0f4a1bec7cf89a91f0e17f413f81010c2e03da0a6c027015a01fc26b8151033a06ec455876b0202126c0a6419d80fe135c0cb8ba5068e063a0cbc4d7032d063e26183270059009e0d3819d0982074401389e703762aba013c1d10bbe0d9c13e81a7033a10c401380b709ae1c6c0248347164d009e37081370cca009c0c785bb0bd62c9a0ceca0b166e10c40ce90b0834f0c9c0a8834906de1d8c3ac81a709822abc12e861702fe02dc26b82ab005a))) (q (q (ReplayFast.packedGroup 6 0x2b1a017c2971daa007400880071e02012c01a84d709c6014c3d286fb1f3e41e40174053a166275a025c2971daa001c26e817b006a0a5c76a8007138a004400e833706b20de47808a890096127c24d8a7f01062a02025c2971daa001c01a83350d06004400e84d7002a138c3d286fb1f3e3ea444989a50ab2264c65586170a460a0c53d80b5016204041a682c10d9a07f40618a810c3204140c08eec806b130c14b8ed500a600d414b8ed5003a0cdc1ac83790096127c24d809a818b190486b80c384a218c204dc137052e3b5400a83510022007426b80cd0662026c0888fa90ece185c34080c321ae079c31840c394760acc524409b949a020c521404b852e004401a81371daa00541a8801d09ae087c271811b02461e9408e9079009500d600890970069020e32090030c6100d609b82971daa00541a88011003a135c23c8035018641e4099849f093603b45ad8b6f064e0acc08880fc806b0a5c76a800709ba05ec14b80111daa007400a8367066e0d641bc827b006a126c041864104a2435a041c0e500c62daa01ac35102550046096801101060a5c76a801d000e026c01a40298d7a00a456d409b89ae049c4ea8029216500d614b80c50023130c14b8ed5003a00440968015010600d424f8142806b0a5c76a801d0022127c096801506a2020c08a845509ae05040a3401189860a5c76a801d09ae138c3d686c90f4a1bec00a8351043e047c3d182ff0196032404d812d0106115409c87830bae00d44578a6512a2004209cc351052e175c01a815b02ba22e4008409b825a020c14b8ed5003a04e4261849f066e00541a8811508aa135c04d8ab30c2e050c0a3cb83066a04447d4409b8986127c04d814386a2115426b80cd0662298452081110d221d9c2c582e314b9026e24f809b028333fc5b1413989860a5c76a801d09ae138c3d28f9f002a0d442818337010604b422a81391566185c0a08a7d14c105064fc880100a904e61a8821f0246140c516880b00a904ce1a884d70a06138c10f87ad02461b2431b878313d504b62a78083852e3b5400e84d708f2001c0418765025a42cc4ea412d852e031676a8007150d020e09b84c3052e3b5400e8479002a0d44062828b0106033403987cd043e1e943d6811b0df61b244578783020228dc19b81d6819b055467a4083898611e4041850313ed03161a884c308f204b406680c500e6087c0918a2a818b11e483c80c4819b11e409980cc818b130c0628502826f0a5c76a800709ba09e2066c0cd145504ce261847909ba048c10f80cd08d904b61a88479010604ae281821f024627aa014c49f15be00a455f412789ae27540a28ada82231fa43f98f991f1e044202dc42900b504460b480359f321a0c0b580f10069012e7cf86fb009642d43b38a28821f0c94557802d1499042e26084bf16dd03b65a7849b16a103964f889f713da126c06ac2330009033e1198a82819b136485a90b10df210c47cc8c9704de30fa041c08316e9031602c82e081372e0c5a481111f51020e24d8b6c80f301dc05b407389ba11b2034c08b0cf9012e516804b21622d2a032d0d90f49012e6208431145900be02b8cb113a5007603280ad000e009c029801d009602dc7808069005e0012034c4c300c60012025c337000a02dc0568a8320c2012a00ec01d00cb41e4029401d80a60074034402f89b2248438386fb216a2dfa00ec02109b2009c0038233000601dc2618079003a01cc0178a4902fa2daa017c077098608cc010835109b2018c4fb85e500ae00bc7d7814b00c90076010835109b2004c166816b14ba27dc060801d019a290203ccca300c62982039c3510a06205c02a406980a6001c11990790042000c56f89d5150e32b456d402f886612d425c802e80ab0cd402a4013866a004a032c7e90fe63e647c781690736264a031c4310399016e03680828063130c1a884d9043e0bfc271806501921e947cf803080ab136410f82ff09c601543d240318ece01ca017c0cd076212ec8048132804f00540188027170e061c0038015151613644fd8b910862130c272802f00b61e8c7cc826f213a2e1202dc0ad0061015637d8034806300544fd801500aa2e540188b8d164a00bc0038a8b09b201245c890b31c4a127c30b82b31711015600a8031171a009c5c38b25005e001c54584d905622e2c24d90b313f500c600a8027170e08cc017c0151725009e00a89fb000e0164545401d894200ea00ac053004e001c1ac802f03121e0400e8015212e02b402a805b1736018c32083970061015605680550555016e26b834f0246013e0278acc802b130405684d7002a139402ac7a50df6264c027c101029100760298027005e02b48458359031208cc0038bd9003a2a645058431069e048c26181f5123e04540a4402f80a6009c0038359151e08cc017807909ae013c81c827b00aa425c59389fd195a2e8202ac4d7069e048c5668101034a09b2027ca77138e42c481c8014805f08cc02784d920f200bc02a805b00d2282c59b814517b101a6158909d1735016e261826f0e0e1bec7808a0b21562cda017c4bf009e08cc02a849b055600bc3d28a0b1f9e2cda02acf01179d013e7808a988083135c03f403b8982015c21584de804f00ec0138007152e0cdc0208bc500aa2cd405684d90982013c0dc84e503162eea02aca0909b242c4214842d00da) (ReplayFast.packedGroup 6 0x9bc5d2909d17b5018e0018021016e020c04284c3012e018c5528079004202dc04184c300c62b7a04bc431004202dc26b84c300c613943d286fb112a2b2c0d58ade810b000c4eb8085143a01e45304085804202dc530909d0f0206ac516820d00b9020e83c8add14be130c281849b194606ac646407986b209b40d6800c80ef2c4403b8c2c809f0d441ac909714be1fb4027407782460282032c0f911290186261806080bb2804511805d13b9018662b88fb035d01761788351027d015e01386bf175101561a584c3093e06e405f805480a7009c35f8bc2809732340848c1080031a0c16f829f054e1b340f081e303f601840db800080830cb43d286330f5900f632a800280731304191803c802f054c0754015841e00e2008c297002900161a681e88007012c00284d90006005c2618097008200e4008907900a6339c21980af00da2d0c5c080c902cd014e83c8b6516c200dc76a8b2a80770e5c54f8167020202bc01d8caf0a6e014a025c00509b2000c00b84c30082134401c89f913de01b41cb842909ca1e9437d8f9f0095001600180170082001401c8a8900ea29fa00bc041002e000c03c401780ae025c01c801720f22dfa00bc1b90f463e6401c800500ae000c54387a50df60104215826f09a227dc5c18b4919ea0cd40198559002e162c05785dd082a082411f839f01a500e604b9079007100ee657905d0896192a01cc03b00ae010401c84d9000610cc0368ca3028a298202bc09703560102025c08500b900e601d84d90082025c032803914820514859907900ee012a01cc0650076025c01c9079216a1be47cc82cd09b2051476a8bb8807300ec04b804100ca0ac404184c3002228442688039027a08cc51080b704de1c1c37d8f9f072601740d980848073010401d809700ca0ac404184d109b228fc03b859100ae00e405b83ab0fd210a40578f9908121f7c13780ef01a22882041c4d91486051483c8c7a80cb00ec26c809700ca020c83c80df022e2972041c09700ca1a1c26183110c2e29f43f98759037202ea032c03b09b2045c032800314c10196020809706b2020c188403b812e41e402080050076000c03289d315ba147c2c5821280cb010400280030076019426b807880cb05144eb818b007100ee02080050006130c01d89d3157a10b407d849f00f100ee0018097000a00ec05b823300c900ee26b81451396127c01d406593aa32b456f4041812e41e4020800500ca2a044f88b6b0006042c0318ed51659019602080c100ca02cc06280970186033426c8097002227a45a18013059a173c01340b381660192062c01116821afc5c1406580ca030402080c516fe136425f89f701922252062c04100ca00445a040658182136425f8041012e0d9c0628233019e0cb444a80650df6126c3d280f316e5033e07280cd865a0192064c431215d03160088b3f13d2018c76a802681830014020801114f2025c44a86fb150e1e9415580ce8083025c83c80050082030456480c509b2051464540c58082292c060c041012e001400180c5018241e426c90b5028a1be47cc82cd1daa2f0a060d079018103164e680c520f22922062ca4d00ae1fa405d8f9904de427451140c1958e051426b8233158501060209079012d0106001804109b2030406280c90d7e051465140c98022051460740c5800600440b280c18082000c04b80c109b242cc061c49b017503060208003012e0044060832b046602dc24d80648183287450c80570fe61d64060404180060014008804113aa030c35f8ade81872a946568aa08083000c04b80050022030c1198041016d030e4eb86bf1391030615580d480cb12fc08480648007000c04b403b93a600ec4eb40bb846602da059caa7012d019626c806509c5027604e8c528157126c645409f95ba2b1c04d8aa0813b31a404dc0db0555025e002800880ff04bc07f405f80da2902025c01d192d01261a4809c800b05d40028151047a0014268836502a2004468480dd09760c6c226807f068600bc353804b012e299c21485d90cee04d4024404b8e7e10dc025840d0ce6017a04bc3650d4e09f45338f1d0bb20dcc098402f86ca00bc041c63d04d900be0a884d1097611341b281eb005e06f203fc0970009014e7fa8ffc8097142c14a80aa8093029c08983a1061a1f9201ac49f148100be08983a108e9007624f8c78800b001401a801d02ea315200ec01d09ae05fc05d401d800a00d400e8005006a00bc0a281750be6314a01acd09000a00d45258b6d09863e545e2403582fe34240038323000a02ec26b803513e22cb42618349005a17cc5b5403589ae00d426181451f2a17cc5e1403589ae130c5008349013217cc0878a48803b05d45a74005800a05d40e580c1003a05fc2f980b2803b00140e580c1064e0074003817f112a1bec3ae803500f62cd404f85f317ad00d6504878313ed00766b98005800a02ec26b82ab0f4a1bec44a801c800b001425f801106ce008c26b849b05561e9437d8895064e42cc5a0800700220ba43dd8b39167e0d1c01640058022001415587a50df600d40ba813a806b001415587ad0d921e9437d8011112a27a42ed8a0d05d2286a017c175145d00760ba80110046283c03f8b3a8023130c14b8ed5000e002419b804b006a0a5c0088ed5003a135c003835906f23c04017849b018a2734565804920f2)) (q (ReplayFast.packedGroup 6 0x9fc3668095036200a2006c00f004600741a3800d05e6066c00840098012002e1748000801300040ba80150046002400f8013003a00341a3800b0132003a00ac023002a0d141a3834d003a009c54740158012007c009800102ea00740868f01001d00262ef801300021eec04782e90042008c00c868302ea00740238fbd002900061f4801701323b54010800100f200841a8800f0992007c00e80930bc2004c2c185210eba040430b806701ee09fa000c017002a00041a8800f003e007404985f100110066007801f154e007c003802300323c04006401983ca0054142859f00320a6400d401f800a007a015c01d002a00840118011064602448608192803f150c00f40279daa009a014c1f704c5009e01380290a7d009e13a8026805309ac13b8179004f001401040258c7e05dc33d400180020142011c001144d00860008a04803f000452b401d800228ca00dc001148d005e00089d0802b000450b4013800227d2008c00113c1003e0008a5a801b00045198a2705de285a004c4c906521a0c3a6879b204a01343ad875d0c36187c2c6873701e21bec4c98103020e0a7c3a780a501721b5c0e3872b037e032c2df807c800f000452c40038002285c0018a5a800b000401240039232291a000ced50002001c0044001801217cc0048005001e00bc0008003015a003404d8683098634d419184d7002a003c5248053130217841a4875b0eba0104378825d005622ac39b86fb05d610a430f861b053e162c083810302ce31c43668129015e02c407181fd082216541cc87bd0116071c0df8cfd03821cc2000c00d0986000c69a800f005e000c05684d70026026c191800f1402205c1a485e1003e097401588ab0eba1d84214842b0c2e0a942c5858d0bce1ca451d879b0252000405789dd082215dc1cc8068801b000c007865502c20a5c00680e9069222ac017804a801b000c05684d7001e195469a84c3004200bc006843114160124526400d8646007c5e3891f00c90016004800d000602b426b800f0caa34d4261832d002e026c017809d0022015c49a843109ca010c3d187a50b1e16343a086fb1f3e0b7c54f81670d1e041c081829f0162186c1748c15069a00140908657024a068200bc00d0006003c32a80ad09ae00846348a39086200bc0304013898210c40ca84e4802328e404d8a2e801f000c0048013001e0042009c009001a006c001801109aa02b47e481590c2e004c64580ab02bd004e056801709ae0c8c2618011052e00b42188349068e13943d287ad0df61b241b882f5112a2f146178b1304ca004a00bca4b002e067a00dcc550006225405680178df601aa009c20120960d041b2815103e6005c06b80d90025003e010800e802705cc34f801b0c550026006800880233b5400e836502a20044009800d00060084011809b09ae083c0148031178a00cc1a38ba301ba37ec35380a3004e2f5a019c09b178a135c19784c1005a01045eb82eb0b5e084c5dd403189ae0cbc260868306921784016875b0eba1d8c16385210e361af437d861f0c3622ac0ae80f1020e040c14f80b101ce038c36681fd0b2a1ef439781bf038e1d541d481c108f601ba014c09b09ae13045048a4b0692010427184e5031600d200ec011002600340018021004601c404d832f003a00c40708029159100c602c8a968053135c260802d01c200a200ec09b13aa20bc525803900aa10a402f4011801a2ec40068013000600840118a370136315426b84d1003a2ad40a880dd1bf6028c63385af0021009e0a8831b01ba0d94268813500fe029c05e84150ce6022200ec4c10a06016c0e640138006003401080230026007453080271a6a2f6a013c32300f61d8c3ac82ab05d6323c63e832300f61d7437d8297098600ea00ec01314c2016456f4013801a31aa008c2130089003600685810005003601e81750006018c0068021016e004c013809b0022130426b8781003a10c427281630f4a1e9c2c6858f0df63e7c16f83930e5215644c98fa9044614b405a80b10202040c30b861b1e6a11d41ca8ae5119e1da40df81c70ac602040f1401d803a41e40d58052803b008405b84d70982009c04d832f00220ce483c8359152e2f5c5e284d10862139401987a30f4a1e9c2c58f990df61df4137855900762e8c0578bbb082a01fc24f838907420e7c0438aed04e208e418c82050152023439c4013804e026c50481ab1401003601880630982000c01080b709ae41e41ac801d213a09b43c081ab001a01e401f8013013e10c427285710f49004e26b9079006e031c166870b0e12004c39d874500ed007626b84c1067241e400e8adb086213940b187a50b161bec7cf855913263ea405781010c2e013c5518c1f057e06a414781190d65013e26b84c1086213943d286fb0ab202bc3d3877d02c6162c04d82df1592084c8728abf0712127c0438a7304e23bea00ec4c1006e07342818429003a01b4055403180c6000c01080b7009e00c402e89c900f2275202ec09b13aa06ac4e640318006008405b84d700ba00c484e81ab00f22834509801304dd00c605b882f006200d403a807280bb026c041909d0f0206ac02e4083813620bc525803100ea00d2027c021016e135c83c89d3010628640278a5c810741e404d8a5d03562922031c003004202dc26b907900c6282c5ec8a990862130c27287a31f32) (ReplayFast.packedGroup 2 0xa860004002907919b90006003800102ea002c0048001003a008c0018d75011e03d439380110ca60bcc012802a80070d94011801d068e0c9c0a88655001e1a0c006902506da185c3ae86fb1f3e264c080802f00060cf472b80f71f6a224c0338283051a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27235 : (runProg 6 (evenMask 217) (s27235,get4 s27235 0) p27235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h72 h76 h80 h83 h92 h102 h103 h108 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s27235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3989 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),(R Z4819 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1962 102),Z5636,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2891 u128 128),(R (R Z7094 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z147,Z4288,Z147,Z147⟩,⟨(R Z1253 u72 72),Z5215,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2199,Z5839,Z2199,Z2199⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R Z7501 u24 24) u92 92),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z459,Z4452,Z459,Z459⟩,⟨(R u29 Z1472 29),Z5369,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2506 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,(R (R Z7639 u24 24) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4657,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5504,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2680,(R (R Z6778 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3665,(R (R (R Z7831 u64 64) u108 108) u128 128),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4027 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1122,(R Z4839 u72 72),Z1122,Z1122⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),Z5666,(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,⟨Z2965,(R (R Z7111 u24 24) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z194,Z4342,Z194,Z194⟩,⟨Z1321,Z5243,Z1321,Z1321⟩,⟨Z2253,(R Z5866 u60 60),Z2253,Z2253⟩,⟨(R u127 Z3255 127),(R Z7546 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z529,Z4496,Z529,Z529⟩,⟨Z1500,Z5410,Z1500,Z1500⟩,⟨(R u49 Z2526 49),(R Z6426 u83 83),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3501,(R (R Z7668 u24 24) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z922,Z4687,Z922,Z922⟩,⟨(R u102 Z1756 102),Z5528,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2769,(R (R Z6822 u24 24) u108 108),Z2769,Z2769⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4202,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1160,(R (R Z4865 u60 60) u72 72),Z1160,Z1160⟩,⟨(R u102 Z2070 102),Z5703,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2988,(R Z7240 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z300,Z4370,Z300,Z300⟩,⟨(R Z1357 u92 92),Z5275,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2332 45),(R (R Z6027 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3328,(R (R Z7579 u83 83) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z555,Z4532,Z555,Z555⟩,⟨(R u93 Z1535 93),(R Z5440 u60 60),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2558 113),(R Z6502 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3572,(R Z7709 u92 92),Z3572,Z3572⟩⟩,⟨⟨Z955,(R Z4723 u60 60),Z955,Z955⟩,⟨Z1822,Z5567,Z1822,Z1822⟩,⟨(R Z2809 u63 63),Z6848,(R Z2809 u63 63),(R Z2809 u63 63)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4239,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1198,(R (R Z4901 u60 60) u72 72),Z1198,Z1198⟩,⟨Z2158,Z5743,Z2158,Z2158⟩,⟨Z3029,(R (R Z7336 u24 24) u108 108),Z3029,Z3029⟩⟩,⟨⟨Z354,(R Z4411 u60 60),Z354,Z354⟩,⟨Z1402,Z5322,Z1402,Z1402⟩,⟨(R Z2457 u16 16),Z6130,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3392,(R Z7606 u83 83),Z3392,Z3392⟩⟩,⟨⟨Z724,Z4568,Z724,Z724⟩,⟨(R u93 Z1593 93),Z5469,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2628,Z6582,Z2628,Z2628⟩,⟨Z3617,(R Z7748 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4794 u72 72),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1845,Z5593,Z1845,Z1845⟩,⟨Z2841,(R (R Z6959 u24 24) u83 83),Z2841,Z2841⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4000 u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1083 93),(R (R Z4823 u60 60) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1967 102),Z5643,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2921 113),(R Z7098 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z162 u12 12),Z4294,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u29 Z1267 29),Z5220,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2215,Z5845,Z2215,Z2215⟩,⟨Z3175,(R Z7506 u24 24),Z3175,Z3175⟩⟩,⟨⟨(R u14 Z478 14),Z4462,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5379 u60 60),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2510 113),Z6362,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,(R Z7643 u24 24),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4663 u60 60),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5511,Z1712,Z1712⟩,⟨(R (R Z2731 u101 101) u125 125),(R Z6799 u108 108),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4032 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,(R Z4845 u72 72),Z1133,Z1133⟩,⟨Z2030,Z5687,Z2030,Z2030⟩,⟨(R Z2970 u60 60),(R (R (R Z7157 u64 64) u108 108) u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4347,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,Z5253,Z1329,Z1329⟩,⟨(R (R Z2268 u12 12) u60 60),Z5954,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R Z7563 u64 64) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z534 u12 12),Z4507,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1504 29),Z5420,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2530 49),(R (R Z6451 u24 24) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3512,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3512,Z3512⟩⟩,⟨⟨Z927,(R Z4697 u60 60),Z927,Z927⟩,⟨Z1785,Z5535,Z1785,Z1785⟩,⟨Z2773,(R Z6829 u92 92),Z2773,Z2773⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4210,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1169 u24 24),(R Z4885 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2110 109),Z5713,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2993,(R Z7258 u108 108),Z2993,Z2993⟩⟩,⟨⟨Z314,Z4380,Z314,Z314⟩,⟨Z1362,(R Z5295 u60 60),Z1362,Z1362⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6050 u83 83),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3339,(R (R (R (R Z7587 u64 64) u83 83) u92 92) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z593 76),Z4538,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1555 29),(R Z5451 u60 60),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2579 49),(R Z6526 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3581,(R (R (R (R Z7717 u64 64) u92 92) u108 108) u128 128),Z3581,Z3581⟩⟩,⟨⟨Z962,(R Z4771 u72 72),Z962,Z962⟩,⟨Z1826,Z5572,Z1826,Z1826⟩,⟨(R u127 Z2818 127),(R (R Z6862 u64 64) u128 128),(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4246,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1231,Z5198,Z1231,Z1231⟩,⟨Z2171,Z5748,Z2171,Z2171⟩,⟨Z3034,(R (R Z7361 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4425,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R Z1410 u83 83) u92 92),Z5335,(R (R Z1410 u83 83) u92 92),(R (R Z1410 u83 83) u92 92)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6166 u64 64) u128 128),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3399,(R (R (R Z7611 u64 64) u83 83) u128 128),Z3399,Z3399⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4579 u60 60),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5489,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2653 u60 60),(R (R Z6626 u64 64) u128 128),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3632,(R Z7769 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z1031,(R Z4800 u72 72),Z1031,Z1031⟩,⟨Z1851,Z5601,Z1851,Z1851⟩,⟨(R Z2863 u24 24),(R Z6979 u24 24),(R Z2863 u24 24),(R Z2863 u24 24)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4010 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,(R Z4828 u72 72),Z1101,Z1101⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5648,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u113 Z2934 113),(R Z7102 u83 83),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z166 u12 12),Z4306,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1292 93),Z5229,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,Z5853,Z2235,Z2235⟩,⟨(R Z3182 u64 64),(R (R Z7515 u92 92) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z499 76),Z4476,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1487 93),Z5399,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2515 113),Z6382,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,(R Z7652 u24 24),Z3488,Z3488⟩⟩,⟨⟨Z895,Z4668,Z895,Z895⟩,⟨(R Z1735 u38 38),Z5517,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2749,(R (R Z6807 u83 83) u92 92),Z2749,Z2749⟩,Z3725⟩⟩,⟨⟨⟨Z35,(R (R Z4038 u60 60) u72 72),Z35,Z35⟩,⟨Z1138,(R Z4853 u72 72),Z1138,Z1138⟩,⟨Z2050,Z5691,Z2050,Z2050⟩,⟨Z2976,(R (R Z7216 u83 83) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u14 Z249 14),Z4352,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1342,Z5262,Z1342,Z1342⟩,⟨(R u45 Z2304 45),(R Z5982 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3319,(R (R Z7569 u24 24) u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z542 76),Z4515,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5426,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2550 113),(R (R Z6466 u24 24) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3527,(R (R Z7690 u92 92) u108 108),Z3527,Z3527⟩⟩,⟨⟨Z933,Z4702,Z933,Z933⟩,⟨(R u103 Z1796 103),(R Z5539 u60 60),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u102 Z2777 102),(R Z6833 u92 92),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4216,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1173 u24 24),(R Z4890 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2122 109),Z5733,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2998,(R (R Z7319 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R Z326 u39 39),Z4394,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1369,(R Z5300 u60 60),Z1369,Z1369⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6082,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3352,(R Z7597 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4545,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z5458,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2590 49),(R Z6542 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3591,(R (R (R Z7731 u64 64) u92 92) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z993,(R Z4779 u72 72),Z993,Z993⟩,⟨Z1830,Z5577,Z1830,Z1830⟩,⟨(R u103 Z2823 103),(R (R Z6880 u64 64) u128 128),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4258,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1238,Z5204,Z1238,Z1238⟩,⟨(R Z2184 u108 108),Z5770,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3042 127),(R Z7377 u108 108),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4442,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1415,Z5347,Z1415,Z1415⟩,⟨(R u49 Z2492 49),(R Z6187 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3418,(R (R (R Z7626 u64 64) u83 83) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u80 Z758 80),Z4584,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5494,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2670,Z6654,Z2670,Z2670⟩,⟨Z3639,(R (R (R Z7781 u64 64) u108 108) u128 128),Z3639,Z3639⟩⟩,⟨⟨(R (R Z1039 u83 83) u92 92),(R Z4806 u72 72),(R (R Z1039 u83 83) u92 92),(R (R Z1039 u83 83) u92 92)⟩,⟨Z1860,(R Z5605 u60 60),Z1860,Z1860⟩,⟨Z2870,(R (R Z7015 u64 64) u128 128),Z2870,Z2870⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4022 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1117 u24 24),(R Z4834 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2010 103),Z5658,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2952,(R (R (R Z7106 u64 64) u83 83) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z181 76),Z4322,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1309,Z5233,Z1309,Z1309⟩,⟨(R (R Z2240 u108 108) u111 111),Z5858,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7530 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R Z510 u78 78),Z4490,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1493 93),Z5404,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2521 113),(R Z6410 u83 83),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,(R (R Z7660 u24 24) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z907,Z4680,Z907,Z907⟩,⟨(R u102 Z1750 102),Z5522,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2762,(R (R Z6818 u24 24) u92 92),Z2762,Z2762⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4044 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1145,(R Z4857 u72 72),Z1145,Z1145⟩,⟨(R u103 Z2061 103),Z5698,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2984,(R (R Z7227 u24 24) u92 92),Z2984,Z2984⟩⟩,⟨⟨(R Z270 u38 38),Z4361,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1353,Z5271,Z1353,Z1353⟩,⟨(R u109 Z2324 109),Z5998,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3324,(R (R Z7573 u24 24) u83 83),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z546 76),Z4527,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1528 93),Z5431,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2554 113),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3538,(R (R Z7698 u92 92) u108 108),Z3538,Z3538⟩⟩,⟨⟨Z944,(R Z4711 u60 60),Z944,Z944⟩,⟨Z1818,Z5547,Z1818,Z1818⟩,⟨Z2782,Z6839,Z2782,Z2782⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4231,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1183,(R (R Z4895 u60 60) u72 72),Z1183,Z1183⟩,⟨Z2151,Z5738,Z2151,Z2151⟩,⟨(R (R Z3020 u60 60) u63 63),(R Z7324 u83 83),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z343,Z4403,Z343,Z343⟩,⟨Z1381,Z5305,Z1381,Z1381⟩,⟨(R u45 Z2386 45),Z6114,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3375,(R Z7602 u83 83),Z3375,Z3375⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4562,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5462,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2604 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,(R (R Z7740 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z1003,(R Z4785 u72 72),Z1003,Z1003⟩,⟨Z1835,Z5582,Z1835,Z1835⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z6931 u64 64) u128 128),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4270,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1248 u72 72),Z5209,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2189,(R Z5783 u60 60),Z2189,Z2189⟩,⟨Z3080,(R Z7492 u83 83),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z446 65),Z4448,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5359,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u49 Z2497 49),(R Z6242 u83 83),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3451,(R (R Z7635 u24 24) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4652,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5499,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2675,(R (R Z6706 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3647,(R (R (R Z7802 u64 64) u108 108) u128 128),Z3647,Z3647⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4811 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1868 u108 108),Z5615,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2879,(R Z7040 u83 83),Z2879,Z2879⟩,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3990 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1076 93),(R Z4820 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1963 102),Z5638,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2893,(R (R Z7095 u24 24) u83 83),Z2893,Z2893⟩⟩,⟨⟨Z148,Z4290,Z148,Z148⟩,⟨Z1254,Z5216,Z1254,Z1254⟩,⟨Z2210,(R Z5840 u60 60),Z2210,Z2210⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7502 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u14 Z465 14),Z4456,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1474 29),Z5375,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2507 113),(R Z6350 u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,(R (R Z7640 u24 24) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4659,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5506 u60 60),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2682 49),(R Z6793 u83 83),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3668,(R (R Z7847 u64 64) u128 128),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4028 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1124,(R Z4842 u72 72),Z1124,Z1124⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5667,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R Z2967 u60 60),(R (R (R Z7127 u64 64) u92 92) u128 128),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4343,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1322,(R Z5244 u60 60),Z1322,Z1322⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z5869 u60 60),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R (R Z7551 u64 64) u108 108) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z531,Z4500,Z531,Z531⟩,⟨(R u29 Z1501 29),Z5413,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2527 49),(R Z6430 u83 83),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3503,(R (R Z7670 u24 24) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z923,Z4688,Z923,Z923⟩,⟨(R u102 Z1757 102),(R Z5529 u60 60),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u102 Z2770 102),(R Z6823 u24 24),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4203,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1161,(R Z4866 u72 72),Z1161,Z1161⟩,⟨(R u45 Z2084 45),Z5710,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2989,(R (R Z7241 u92 92) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z302,Z4372,Z302,Z302⟩,⟨Z1358,Z5292,Z1358,Z1358⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6030,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3331,(R (R Z7580 u83 83) u92 92),Z3331,Z3331⟩⟩,⟨⟨Z557,Z4534,Z557,Z557⟩,⟨(R Z1552 u78 78),Z5441,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2576 49),(R (R Z6506 u92 92) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3574,(R (R (R Z7711 u64 64) u92 92) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z957,(R Z4724 u60 60),Z957,Z957⟩,⟨Z1823,Z5568,Z1823,Z1823⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z6849 u108 108),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4240,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1200 u83 83),Z5193,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2159,(R Z5744 u60 60),Z2159,Z2159⟩,⟨(R u127 Z3030 127),(R Z7341 u24 24),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z357,Z4415,Z357,Z357⟩,⟨(R (R Z1407 u83 83) u92 92),Z5330,(R (R Z1407 u83 83) u92 92),(R (R Z1407 u83 83) u92 92)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6138,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3393,(R Z7607 u83 83),Z3393,Z3393⟩⟩,⟨⟨Z741,Z4572,Z741,Z741⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5470 u60 60),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2635,(R (R Z6598 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3618,(R (R (R Z7753 u64 64) u108 108) u128 128),Z3618,Z3618⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4795 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1847,Z5594,Z1847,Z1847⟩,⟨Z2843,(R (R (R Z6970 u64 64) u83 83) u128 128),Z2843,Z2843⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4001 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1088 93),(R Z4824 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1969 102),(R Z5644 u60 60),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2927 113),(R Z7099 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z163 u12 12),Z4295,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1281 93),Z5222,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2229,(R Z5847 u60 60),Z2229,Z2229⟩,⟨Z3176,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨(R Z483 u12 12),Z4463,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1484 93),Z5380,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),Z6366,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,(R Z7644 u24 24),Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4664 u60 60),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1727,Z5514,Z1727,Z1727⟩,⟨Z2734,Z6800,Z2734,Z2734⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4034 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R (R Z4846 u60 60) u72 72),Z1134,Z1134⟩,⟨Z2047,Z5688,Z2047,Z2047⟩,⟨(R Z2972 u60 60),(R (R Z7162 u64 64) u128 128),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4349,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1330,Z5256,Z1330,Z1330⟩,⟨(R u45 Z2297 45),Z5958,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7565 u64 64) u128 128),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4508,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1505 29),Z5421,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),(R Z6454 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3517,(R (R (R Z7686 u24 24) u64 64) u128 128),Z3517,Z3517⟩⟩,⟨⟨Z930,(R Z4698 u60 60),Z930,Z930⟩,⟨(R Z1787 u39 39),Z5536,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u102 Z2774 102),(R Z6830 u92 92),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4211,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1170 u24 24),(R (R Z4886 u60 60) u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2115 109),(R Z5714 u60 60),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2994,(R (R Z7264 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z317,Z4382,Z317,Z317⟩,⟨Z1363,Z5296,Z1363,Z1363⟩,⟨(R u109 Z2356 109),(R Z6054 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3341,(R Z7588 u83 83),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4540,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1556 29),Z5452,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2586 49),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3582,(R (R (R Z7722 u64 64) u92 92) u128 128),Z3582,Z3582⟩⟩,⟨⟨Z989,(R Z4774 u72 72),Z989,Z989⟩,⟨Z1827,Z5573,Z1827,Z1827⟩,⟨(R u103 Z2819 103),(R (R (R Z6868 u64 64) u108 108) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4247,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1232,Z5201,Z1232,Z1232⟩,⟨Z2179,(R Z5750 u60 60),Z2179,Z2179⟩,⟨Z3035,(R Z7363 u108 108),Z3035,Z3035⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4426,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1411 u83 83) u92 92),Z5336,(R (R Z1411 u83 83) u92 92),(R (R Z1411 u83 83) u92 92)⟩,⟨(R u80 Z2476 80),Z6170,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3401,(R (R Z7612 u83 83) u108 108),Z3401,Z3401⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4580 u60 60),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5490,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2665,(R Z6630 u108 108),Z2665,Z2665⟩,⟨Z3633,Z7770,Z3633,Z3633⟩⟩,⟨⟨Z1034,(R Z4801 u72 72),Z1034,Z1034⟩,⟨Z1854,Z5602,Z1854,Z1854⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z6981 u24 24) u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4011 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,(R Z4831 u72 72),Z1105,Z1105⟩,⟨(R u102 (R Z1974 u101 101) 102),Z5653,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u113 Z2939 113),(R Z7103 u83 83),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z167 u12 12),Z4314,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1293 93),Z5230,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5854 u60 60),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3183,(R Z7516 u92 92),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z500 76),Z4486,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1489 93),(R Z5400 u60 60),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2517 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3489,(R (R Z7653 u24 24) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z897,Z4674,Z897,Z897⟩,⟨Z1736,(R Z5518 u60 60),Z1736,Z1736⟩,⟨(R Z2755 u38 38),(R (R Z6811 u83 83) u108 108),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4039 u60 60) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1142,(R Z4854 u72 72),Z1142,Z1142⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5693,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2978,(R Z7218 u83 83),Z2978,Z2978⟩⟩,⟨⟨(R u14 Z255 14),Z4356,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1343,Z5263,Z1343,Z1343⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5986 u92 92),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3320,(R (R Z7570 u24 24) u83 83),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z543 76),Z4516,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1509 29),Z5427,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2551 113),(R Z6470 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,(R Z7694 u92 92),Z3528,Z3528⟩⟩,⟨⟨Z934,Z4703,Z934,Z934⟩,⟨(R u103 Z1797 103),Z5540,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2778,(R Z6834 u92 92),Z2778,Z2778⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4226,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1177,(R (R Z4891 u60 60) u72 72),Z1177,Z1177⟩,⟨Z2133,Z5734,Z2133,Z2133⟩,⟨Z2999,(R (R Z7320 u24 24) u83 83),Z2999,Z2999⟩⟩,⟨⟨Z340,Z4396,Z340,Z340⟩,⟨Z1370,Z5301,Z1370,Z1370⟩,⟨(R u109 Z2361 109),Z6094,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3357,(R (R Z7598 u83 83) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4546,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),Z5459,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2591 49),Z6546,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3594,Z7733,Z3594,Z3594⟩⟩,⟨⟨Z997,(R Z4780 u72 72),Z997,Z997⟩,⟨Z1831,(R Z5578 u60 60),Z1831,Z1831⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z6882 u64 64) u128 128),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4260,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1240,(R Z5205 u60 60),Z1240,Z1240⟩,⟨(R Z2185 u108 108),Z5775,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3043 127),(R (R (R Z7382 u64 64) u108 108) u128 128),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4444,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1418,Z5348,Z1418,Z1418⟩,⟨(R u49 Z2493 49),(R Z6190 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3422,(R (R (R Z7631 u64 64) u83 83) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R Z776 u111 111),Z4649,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5495,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2671,Z6674,Z2671,Z2671⟩,⟨Z3641,(R (R Z7790 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R (R Z1040 u83 83) u92 92),(R Z4807 u72 72),(R (R Z1040 u83 83) u92 92),(R (R Z1040 u83 83) u92 92)⟩,⟨Z1863,Z5606,Z1863,Z1863⟩,⟨Z2872,(R Z7016 u108 108),Z2872,Z2872⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4023 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1118 u24 24),(R (R Z4835 u60 60) u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2013 103),Z5659,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2953,(R (R Z7107 u24 24) u92 92),Z2953,Z2953⟩⟩,⟨⟨(R u76 Z182 76),Z4325,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1310,Z5236,Z1310,Z1310⟩,⟨Z2243,(R Z5860 u60 60),Z2243,Z2243⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7532 u108 108),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z512,Z4491,Z512,Z512⟩,⟨(R u93 Z1494 93),Z5406,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2522,(R Z6414 u83 83),Z2522,Z2522⟩,⟨Z3496,(R Z7664 u24 24),Z3496,Z3496⟩⟩,⟨⟨Z908,(R Z4683 u60 60),Z908,Z908⟩,⟨(R u102 Z1751 102),Z5525,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u102 Z2763 102),(R Z6819 u24 24),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4190,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1146,(R Z4861 u72 72),Z1146,Z1146⟩,⟨(R u103 Z2062 103),(R Z5699 u60 60),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2985,(R Z7230 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R u102 Z283 102),Z4362,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1354 u92 92),Z5272,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),Z6006,(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125)⟩,⟨Z3325,(R (R Z7576 u24 24) u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z547 76),Z4528,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1530 93),Z5432,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2555 113),(R Z6494 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,(R Z7702 u92 92),Z3540,Z3540⟩⟩,⟨⟨Z945,Z4715,Z945,Z945⟩,⟨Z1819,(R Z5548 u60 60),Z1819,Z1819⟩,⟨Z2787,Z6840,Z2787,Z2787⟩,Z3799⟩⟩,⟨⟨⟨Z88,Z4232,Z88,Z88⟩,⟨Z1184,(R Z4896 u72 72),Z1184,Z1184⟩,⟨Z2152,Z5739,Z2152,Z2152⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7332 u24 24) u92 92),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨(R u103 Z344 103),Z4404,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1382,(R Z5307 u60 60),Z1382,Z1382⟩,⟨(R u45 Z2395 45),(R Z6118 u83 83),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3380,(R Z7603 u83 83),Z3380,Z3380⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4563,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),Z5466,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2612 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3614,(R Z7741 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z1004,(R Z4789 u72 72),Z1004,Z1004⟩,⟨Z1836,(R Z5584 u60 60),Z1836,Z1836⟩,⟨(R u127 Z2831 127),(R Z6947 u24 24),(R u127 Z2831 127),(R u127 Z2831 127)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4274,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1250 u72 72),Z5210,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2193,Z5784,Z2193,Z2193⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z7493 u83 83),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4449,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5361,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u49 Z2499 49),(R Z6246 u24 24),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3452,(R (R (R Z7636 u24 24) u92 92) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4654,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5500 u60 60),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2676,(R (R Z6730 u64 64) u128 128),Z2676,Z2676⟩,⟨Z3651,(R (R Z7816 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4813 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1869 u108 108),Z5632,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2885,(R Z7055 u83 83),Z2885,Z2885⟩,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3994 u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1077 93),(R Z4821 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1964 102),Z5639,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u49 Z2901 49),(R (R Z7096 u83 83) u92 92),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z154,Z4292,Z154,Z154⟩,⟨(R u29 Z1255 29),Z5217,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2211,Z5841,Z2211,Z2211⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7503 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4458 u60 60),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1476 29),Z5376,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2508 113),(R Z6354 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R (R Z7641 u24 24) u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4660,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5509,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2688 49),(R Z6794 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3708,(R (R Z7848 u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4030 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,(R Z4843 u72 72),Z1125,Z1125⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),Z5668,(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,⟨(R Z2968 u60 60),Z7129,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z4344,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1323,Z5245,Z1323,Z1323⟩,⟨(R (R Z2266 u12 12) u60 60),Z5887,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7556 u64 64) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z532,(R Z4502 u60 60),Z532,Z532⟩,⟨(R u29 Z1502 29),Z5418,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),(R (R (R Z6446 u64 64) u83 83) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3505,(R (R (R (R Z7672 u24 24) u64 64) u108 108) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z924,Z4694,Z924,Z924⟩,⟨Z1762,Z5530,Z1762,Z1762⟩,⟨Z2771,(R Z6826 u24 24),Z2771,Z2771⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4204,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1165,(R Z4883 u72 72),Z1165,Z1165⟩,⟨(R u45 Z2095 45),Z5711,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2990,(R Z7242 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z306,Z4376,Z306,Z306⟩,⟨(R Z1359 u92 92),Z5293,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2335 45),Z6034,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3335,(R (R Z7582 u83 83) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z564,Z4535,Z564,Z564⟩,⟨Z1553,Z5443,Z1553,Z1553⟩,⟨(R u49 Z2577 49),(R Z6510 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3575,(R (R Z7712 u92 92) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z959,(R Z4769 u72 72),Z959,Z959⟩,⟨Z1824,(R Z5569 u60 60),Z1824,Z1824⟩,⟨(R u127 Z2815 127),(R (R Z6855 u64 64) u128 128),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4243 u60 60),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1228,Z5194,Z1228,Z1228⟩,⟨Z2161,Z5745,Z2161,Z2161⟩,⟨(R u127 Z3031 127),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z360,Z4416,Z360,Z360⟩,⟨(R (R Z1408 u83 83) u92 92),Z5333,(R (R Z1408 u83 83) u92 92),(R (R Z1408 u83 83) u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6142 u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3395,(R Z7608 u83 83),Z3395,Z3395⟩⟩,⟨⟨Z742,Z4574,Z742,Z742⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5471,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2647,(R (R Z6599 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3619,(R (R Z7762 u64 64) u128 128),Z3619,Z3619⟩⟩,⟨⟨Z1027,(R (R Z4796 u60 60) u72 72),Z1027,Z1027⟩,⟨Z1848,Z5596,Z1848,Z1848⟩,⟨Z2846,(R (R Z6971 u24 24) u92 92),Z2846,Z2846⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4002 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1091,(R Z4826 u72 72),Z1091,Z1091⟩,⟨(R u102 (R Z1971 u101 101) 102),Z5645,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u113 Z2928 113),(R (R Z7100 u83 83) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z164,Z4296,Z164,Z164⟩,⟨(R u93 Z1286 93),Z5224,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2230,Z5848,Z2230,Z2230⟩,⟨(R Z3180 u64 64),(R Z7512 u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z488 76),Z4464,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1485 93),Z5397,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2513 113),(R Z6374 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,(R (R Z7645 u24 24) u108 108),Z3465,Z3465⟩⟩,⟨⟨Z883,Z4666,Z883,Z883⟩,⟨(R Z1733 u38 38),Z5515,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2736,(R (R Z6805 u64 64) u128 128),Z2736,Z2736⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4036 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,(R Z4847 u72 72),Z1135,Z1135⟩,⟨Z2048,Z5689,Z2048,Z2048⟩,⟨Z2973,(R Z7204 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R Z244 u101 101),Z4350,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1332,Z5258,Z1332,Z1332⟩,⟨(R u45 Z2300 45),Z5974,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3317,(R (R (R Z7567 u24 24) u83 83) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z539 76),Z4513,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5424,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2532 49),(R Z6458 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3521,(R (R (R Z7687 u24 24) u64 64) u128 128),Z3521,Z3521⟩⟩,⟨⟨Z931,(R Z4699 u60 60),Z931,Z931⟩,⟨(R Z1788 u39 39),Z5537,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2775,(R Z6831 u92 92),Z2775,Z2775⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4214,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1171 u24 24),(R Z4887 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2116 109),Z5715,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2995,(R (R (R Z7277 u64 64) u108 108) u128 128),Z2995,Z2995⟩⟩,⟨⟨Z321,Z4384,Z321,Z321⟩,⟨Z1365,Z5298,Z1365,Z1365⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6058 u92 92),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3347,(R Z7589 u83 83),Z3347,Z3347⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4542 u60 60),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1564 29),Z5454,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2588 49),(R (R (R Z6531 u64 64) u92 92) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3585,(R (R (R Z7726 u64 64) u92 92) u128 128),Z3585,Z3585⟩⟩,⟨⟨Z991,(R Z4777 u72 72),Z991,Z991⟩,⟨Z1828,(R Z5574 u60 60),Z1828,Z1828⟩,⟨(R u127 (R u103 Z2821 103) 127),(R (R Z6873 u64 64) u128 128),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4248,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1234,Z5202,Z1234,Z1234⟩,⟨Z2180,Z5768,Z2180,Z2180⟩,⟨(R u127 Z3037 127),(R (R Z7369 u64 64) u128 128),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4430,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1412 u83 83),(R Z5337 u60 60),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R (R (R Z2482 u108 108) u111 111) u128 128),Z6178,(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R (R Z2482 u108 108) u111 111) u128 128)⟩,⟨Z3413,(R (R (R (R Z7617 u64 64) u83 83) u108 108) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z755 80),Z4582,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5491 u60 60),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2668,(R Z6634 u108 108),Z2668,Z2668⟩,⟨Z3635,(R (R Z7775 u64 64) u128 128),Z3635,Z3635⟩⟩,⟨⟨(R (R Z1036 u83 83) u92 92),(R Z4802 u72 72),(R (R Z1036 u83 83) u92 92),(R (R Z1036 u83 83) u92 92)⟩,⟨Z1856,Z5603,Z1856,Z1856⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z6991 u64 64) u92 92) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4012 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R Z4832 u72 72),Z1114,Z1114⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5656,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R Z2942 u125 125),(R Z7104 u83 83),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u76 Z175 76),Z4316,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1304,Z5231,Z1304,Z1304⟩,⟨(R (R Z2237 u108 108) u111 111),Z5855,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3202,(R Z7519 u92 92),Z3202,Z3202⟩⟩,⟨⟨(R u76 Z501 76),Z4487,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1490 93),Z5401,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2518 113),(R (R Z6402 u24 24) u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3491,(R Z7657 u24 24),Z3491,Z3491⟩⟩,⟨⟨Z905,Z4676,Z905,Z905⟩,⟨(R Z1737 u38 38),Z5519,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2757 u38 38),(R Z6812 u83 83),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4042 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1143,(R Z4855 u72 72),Z1143,Z1143⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5694,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2979,(R Z7219 u83 83),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z258 14),(R Z4358 u60 60),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1350,(R Z5265 u60 60),Z1350,Z1350⟩,⟨(R u109 Z2314 109),(R Z5987 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,(R (R (R Z7571 u24 24) u83 83) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z544 76),Z4525,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5428 u60 60),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2552 113),(R Z6474 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z941,Z4704,Z941,Z941⟩,⟨(R u103 Z1809 103),Z5544,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u102 Z2779 102),(R Z6836 u92 92),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4227,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1178,(R Z4892 u72 72),Z1178,Z1178⟩,⟨Z2136,(R Z5735 u60 60),Z2136,Z2136⟩,⟨Z3015,(R Z7322 u83 83),Z3015,Z3015⟩⟩,⟨⟨(R u103 Z341 103),Z4399,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1374,Z5303,Z1374,Z1374⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z6098 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3359,(R Z7600 u83 83),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4547,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z5460,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2602 113),Z6550,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3595,(R Z7734 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z998,(R (R Z4781 u60 60) u72 72),Z998,Z998⟩,⟨Z1832,Z5579,Z1832,Z1832⟩,⟨(R u127 Z2828 127),(R Z6889 u24 24),(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4262,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1242,Z5206,Z1242,Z1242⟩,⟨(R Z2186 u108 108),Z5777,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3044 127),(R (R Z7489 u24 24) u83 83),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4446,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1424,Z5353,Z1424,Z1424⟩,⟨(R u49 Z2494 49),Z6214,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3427,(R (R Z7633 u24 24) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4650,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1640 80),(R Z5496 u60 60),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2672,Z6678,Z2672,Z2672⟩,⟨Z3642,(R (R Z7795 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R Z1041 u92 92),(R Z4808 u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1865 u108 108),Z5612,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2873,(R (R (R Z7021 u64 64) u108 108) u128 128),Z2873,Z2873⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4024 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1119 u24 24),(R Z4836 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2022 103),Z5661,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2963,(R Z7108 u24 24),Z2963,Z2963⟩⟩,⟨⟨(R u76 Z187 76),Z4326,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1315,Z5240,Z1315,Z1315⟩,⟨Z2244,(R Z5863 u60 60),Z2244,Z2244⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7538 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z524,Z4492,Z524,Z524⟩,⟨(R u93 Z1496 93),Z5408,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),(R Z6418 u83 83),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,(R (R (R Z7666 u24 24) u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z920,(R Z4684 u60 60),Z920,Z920⟩,⟨Z1752,Z5526,Z1752,Z1752⟩,⟨Z2764,(R Z6820 u24 24),Z2764,Z2764⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4194,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1147,(R Z4862 u72 72),Z1147,Z1147⟩,⟨(R u102 Z2067 102),Z5700,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2986,(R Z7235 u24 24),Z2986,Z2986⟩⟩,⟨⟨(R u102 Z292 102),Z4363,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1355 u92 92),Z5273,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2329,Z6010,Z2329,Z2329⟩,⟨Z3326,(R (R (R (R Z7577 u24 24) u64 64) u83 83) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z548 76),Z4530,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1531 93),Z5438,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2556 113),(R Z6498 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,(R (R (R Z7704 u64 64) u92 92) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z953,Z4716,Z953,Z953⟩,⟨Z1820,Z5549,Z1820,Z1820⟩,⟨Z2791,(R Z6841 u108 108),Z2791,Z2791⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4234,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1195 u83 83),(R (R Z4898 u60 60) u72 72),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z2156,(R Z5740 u60 60),Z2156,Z2156⟩,⟨(R u127 Z3026 127),(R Z7334 u24 24),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u103 Z346 103),Z4408,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1383,Z5308,Z1383,Z1383⟩,⟨Z2435,(R Z6122 u24 24),Z2435,Z2435⟩,⟨Z3382,(R (R (R Z7604 u64 64) u83 83) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4564,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),Z5467,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2613 113),(R Z6574 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3615,Z7742,Z3615,Z3615⟩⟩,⟨⟨Z1005,(R Z4792 u72 72),Z1005,Z1005⟩,⟨Z1838,Z5588,Z1838,Z1838⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z6948 u92 92),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩,Z3852⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4286,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R Z1251 u72 72),Z5211,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2197,(R Z5786 u60 60),Z2197,Z2197⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7495 u83 83),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4450,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1468 29),Z5363,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2502 49),(R Z6250 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3454,(R (R Z7637 u24 24) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z830,Z4655,Z830,Z830⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5501,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2677,(R Z6737 u92 92),Z2677,Z2677⟩,⟨Z3656,(R Z7818 u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4814 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5633,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2887 u128 128),(R Z7056 u24 24),(R Z2887 u128 128),(R Z2887 u128 128)⟩,(R Z3982 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3998 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1082 93),(R Z4822 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1965 102),Z5641,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2916,(R Z7097 u83 83),Z2916,Z2916⟩⟩,⟨⟨Z160,Z4293,Z160,Z160⟩,⟨(R u29 Z1266 29),(R Z5219 u60 60),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2212,(R Z5844 u60 60),Z2212,Z2212⟩,⟨Z3158,(R (R Z7505 u24 24) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z476 14),(R Z4459 u60 60),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1477 29),Z5378,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),(R Z6358 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,(R (R (R (R Z7642 u24 24) u64 64) u92 92) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4662 u60 60),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5510,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2708 113),(R Z6795 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4031 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1132,(R Z4844 u72 72),Z1132,Z1132⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),Z5670,(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,⟨(R Z2969 u60 60),(R (R Z7144 u64 64) u128 128),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z4346,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1327,Z5252,Z1327,Z1327⟩,⟨(R (R Z2267 u12 12) u60 60),Z5935,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R Z7560 u64 64) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z533 u12 12),Z4506,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5419,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2529 49),(R (R Z6450 u24 24) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3506,(R (R (R Z7677 u24 24) u64 64) u128 128),Z3506,Z3506⟩⟩,⟨⟨Z926,Z4696,Z926,Z926⟩,⟨Z1765,Z5532,Z1765,Z1765⟩,⟨(R u102 Z2772 102),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4207,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,(R Z4884 u72 72),Z1167,Z1167⟩,⟨(R u45 Z2096 45),Z5712,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2991,(R (R (R Z7247 u64 64) u92 92) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z308,Z4378,Z308,Z308⟩,⟨Z1360,Z5294,Z1360,Z1360⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6046,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3337,(R (R Z7585 u83 83) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4536,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1554 29),Z5449,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2578 49),(R Z6514 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3577,(R (R Z7715 u92 92) u108 108),Z3577,Z3577⟩⟩,⟨⟨Z960,(R Z4770 u72 72),Z960,Z960⟩,⟨Z1825,Z5570,Z1825,Z1825⟩,⟨(R u103 Z2816 103),(R Z6856 u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4244 u60 60),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1229,Z5197,Z1229,Z1229⟩,⟨Z2170,(R Z5747 u60 60),Z2170,Z2170⟩,⟨(R u127 Z3032 127),(R (R (R Z7352 u64 64) u92 92) u128 128),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z366,Z4422,Z366,Z366⟩,⟨(R Z1409 u92 92),Z5334,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6150,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3397,(R Z7609 u83 83),Z3397,Z3397⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4576,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1606,Z5488,Z1606,Z1606⟩,⟨(R Z2652 u60 60),Z6610,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3620,(R (R Z7767 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨Z1028,(R Z4799 u72 72),Z1028,Z1028⟩,⟨Z1850,Z5598,Z1850,Z1850⟩,⟨Z2852,(R (R Z6975 u24 24) u108 108),Z2852,Z2852⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4006 u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1095,(R Z4827 u72 72),Z1095,Z1095⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z5647 u60 60),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u113 Z2933 113),(R Z7101 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z165 u12 12),Z4298,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1287 93),Z5225,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2231,(R Z5850 u60 60),Z2231,Z2231⟩,⟨(R Z3181 u64 64),(R Z7513 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z489 76),Z4470,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1486 93),Z5398,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2514 113),Z6378,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,(R (R (R Z7651 u24 24) u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z894,Z4667,Z894,Z894⟩,⟨(R Z1734 u38 38),Z5516,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2745,(R (R Z6806 u24 24) u83 83),Z2745,Z2745⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4037 u60 60) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1136,(R Z4852 u72 72),Z1136,Z1136⟩,⟨Z2049,(R Z5690 u60 60),Z2049,Z2049⟩,⟨Z2975,(R (R Z7214 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z247,Z4351,Z247,Z247⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨(R u45 Z2302 45),(R Z5978 u83 83),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3318,(R (R Z7568 u24 24) u83 83),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z541 76),Z4514,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1507 29),Z5425,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2549 113),(R Z6462 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3525,(R Z7689 u92 92),Z3525,Z3525⟩⟩,⟨⟨Z932,(R Z4700 u60 60),Z932,Z932⟩,⟨Z1789,Z5538,Z1789,Z1789⟩,⟨(R u102 Z2776 102),(R (R Z6832 u92 92) u108 108),(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4215,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1172 u24 24),(R Z4889 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2121 109),Z5732,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2997,(R (R Z7291 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R Z323 u39 39),Z4393,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1368,Z5299,Z1368,Z1368⟩,⟨(R u109 Z2358 109),Z6070,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3351,(R (R (R Z7596 u64 64) u83 83) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4543 u60 60),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1565 29),Z5457,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2589 49),Z6534,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3589,(R (R (R Z7729 u64 64) u92 92) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z992,(R Z4778 u72 72),Z992,Z992⟩,⟨Z1829,Z5575,Z1829,Z1829⟩,⟨(R u127 Z2822 127),(R (R Z6877 u64 64) u128 128),(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z3837⟩⟩,⟨⟨⟨Z113,Z4254,Z113,Z113⟩,⟨Z1236,Z5203,Z1236,Z1236⟩,⟨(R Z2183 u108 108),Z5769,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3038 127),(R (R Z7376 u64 64) u128 128),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4432,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1414,Z5342,Z1414,Z1414⟩,⟨(R u49 Z2490 49),(R Z6182 u83 83),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3417,(R (R (R Z7622 u64 64) u83 83) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u80 Z756 80),Z4583,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5492,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2669,(R (R (R Z6650 u64 64) u108 108) u128 128),Z2669,Z2669⟩,⟨Z3637,(R Z7776 u108 108),Z3637,Z3637⟩⟩,⟨⟨(R (R Z1037 u83 83) u92 92),(R Z4803 u72 72),(R (R Z1037 u83 83) u92 92),(R (R Z1037 u83 83) u92 92)⟩,⟨Z1857,Z5604,Z1857,Z1857⟩,⟨Z2867,(R (R Z7008 u64 64) u128 128),Z2867,Z2867⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4021 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1116 u24 24),(R Z4833 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2009 103),Z5657,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2946,(R Z7105 u83 83),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z176 76),Z4318,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1307,(R Z5232 u60 60),Z1307,Z1307⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5857 u60 60),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R (R Z7521 u64 64) u92 92) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z505,Z4488,Z505,Z505⟩,⟨(R u93 Z1491 93),Z5403,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2519 113),(R (R Z6406 u83 83) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3493,(R (R (R Z7659 u24 24) u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z906,Z4679,Z906,Z906⟩,⟨(R u102 Z1749 102),Z5521,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2759 u38 38),(R (R (R Z6817 u64 64) u83 83) u128 128),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4043 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1144,(R (R Z4856 u60 60) u72 72),Z1144,Z1144⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5696,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2983,(R (R (R Z7226 u64 64) u83 83) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u14 Z261 14),(R Z4359 u60 60),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1351,Z5270,Z1351,Z1351⟩,⟨(R u109 Z2317 109),Z5990,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3323,(R (R Z7572 u24 24) u83 83),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z545 76),Z4526,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1527 93),Z5429,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2553 113),(R Z6478 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,(R Z7697 u92 92),Z3536,Z3536⟩⟩,⟨⟨Z943,(R Z4710 u60 60),Z943,Z943⟩,⟨Z1815,Z5546,Z1815,Z1815⟩,⟨(R u102 Z2780 102),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4228,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,(R Z4894 u72 72),Z1182,Z1182⟩,⟨Z2150,Z5736,Z2150,Z2150⟩,⟨Z3019,(R Z7323 u83 83),Z3019,Z3019⟩⟩,⟨⟨(R u103 Z342 103),Z4402,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1380,(R Z5304 u60 60),Z1380,Z1380⟩,⟨(R u45 Z2383 45),Z6102,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3372,(R Z7601 u83 83),Z3372,Z3372⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4548,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1582 93),(R Z5461 u60 60),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2603 113),Z6563,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3596,Z7735,Z3596,Z3596⟩⟩,⟨⟨Z999,(R Z4782 u72 72),Z999,Z999⟩,⟨Z1833,(R Z5581 u60 60),Z1833,Z1833⟩,⟨(R u103 Z2829 103),(R Z6920 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4266,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1245,Z5208,Z1245,Z1245⟩,⟨(R Z2188 u108 108),Z5781,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3049,(R (R Z7490 u83 83) u92 92),Z3049,Z3049⟩⟩,⟨⟨(R Z429 u13 13),Z4447,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R (R Z1436 u12 12) u60 60),Z5358,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u49 Z2496 49),Z6238,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3428,(R (R Z7634 u24 24) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4651,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u80 Z1646 80),Z5497,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2674,Z6682,Z2674,Z2674⟩,⟨Z3644,(R Z7797 u108 108),Z3644,Z3644⟩⟩,⟨⟨Z1042,(R (R Z4810 u60 60) u72 72),Z1042,Z1042⟩,⟨(R Z1866 u108 108),Z5613,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2876,(R (R Z7035 u64 64) u128 128),Z2876,Z2876⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4025 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1121 u24 24),(R Z4838 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),Z5665,(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,⟨Z2964,(R Z7109 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R Z190 u72 72),Z4330,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1317,Z5242,Z1317,Z1317⟩,⟨Z2247,Z5864,Z2247,Z2247⟩,⟨(R Z3209 u125 125),(R (R Z7545 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z525,Z4494,Z525,Z525⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5409 u60 60),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2525 49),(R (R Z6422 u83 83) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3500,(R (R Z7667 u24 24) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z921,Z4686,Z921,Z921⟩,⟨(R u102 Z1755 102),Z5527,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u102 Z2768 102),(R Z6821 u24 24),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4199,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,(R Z4864 u72 72),Z1148,Z1148⟩,⟨(R u102 Z2068 102),(R Z5702 u60 60),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2987,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4364,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1356 u92 92),(R Z5274 u60 60),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2330 45),(R (R Z6026 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3327,(R (R Z7578 u83 83) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z550,Z4531,Z550,Z550⟩,⟨(R u93 Z1533 93),Z5439,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2557 113),(R Z6499 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,(R (R Z7705 u92 92) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z954,(R Z4722 u60 60),Z954,Z954⟩,⟨Z1821,Z5566,Z1821,Z1821⟩,⟨Z2794,(R (R Z6847 u64 64) u128 128),Z2794,Z2794⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4236,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1196 u83 83),(R Z4899 u72 72),(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨Z2157,Z5741,Z2157,Z2157⟩,⟨Z3028,(R Z7335 u24 24),Z3028,Z3028⟩⟩,⟨⟨(R Z347 u72 72),(R Z4409 u60 60),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1386,(R Z5310 u60 60),Z1386,Z1386⟩,⟨(R Z2456 u64 64),(R Z6126 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3385,(R (R Z7605 u83 83) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4566,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5468,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2615 113),Z6578,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3616,(R (R Z7747 u64 64) u128 128),Z3616,Z3616⟩⟩,⟨⟨Z1009,(R Z4793 u72 72),Z1009,Z1009⟩,⟨Z1844,Z5591,Z1844,Z1844⟩,⟨Z2840,(R (R Z6958 u64 64) u128 128),Z2840,Z2840⟩,Z3854⟩⟩,⟨⟨⟨Z141,Z4287,Z141,Z141⟩,⟨(R Z1252 u72 72),Z5212,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2198,Z5838,Z2198,Z2198⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z7500 u64 64) u83 83) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z455,Z4451,Z455,Z455⟩,⟨(R u29 Z1470 29),Z5368,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2505 49),Z6274,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,(R (R Z7638 u24 24) u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4656,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5503 u60 60),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2679,(R (R Z6763 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3661,(R (R (R Z7826 u64 64) u108 108) u128 128),Z3661,Z3661⟩⟩,⟨⟨Z1065,(R Z4815 u72 72),Z1065,Z1065⟩,⟨(R u102 Z1961 102),Z5634,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2890 u128 128),(R Z7082 u83 83),(R Z2890 u128 128),(R Z2890 u128 128)⟩,(R Z3986 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27235 ok27235)
