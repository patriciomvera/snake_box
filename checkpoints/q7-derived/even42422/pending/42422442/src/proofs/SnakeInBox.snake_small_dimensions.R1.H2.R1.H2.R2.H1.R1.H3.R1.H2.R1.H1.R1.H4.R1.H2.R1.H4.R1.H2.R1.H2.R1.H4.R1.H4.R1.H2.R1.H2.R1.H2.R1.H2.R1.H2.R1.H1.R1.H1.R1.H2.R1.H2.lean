import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s37185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 9076626829067826954262) (lf 57349)) (node (lf 10551960982613777399830) (lf 711654512695427100) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548443) (lf 105564391079976) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 1130537656955863062) (lf 1892547) (lf 1892547))) (node (node (lf 1122313) (lf 107212853870620) (lf 135255768875116) (lf 1122313)) (node (lf 3825541157) (lf 6198808653873847435288) (lf 3825541157) (lf 3825541157)) (node (lf 1613893) (lf 131953073193006) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461640) (lf 972868789379727398) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956875) (lf 900809546141335580) (lf 1098986069003206724) (lf 9731956875)) (node (lf 131403384971431) (lf 7084261378811794538524) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906414733) (lf 698139315229851656) (lf 15906414733) (lf 15906414733)) (node (lf 9224480056519836713138) (lf 138003205521488) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615582834823) (lf 11678277678) (lf 100615582834823) (lf 100615582834823)) (node (lf 93694038668630720082395158) (lf 9297933719155262193694) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348761) (lf 1130493675953225742) (lf 53332287348761) (lf 53332287348761)) (node (lf 3350935) (lf 6051207673089068548108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3457353) (lf 101166210285606) (lf 1335435)) (node (lf 1351717) (lf 10604380190) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 8855220876281263800364) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 16845946950) (lf 7852564549) (lf 7852564549))) (node (node (lf 110510650499205) (lf 123156242235488) (lf 7969822192339821985828) (lf 110510650499205)) (node (lf 101716168319113) (lf 7379454317788934766616) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821732469624815622) (lf 9298167918430513791028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057873069) (lf 101165472284728) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79724123619464) (lf 900806791724818462) (lf 1108013059601662032) (lf 79724123619464)) (node (lf 4362444841) (lf 7379472334386467536924) (lf 4362444841) (lf 4362444841)) (node (lf 184725470445649) (lf 137997836746760) (lf 184725470445649) (lf 184725470445649)) (node (lf 135805928259766) (lf 1130538760896692312) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1253401) (lf 900819991971561526) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 8855256897381701435422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 1098963530759962638) (lf 14564270233) (lf 14564270233)) (node (lf 3293455) (lf 118756785979406) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 129754720993336) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 1080958478233501740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980091053) (lf 8265006130714777223212) (lf 16980091053) (lf 16980091053)) (node (lf 7986815079) (lf 16510050422) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 783715955561054232) (lf 8560262117887677497380) (lf 11476787339)) (node (lf 15772016811) (lf 95667712540696) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852103) (lf 123157516910646) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503521126143666995246) (lf 1130512371275055172) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10268876947) (lf 1008898686447255592) (lf 10268876947) (lf 10268876947)) (node (lf 1482805) (lf 9297978754052024352796) (lf 1482805) (lf 1482805)) (node (lf 14564237461) (lf 698140415009931276) (lf 14564237461) (lf 14564237461)) (node (lf 1693417238545760312) (lf 140754334679156) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 101715094462613) (lf 1135012667535679552) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639465) (lf 9298239963929923944478) (lf 3825639465) (lf 3825639465)) (node (lf 8389369885) (lf 1130511268542185492) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 101165002326036) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543626759) (lf 3342703) (lf 135253218738246) (lf 1543626759)) (node (lf 6715398561535624495238) (lf 900819990696493110) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047702584) (lf 7084369475098456277038) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577781927) (lf 1130533259848810532) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537279629) (lf 1080971123154092056) (lf 882806687403638840) (lf 10537279629)) (node (lf 130304812884133) (lf 9298023787849274884120) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135754527527676485861384) (lf 9298122893429356281928) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7584211025) (lf 108862053679174) (lf 7584211025) (lf 7584211025))) (node (node (lf 17044108140563) (lf 1008913530458210348) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702591025317) (lf 131951865233436) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 1130522263121756172) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224686305) (lf 17180983304) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1286299) (lf 15033983072) (lf 1286299) (lf 1286299)) (node (lf 7084382990303170461848) (lf 8855220874082240544808) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1585320401323098192) (lf 747682760361295894) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326247) (lf 10066984982) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 91270471270436) (lf 155659)) (node (lf 999886538786652302) (lf 819740903752515612) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564827) (lf 8855401018067335692328) (lf 1564827) (lf 1564827)) (node (lf 1925283) (lf 16845668388) (lf 1925283) (lf 1925283))) (node (node (lf 9740205152082650513412) (lf 107213659177000) (lf 135256305746036) (lf 9740205152082650513412)) (node (lf 57728185999397) (lf 7084252369413516525592) (lf 57728185999397) (lf 57728185999397)) (node (lf 11953940559313576148996) (lf 8855256909476329340980) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1080992019110232232) (lf 1130533259983028262) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 96217938927759) (lf 1080971123422527516) (lf 8781623064364780814404) (lf 96217938927759)) (node (lf 855780147877691534) (lf 86871887822876) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15839297676) (lf 16845438984) (lf 15839297676) (lf 15839297676)) (node (lf 139104664576181) (lf 130852286480464) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532435) (lf 878307492533633076) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669491) (lf 7895990176750040891422) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288969) (lf 1130511268139532302) (lf 6510288969) (lf 6510288969)) (node (lf 3547567) (lf 129751768203276) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 118758396592166) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 900812294115098664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107765) (lf 7379508371979579588652) (lf 8389107765) (lf 8389107765)) (node (lf 16443580645) (lf 14496784472) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261177481) (lf 138549405024380) (lf 7305793448880598712356) (lf 110512261177481)) (node (lf 828755251310133384) (lf 92369177608216) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490512007) (lf 7379562420672666271798) (lf 13490512007) (lf 13490512007)) (node (lf 16175177957) (lf 1044936279022436408) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 1080953531370700830) (lf 1153056760107286632) (lf 1543675923)) (node (lf 11216124835161132335144) (lf 94568469331996) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1990867) (lf 1130533257969762312) (lf 1990867) (lf 1990867)) (node (lf 1112522164304265398) (lf 1099005862830047336) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759301641) (lf 1080963977066709046) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813353) (lf 8855301933377975222302) (lf 31339772813353) (lf 31339772813353)) (node (lf 761939) (lf 140747891392526) (lf 761939) (lf 761939)) (node (lf 3277077) (lf 6125057700878335901710) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 13153992772) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 819750799357165614) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592303) (lf 8855337969871575646252) (lf 4362592303) (lf 4362592303)) (node (lf 7449927719) (lf 747687708499165220) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957888517) (lf 819738698689306648) (lf 8707908128071660404772) (lf 24740957888517)) (node (lf 24741897609229) (lf 7896017195049270280216) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964745) (lf 7896107289032050409536) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090799) (lf 1130522266879852612) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86321931657349) (lf 783720896249823267) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 9298023790048298139676) (lf 64325255864341) (lf 64325255864341)) (node (lf 118761350267028) (lf 1130493675819008012) (lf 118761350267028) (lf 118761350267028)) (node (lf 2056427) (lf 7305586267904576503816) (lf 2056427) (lf 2056427))) (node (node (lf 101715094446217) (lf 12885450816) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543129) (lf 6641602578033813061672) (lf 4362543129) (lf 4362543129)) (node (lf 6376054815) (lf 1130522263658627092) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 129752305074196) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 15838576720) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 900825488254632000) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 7379562416274619760686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584161895) (lf 1130537657895387172) (lf 7584161895) (lf 7584161895))) (node (node (lf 11610988677) (lf 10201096216) (lf 1044936275599687736) (lf 11610988677)) (node (lf 1062944631225090188) (lf 8265105198911463276568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906183) (lf 131954818023496) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584161873) (lf 1044943975603830854) (lf 7584161873) (lf 7584161873))) (node (node (lf 47832447000599) (lf 1135001675037114412) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 6715371534432717832222) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1071941932861472780) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304157569248) (lf 7305658325498614562824) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1286173) (lf 16107044931) (lf 1286173) (lf 1286173)) (node (lf 864792845361676440) (lf 8264952085320225423400) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 17181712606) (lf 882790749182656534) (lf 17181712606) (lf 17181712606)) (node (lf 3244337) (lf 17181098006) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 11006509092) (lf 1204357)) (node (lf 303139) (lf 10470162460) (lf 303139) (lf 303139)) (node (lf 2056371) (lf 123156577386536) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 12349038648) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 95668451541038) (lf 7231871364596804927524) (lf 84122371432583)) (node (lf 7046766601) (lf 85772107743256) (lf 7046766601) (lf 7046766601)) (node (lf 15369576645) (lf 9298023803242437673012) (lf 15369576645) (lf 15369576645)) (node (lf 15906726059) (lf 1130537658029604902) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222795) (lf 10469531676) (lf 140750776565830) (lf 11745222795)) (node (lf 1071961176664227982) (lf 8264898035527627112476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845455) (lf 1130494775062216712) (lf 16040845455) (lf 16040845455)) (node (lf 16980549813) (lf 138005219033168) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782210711) (lf 1080962877555081268) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 95668115193886) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 137998239399950) (lf 15101272279) (lf 15101272279)) (node (lf 3293449) (lf 7969732107153134878732) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 134151559610406) (lf 2483101701)) (node (lf 125905692598437) (lf 1134999474738790440) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559221) (lf 9297969755648862617644) (lf 12953559221) (lf 12953559221)) (node (lf 15906676933) (lf 15570264168) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454313395251101828) (lf 1179715) (lf 9076680879959936892964) (lf 7379454313395251101828)) (node (lf 1044936279962468488) (lf 7379472332187444281368) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14430036103) (lf 9298023804341949300790) (lf 14430036103) (lf 14430036103)) (node (lf 16175177901) (lf 1130534360702631992) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 10603749406) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 8855220867485170778140) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 1130537656016338952) (lf 16309182611) (lf 16309182611)) (node (lf 7986815033) (lf 1130534364192292972) (lf 7986815033) (lf 7986815033))) (node (node (lf 48929945329673) (lf 13087719478) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558553) (lf 8855337962174994251806) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 16845537300) (lf 1827027) (lf 1827027)) (node (lf 3424537) (lf 7969732108252646506510) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 130855037943876) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1080959577745129518) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575607) (lf 117659287601196) (lf 12953575607) (lf 12953575607)) (node (lf 16040927463) (lf 882795697320525860) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 878307490654584856) (lf 8560118003799113007142) (lf 95117487743115)) (node (lf 7315234853) (lf 98966247473176) (lf 7315234853) (lf 7315234853)) (node (lf 44535120437257) (lf 9298122889031309770816) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943791) (lf 1071964473856475204) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268876933) (lf 810742501865848876) (lf 10268876933) (lf 10268876933)) (node (lf 93091568025198314593337364) (lf 9298059818845317169180) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1130504670935449612) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675216444) (lf 107761266884616) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 828746454143238280) (lf 13422362691) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 8264916056523206393896) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827031) (lf 1071941933398343700) (lf 1827031) (lf 1827031)) (node (lf 3260709) (lf 17181081620) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 127557845188696) (lf 11208302727)) (node (lf 22542605918217) (lf 963880281084444744) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441906360) (lf 9298023799943902789678) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047028777) (lf 828753601303609382) (lf 7047028777) (lf 7047028777))) (node (node (lf 25840603750411) (lf 756694358065217564) (lf 1153052358839484472) (lf 25840603750411)) (node (lf 1433647) (lf 8855446045267516456984) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 131955757547606) (lf 119310502109321) (lf 119310502109321)) (node (lf 141303419347177) (lf 1130534361642156102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 47832447049751) (lf 13087637548) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 8264898036627138740254) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 1107970729880502284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303352131776) (lf 7305793433487435923464) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 85837127663780156267462668) (lf 702645114417414168) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516147) (lf 7896026211044618059816) (lf 516147) (lf 516147)) (node (lf 843843) (lf 85222218137622) (lf 843843) (lf 843843)) (node (lf 3359031) (lf 7305649325995941199894) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 130852890460196) (lf 1204359)) (node (lf 1351843) (lf 810734804009386014) (lf 1351843) (lf 1351843)) (node (lf 9224227824150015983770) (lf 7084333445201925619756) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 13154345028) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187370119) (lf 100066498052150) (lf 9002758795676143108132) (lf 110511187370119)) (node (lf 128104447402149) (lf 86871619387416) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613957) (lf 109963242962996) (lf 1613957) (lf 1613957)) (node (lf 68727060930605) (lf 140754334040102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6420178585566483398790) (lf 783715955963707422) (lf 1062968266563715152) (lf 6420178585566483398790)) (node (lf 7583686701) (lf 6420241642551826022428) (lf 7583686701) (lf 7583686701)) (node (lf 15973728398) (lf 1130511267736879112) (lf 15973728398) (lf 15973728398)) (node (lf 7986798679) (lf 1130533263338471512) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551489900690) (lf 12080144436) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 98966650126366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 1130531059349127182) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244301) (lf 82472901722126) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 108863999754296) (lf 4630618117)) (node (lf 125906229502117) (lf 819749699845537836) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 9297978762848117375020) (lf 12685058221) (lf 12685058221)) (node (lf 15369543845) (lf 15973179502) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 734173610880778264) (lf 8707755005684329529380) (lf 1138699)) (node (lf 11745468587) (lf 94568200896536) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 109963377180726) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484269) (lf 1130538758749208632) (lf 16980484269) (lf 16980484269))) (node (node (lf 29139004465157) (lf 878296496611885096) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308936883) (lf 98966515908636) (lf 16308936883) (lf 16308936883)) (node (lf 16443400389) (lf 140754333794312) (lf 16443400389) (lf 16443400389)) (node (lf 7852466233) (lf 1108016360619688046) (lf 7852466233) (lf 7852466233))) (node (node (lf 10330573028832560988180) (lf 1080969474624847936) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542185) (lf 9298122870339612098590) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728667) (lf 1130494775867523092) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 9076536752677232869390) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3162479) (lf 118760544075846) (lf 1006706695)) (node (lf 100616656707719) (lf 1080962876280012852) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819292319) (lf 9298239971626505338924) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 972867689868099620) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720901) (lf 963853888912908312) (lf 972868784883367974) (lf 86321394720901)) (node (lf 95119232770189) (lf 100065759117336) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333810761) (lf 9298239982621621616704) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856946281) (lf 1107993270875504708) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147990677) (lf 864785697394393132) (lf 12147990677) (lf 12147990677)) (node (lf 103916265447589) (lf 117658213859356) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 1130512367516958732) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609606975724) (lf 127552476479496) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 972878684850667656) (lf 14362001475) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288703145) (lf 6715398561528040243240) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332555800657) (lf 10403102742) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211559) (lf 90170020102166) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 17181638744) (lf 13355835527)) (node (lf 7046766631) (lf 14362476630) (lf 7046766631) (lf 7046766631)) (node (lf 680003) (lf 109962840309806) (lf 680003) (lf 680003)) (node (lf 128108608430249) (lf 891803996086911014) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1215997189164187654) (lf 810737553593761820) (lf 8560181070686570725444) (lf 1215997189164187654)) (node (lf 7449468943) (lf 131951596797976) (lf 7449468943) (lf 7449468943)) (node (lf 972888033719779464) (lf 138554572243056) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140753663525096) (lf 1130538759688732742) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118207768879251) (lf 900815593925050414) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508519) (lf 6420241643651337650206) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 1130485979371716622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 7969885227341442498568) (lf 3195139) (lf 3195139))) (node (node (lf 846763051944411276) (lf 900803498022076440) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 94905178124558540946620442) (lf 100066832859176) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876163) (lf 1130531059885998102) (lf 1876163) (lf 1876163)) (node (lf 3440955) (lf 9076536757075279380502) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 8560172038198548529174) (lf 90117)) (node (lf 10551960982613777399822) (lf 756690508969213980) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056381) (lf 7896107275837910876200) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 1130538756467507222) (lf 1892515) (lf 1892515))) (node (node (lf 40134926082057) (lf 89620802043934) (lf 17181802604) (lf 40134926082057)) (node (lf 2751766537) (lf 6346382606463792283672) (lf 2751766537) (lf 2751766537)) (node (lf 1459221259681833026) (lf 138550143057966) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1080992019110461608) (lf 1130522264866586662) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 87420906365063) (lf 963877533110681628) (lf 140750642348100) (lf 87420906365063)) (node (lf 105015105872015) (lf 7895918118056491204636) (lf 105015105872015) (lf 105015105872015)) (node (lf 1933508) (lf 1130484879457419272) (lf 1933508) (lf 1933508)) (node (lf 2007157) (lf 127553751547984) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879239) (lf 11677491246) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855638) (lf 94568603549726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401673) (lf 747682759824424974) (lf 5973401673) (lf 5973401673)) (node (lf 3416479) (lf 90169349013516) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3178833) (lf 107763280150566) (lf 1597579)) (node (lf 29140078370853) (lf 774711504548495400) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389140541) (lf 9297942734051098345516) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 1269840) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001325701) (lf 131951059927075) (lf 8560118002699601379364) (lf 92919001325701)) (node (lf 128105521160357) (lf 7895963151853741735960) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736550504384708614) (lf 123157382692916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484331) (lf 138001057972280) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731948684) (lf 900809546275553310) (lf 140753058463824) (lf 9731948684)) (node (lf 7583670313) (lf 7895981168451274506268) (lf 7583670313) (lf 7583670313)) (node (lf 1513271053890756680) (lf 1130522262853320712) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 135805928128694) (lf 1130533264412213352) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 13745439023113) (lf 900827140072210486) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 100066161770526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622395033) (lf 1130537656418992142) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326223) (lf 129751902421006) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 135252279214136) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 1135001673762045996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091037) (lf 9298023798844391161900) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 16846340214) (lf 7047274567) (lf 7047274567))) (node (node (lf 765696608578928779) (lf 810737553325326360) (lf 8781623046772594769956) (lf 765696608578928779)) (node (lf 8633859947400709554314) (lf 6715425574329711493144) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 9298239977124063477814) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503521126143666995246) (lf 107762542051396) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516339626131) (lf 1080956280485314600) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987412501) (lf 100066027552796) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443449493) (lf 10403020812) (lf 16443449493) (lf 16443449493)) (node (lf 1024123) (lf 140754334695542) (lf 1024123) (lf 1024123))) (node (node (lf 101715094462601) (lf 1135014321366990912) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639449) (lf 131951999451166) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 1130512368053829652) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 107762072190996) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 17181491270) (lf 2617368583)) (node (lf 8486322024707362447522) (lf 1080963975791640630) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 141300197744825) (lf 7379517380278345973806) (lf 141300197744825) (lf 141300197744825)) (node (lf 15503777959) (lf 1071946881670430756) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611021453) (lf 1134996726496591896) (lf 7969876246530466807864) (lf 11611021453)) (node (lf 130303739076749) (lf 105563317338136) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125765) (lf 117661166649416) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722695761) (lf 138001997496390) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830433718291) (lf 1080958476085461027) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702591025301) (lf 138548935098396) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881991) (lf 1044920335097200652) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224686273) (lf 7969732104954111623176) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1302683) (lf 1135039058432458864) (lf 1302683) (lf 1302683)) (node (lf 864792845495992472) (lf 95668786282536) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 141302345490649) (lf 1130494776001740822) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457325) (lf 118757322850326) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 101166076067876) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 864776900026302492) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056383) (lf 117659019165736) (lf 2056383) (lf 2056383)) (node (lf 1990851) (lf 11141341222) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605869319544422404) (lf 94568939913260) (lf 17181868148) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 7895909108658213191704) (lf 57727112224777) (lf 57727112224777)) (node (lf 1459221259480481796) (lf 100067638165556) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1080992018976014504) (lf 1071947981182058534) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10671497359) (lf 1134996726765027356) (lf 1153040265016705092) (lf 10671497359)) (node (lf 1071961176664260774) (lf 6346436651858344083484) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15839297676) (lf 738675560167014408) (lf 15839297676) (lf 15839297676)) (node (lf 16443662517) (lf 138004682096720) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782145171) (lf 900818892459933748) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 8264925058224903012382) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287234073) (lf 891797947900542990) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178761) (lf 134149814779916) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3408215) (lf 127554489745446) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 963862688898400296) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094009373) (lf 7896017206044386557996) (lf 4094009373) (lf 4094009373)) (node (lf 15638241477) (lf 14496522328) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261243017) (lf 138551552508028) (lf 7969876235535350530084) (lf 110512261243017)) (node (lf 1044936279962468516) (lf 6420241640352802766872) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127008023060679) (lf 7896071254737473241142) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057823917) (lf 1130531062167699512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 1134996726899245086) (lf 1153056760509939822) (lf 10134659219)) (node (lf 1369155862459154472) (lf 6715398554930970476572) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1728659) (lf 1071941932593037320) (lf 1728659) (lf 1728659)) (node (lf 7986913385) (lf 1130537662458789992) (lf 7986913385) (lf 7986913385))) (node (node (lf 48929945346057) (lf 1135007172595253302) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813337) (lf 9298023791147809767454) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007709) (lf 698140415546802196) (lf 1007709) (lf 1007709)) (node (lf 3162391) (lf 6789140487533087719438) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 118760409858116) (lf 11074117765)) (node (lf 88859811120685952419553314) (lf 864786795630952494) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592287) (lf 109962706092076) (lf 4362592287) (lf 4362592287)) (node (lf 7986798663) (lf 1130494776941264932) (lf 7986798663) (lf 7986798663))) (node (node (lf 1206988890263601156) (lf 819744752580083736) (lf 9003056033251550101540) (lf 1206988890263601156)) (node (lf 59926403964941) (lf 8264952076524132401176) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259986953) (lf 9298059838636526469184) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194343) (lf 1044942876092203076) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339658901) (lf 783720904101576748) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 105563585773596) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154915823764) (lf 747682759690207244) (lf 134154915823764) (lf 134154915823764)) (node (lf 2072701) (lf 90169080578056) (lf 2072701) (lf 2072701))) (node (node (lf 119307280490633) (lf 963880277192015939) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825541145) (lf 6715389554328785485864) (lf 3825541145) (lf 3825541145)) (node (lf 15101321431) (lf 1044920335634071572) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 130851816718356) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3506553) (lf 15972810832) (lf 4765048839)) (node (lf 1384489) (lf 1080969473349779520) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 7896071250339426730030) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584161865) (lf 1107975678689460260) (lf 7584161865) (lf 7584161865))) (node (node (lf 11611119757) (lf 13087473688) (lf 1107986671322398776) (lf 11611119757)) (node (lf 1062952877763674252) (lf 8855401009271242670104) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119310502125705) (lf 138551887888456) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507192107241) (lf 1130531063107223622) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 30238650327059) (lf 11543085091) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 7084306415907579953182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068439) (lf 1130534357749841932) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304157569216) (lf 7969741112153366380552) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 10478020865789331144716) (lf 16912769148) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516157) (lf 8855247895680004816936) (lf 516157) (lf 516157)) (node (lf 17181712600) (lf 1130511268676403222) (lf 17181712600) (lf 17181712600)) (node (lf 3375413) (lf 6125057705276382412822) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 118758262374436) (lf 1335429)) (node (lf 319523) (lf 756691608480841758) (lf 319523) (lf 319523)) (node (lf 1400987) (lf 9298239969427482083368) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 16845832248) (lf 7315726437) (lf 7315726437))) (node (node (lf 92918464454791) (lf 107214061830190) (lf 7305658340891777351716) (lf 92918464454791)) (node (lf 57728185999369) (lf 7084261376612771282968) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490495621) (lf 105565196386356) (lf 13490495621) (lf 13490495621)) (node (lf 16040943787) (lf 1107976778201088038) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480967) (lf 13087506460) (lf 8560262136579375169606) (lf 10671480967)) (node (lf 8781505959233624260750) (lf 8855193845887406506012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15973728454) (lf 828747552714588168) (lf 15973728454) (lf 15973728454)) (node (lf 16443547829) (lf 17181925456) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782145159) (lf 1135006073083625524) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 7896017198347805163550) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384969) (lf 972862741193359374) (lf 14564384969) (lf 14564384969)) (node (lf 3326217) (lf 8560027917512914272268) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 135251071254566) (lf 4630585349)) (node (lf 99517145063557) (lf 11275468840) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559213) (lf 98967589650476) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 16846225512) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793297612932) (lf 1597584) (lf 1153029267752779812) (lf 7379454317793297612932)) (node (lf 1044936279962452104) (lf 8264916047727113371672) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15503777927) (lf 105565330604086) (lf 15503777927) (lf 15503777927)) (node (lf 16980484325) (lf 1098979474550980664) (lf 16980484325) (lf 16980484325))) (node (node (lf 29139004465171) (lf 13087522846) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 9297942725255005323292) (lf 3691421747) (lf 3691421747)) (node (lf 14564352197) (lf 1107970729612066824) (lf 14564352197) (lf 14564352197)) (node (lf 7986683961) (lf 1130537662727225452) (lf 7986683961) (lf 7986683961))) (node (node (lf 48932092846101) (lf 963875879145439267) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543159) (lf 109961766567966) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 738675560972320788) (lf 2056415) (lf 2056415)) (node (lf 3522841) (lf 8560027918612425900046) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 135253084520516) (lf 13221798021)) (node (lf 100617059377319) (lf 1135002773273673774) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575599) (lf 8855446056262632734764) (lf 12953575599) (lf 12953575599)) (node (lf 16577798375) (lf 1130511269615927332) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731940491) (lf 900809545872900120) (lf 9076626837863919976486) (lf 9731940491)) (node (lf 7315234829) (lf 7084369463003828371480) (lf 7315234829) (lf 7315234829)) (node (lf 57730333745221) (lf 117660629778496) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911023) (lf 1130534361507938372) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147957909) (lf 819749693805658147) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740197) (lf 109961632350236) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 882790748511567884) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020088513050138345532) (lf 108860778528776) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 972861642219094152) (lf 13423370312) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719529) (lf 8855211866882985787432) (lf 106115288719529) (lf 106115288719529)) (node (lf 14967038111) (lf 1130534358286712852) (lf 14967038111) (lf 14967038111)) (node (lf 3309861) (lf 7305649324896429572116) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 129756868477016) (lf 13355786375)) (node (lf 57727112241189) (lf 1080973871396290632) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 105564793733166) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 1130504672680280102) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 25840603750407) (lf 774708756574732316) (lf 1153056756886061112) (lf 25840603750407)) (node (lf 3154468879) (lf 9298167903037351002136) (lf 3154468879) (lf 3154468879)) (node (lf 128106595131529) (lf 138552827412566) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507124990184) (lf 1098987171132375110) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 84023517546404981246148614) (lf 810743601377476654) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 8855193846986918133790) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 1130538755796418572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1157563658807279808) (lf 882780299124572168) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 86321998758028) (lf 756688309945958424) (lf 86321998758028) (lf 86321998758028)) (node (lf 516123) (lf 8264961092519480180776) (lf 516123) (lf 516123)) (node (lf 1892581) (lf 972862741730230294) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 7969732112650693017622) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 134151425392676) (lf 1335431)) (node (lf 1368227) (lf 864777999537930270) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 7379481350381815316524) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 16845930564) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261111943) (lf 105562780467235) (lf 9076545771971115532324) (lf 110512261111943)) (node (lf 101716168335497) (lf 6346436649659320827928) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630279) (lf 9298122882434240004148) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144620) (lf 882806692436803640) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 79724190736521) (lf 819744752982736926) (lf 1071975465952673872) (lf 79724190736521)) (node (lf 4362461225) (lf 6641602571436743295004) (lf 4362461225) (lf 4362461225)) (node (lf 130856783495310) (lf 891797947497889800) (lf 130856783495310) (lf 130856783495310)) (node (lf 7986667575) (lf 1071975468972752984) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 864791188308672547) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 7084369466302363254814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441666201) (lf 1130533258372415502) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162383) (lf 6051207674188580175886) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 12348686392) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 864785696119324716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685058205) (lf 100067101294636) (lf 12685058205) (lf 12685058205)) (node (lf 9003074085041038983332) (lf 16846274670) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739467) (lf 711652308504789016) (lf 9002902910864219226148) (lf 1006739467)) (node (lf 11611234443) (lf 6715398552731947221016) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964805) (lf 8265105215404137693238) (lf 48933166964805) (lf 48933166964805)) (node (lf 9298240007368016167084) (lf 140749837656120) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10182836929063844724740) (lf 783718705078321192) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388627) (lf 7084369465202851627036) (lf 12282388627) (lf 12282388627)) (node (lf 14161584277) (lf 698136016963354636) (lf 14161584277) (lf 14161584277)) (node (lf 7047159865) (lf 1130538762373087342) (lf 7047159865) (lf 7047159865))) (node (node (lf 84628054252196339615170568) (lf 1080971125838446656) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953542169) (lf 117658348077086) (lf 35737953542169) (lf 35737953542169)) (node (lf 137453853360282) (lf 828747553519894548) (lf 137453853360282) (lf 137453853360282)) (node (lf 3473693) (lf 8559964871516177481748) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3244399) (lf 127556637229126) (lf 1543577607)) (node (lf 100617059360903) (lf 1135006071808557108) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 131952938975276) (lf 12819226783) (lf 12819226783)) (node (lf 16040911047) (lf 1130522264732368932) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 963877532842246168) (lf 8560262118987189125158) (lf 95117487743109)) (node (lf 130303739125925) (lf 7379562404179991855128) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852041) (lf 131954281152576) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584211053) (lf 1130538759554515012) (lf 7584211053) (lf 7584211053))) (node (node (lf 12147925125) (lf 900814494413422636) (lf 12147925125) (lf 12147925125)) (node (lf 103916265447573) (lf 8855446047466539712540) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 85221547048972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153060609606975676) (lf 130851011411976) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 972878684850651272) (lf 14362894422) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288703129) (lf 7084333443002902364200) (lf 106115288703129) (lf 106115288703129)) (node (lf 1585320401457348696) (lf 10067337238) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227943) (lf 91269531746326) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 135255500439656) (lf 11208417415)) (node (lf 31338833174537) (lf 15033565280) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 117659421818926) (lf 1614019) (lf 1614019)) (node (lf 132506789388489) (lf 1130512369261789222) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1215997190170861574) (lf 819740898585133084) (lf 1153030369411907652) (lf 1215997190170861574)) (node (lf 25841409253391) (lf 138548666662936) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044945627757707400) (lf 698134917183275016) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577896691) (lf 140750777180230) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301511) (lf 1008901984982138926) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508503) (lf 7084324430306089467934) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 10403037198) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 972852292208951304) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 963853892805378072) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 7379562412976084877352) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 1130533258909286422) (lf 1876131) (lf 1876131)) (node (lf 3506491) (lf 6789149499130388987926) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 8707908120375079010326) (lf 90119)) (node (lf 86441664369572064459407374) (lf 783712106733486108) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 8855337967672552390696) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 140754333909014) (lf 1990891) (lf 1990891))) (node (node (lf 9740061028098481635332) (lf 86871082819614) (lf 135255903092846) (lf 9740061028098481635332)) (node (lf 7046766629) (lf 6641530511643681980440) (lf 7046766629) (lf 7046766629)) (node (lf 1459205866317692932) (lf 7084369478396991160372) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8855486620552901755048) (lf 1044926383417786406) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96216999387271) (lf 1008895937198424092) (lf 8560262135479863541828) (lf 96216999387271)) (node (lf 131404458746023) (lf 8855148809891132719132) (lf 131404458746023) (lf 131404458746023)) (node (lf 1605772) (lf 1130485978969063432) (lf 1605772) (lf 1605772)) (node (lf 8389566517) (lf 138004279394384) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782161559) (lf 819754099167117364) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957927) (lf 6715398556030482104350) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106505241) (lf 1130504671069667342) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 91268860657676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3211601) (lf 108862791794726) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 783718703803252776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094074925) (lf 95669054717996) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 2056272) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001391241) (lf 131952335257712) (lf 9002839860469435924516) (lf 92919001391241)) (node (lf 128104447385737) (lf 8264898033328603856920) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430052551) (lf 131953475846196) (lf 14430052551) (lf 14430052551)) (node (lf 15906726061) (lf 972878684984377400) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731948680) (lf 900806791725080606) (lf 140753998102608) (lf 9731948680)) (node (lf 7583834157) (lf 8855211860285916020764) (lf 7583834157) (lf 7583834157)) (node (lf 1513271053890756680) (lf 1044920334828765192) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1112522164304265398) (lf 1071984265065775208) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759301653) (lf 963870381587324982) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 7379562407478526738462) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 1107970730014720014) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178773) (lf 135249460641806) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 17181376568) (lf 11074084997)) (node (lf 1368103) (lf 11543904300) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 105564659515436) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 2097307) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 810731500307120152) (lf 9002983975657512042532) (lf 1155085)) (node (lf 1417261) (lf 7084360455804573614104) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 131953610063926) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648379043718676526) (lf 138001863278660) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 10537312403) (lf 1134999476013858856) (lf 10537312403) (lf 10537312403)) (node (lf 31339638464533) (lf 7379562406379015110684) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443285653) (lf 16845471756) (lf 16443285653) (lf 16443285653)) (node (lf 2072827) (lf 81372987424776) (lf 2072827) (lf 2072827))) (node (node (lf 119307280507017) (lf 12885426211) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953443865) (lf 138549069316126) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510338135) (lf 85222083919892) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 9932767252) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 14496235600) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 1135007171320184886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728441) (lf 7896026214343152943150) (lf 141300197728441) (lf 141300197728441)) (node (lf 9076870068535266164902) (lf 1130534359360454692) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049477) (lf 10200834072) (lf 891813886658396216) (lf 95118293049477)) (node (lf 846771849111306380) (lf 7896107267041817853976) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147973) (lf 123158724870216) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194665) (lf 972886381565771846) (lf 7584194665) (lf 7584194665))) (node (node (lf 30238650343447) (lf 1080958479508570156) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859460757) (lf 6346436652957855711262) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415303) (lf 1130531059214909452) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224555201) (lf 9002749773083725561864) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1269907) (lf 1135039060579942512) (lf 1269907) (lf 1269907)) (node (lf 833265998702641304) (lf 7084360464600666636328) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101313240) (lf 828744803063103510) (lf 15101313240) (lf 15101313240)) (node (lf 3178801) (lf 127553416003606) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 107763145932836) (lf 1106053)) (node (lf 999903581552459918) (lf 1080949682140479516) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466539) (lf 8855446054063609479208) (lf 1466539) (lf 1466539)) (node (lf 1990819) (lf 16845684774) (lf 1990819) (lf 1990819))) (node (node (lf 9740205152083657170950) (lf 94567664214060) (lf 17181884534) (lf 9740205152083657170950)) (node (lf 3825541129) (lf 8855139800492854706200) (lf 3825541129) (lf 3825541129)) (node (lf 1646789) (lf 7379562419573154644020) (lf 1646789) (lf 1646789)) (node (lf 7449976939) (lf 1130534359494672422) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745239183) (lf 1135014318951071772) (lf 972886377069412422) (lf 11745239183)) (node (lf 1071952929991475342) (lf 6715371533333206204444) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14966907023) (lf 1130493675550572552) (lf 14966907023) (lf 14966907023)) (node (lf 16980549861) (lf 134150821412944) (lf 16980549861) (lf 16980549861))) (node (node (lf 100615985488007) (lf 963869282075697204) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505339063) (lf 8855220868584682405918) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288921) (lf 1130512367651176462) (lf 6510288921) (lf 6510288921)) (node (lf 3211529) (lf 135249326424076) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3424599) (lf 129753513033766) (lf 872488965)) (node (lf 99517413531813) (lf 1008898685172187176) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107757) (lf 8264952087519248678956) (lf 8389107757) (lf 8389107757)) (node (lf 15638241445) (lf 16846094424) (lf 15638241445) (lf 15638241445))) (node (node (lf 6198790635083801870468) (lf 1179683) (lf 8707745998485074772004) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 6641602569237720039448) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 118210990497927) (lf 8265006136212335362102) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980517101) (lf 1130533261190987832) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161207443) (lf 1134993975838007326) (lf 14161207443) (lf 14161207443)) (node (lf 1369155863667130408) (lf 7084333436405832597532) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 7986913369) (lf 1130538761970434152) (lf 7986913369) (lf 7986913369))) (node (node (lf 48932092846103) (lf 12215148598) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655861) (lf 105563719991326) (lf 3825655861) (lf 3825655861)) (node (lf 1007711) (lf 1130485979774369812) (lf 1007711) (lf 1007711)) (node (lf 3277079) (lf 7231862345302922264590) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 127556503011396) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 900815592649981998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228309023) (lf 8855401020266358947884) (lf 4228309023) (lf 4228309023)) (node (lf 7986798631) (lf 828752501791981604) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887652997285959254020) (lf 864774695634100248) (lf 1153055656032239652) (lf 9887652997285959254020)) (node (lf 4094009381) (lf 8855247886883911794712) (lf 4094009381) (lf 4094009381)) (node (lf 48933703852101) (lf 109964048269376) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192058031) (lf 1130531062973005892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537345173) (lf 878297596391964716) (lf 10537345173) (lf 10537345173)) (node (lf 93089501971846011145191444) (lf 7896107269240841109532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134154513055892) (lf 1130494775330652172) (lf 134154513055892) (lf 134154513055892)) (node (lf 14020088513050675347548) (lf 91268592222216) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 119309428007061) (lf 1080973872671359048) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719541) (lf 7084324435803647606824) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843423) (lf 1130531059751780372) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 134150351650836) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 16509747280) (lf 9597689991)) (node (lf 2751782949) (lf 1135012668878323776) (lf 2751782949) (lf 2751782949)) (node (lf 140750441922748) (lf 8265006131814288850990) (lf 140750441922748) (lf 140750441922748)) (node (lf 7584161833) (lf 1130538757407031332) (lf 7584161833) (lf 7584161833))) (node (node (lf 6346382602072256233604) (lf 711654507528044572) (lf 140749837041720) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 9298122867041077215256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 123159664394326) (lf 128106595147913) (lf 128106595147913)) (node (lf 141303419363565) (lf 1130533262130511942) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 47830836371475) (lf 11544059948) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759956) (lf 7379454321087469649950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 1098963530625744908) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304157438144) (lf 8560036922513145774088) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10478164998020038606868) (lf 16912449603) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499739) (lf 98967321215016) (lf 499739) (lf 499739)) (node (lf 843877) (lf 891797948437413910) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 6789140491931134230550) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 127554355527716) (lf 1597573)) (node (lf 352291) (lf 774706006990356510) (lf 352291) (lf 352291)) (node (lf 2056363) (lf 131952670539816) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 13153894427) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499207) (lf 98966986424372) (lf 7969741127546529169444) (lf 110510650499207)) (node (lf 101716168335525) (lf 7379409281792660979736) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907571875973) (lf 7896107282434980642868) (lf 125907571875973) (lf 125907571875973)) (node (lf 1126030764565946538) (lf 1130538757541249062) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 11745222791) (lf 756694358199435294) (lf 1153040265150922822) (lf 11745222791)) (node (lf 3154485289) (lf 9297915703657241051164) (lf 3154485289) (lf 3154485289)) (node (lf 14899789966) (lf 1130504670667014152) (lf 14899789966) (lf 14899789966)) (node (lf 1135041812513980596) (lf 1044953871208480856) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6715326495144419672198) (lf 12080021539) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 8855247890182446678046) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384921) (lf 1130522263255973902) (lf 14564384921) (lf 14564384921)) (node (lf 3178765) (lf 9002749775282748817420) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 17181229094) (lf 1409392645)) (node (lf 125906229469349) (lf 783720902826508332) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559197) (lf 7084369473998944649260) (lf 12953559197) (lf 12953559197)) (node (lf 16443547845) (lf 15838961772) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793767399558) (lf 734172511369134104) (lf 7969885242734605287460) (lf 7379454317793767399558)) (node (lf 1400875) (lf 8855211858086892765208) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 7896107283534492270646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127590573) (lf 1130537659237564472) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004497941) (lf 774711497837576227) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 95667980976156) (lf 12282405043) (lf 12282405043)) (node (lf 16443449555) (lf 1130538755527983112) (lf 16443449555) (lf 16443449555)) (node (lf 7852597337) (lf 1099009161364930670) (lf 7852597337) (lf 7852597337))) (node (node (lf 48932092846089) (lf 963875884313002048) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655849) (lf 8265105202209998159902) (lf 3825655849) (lf 3825655849)) (node (lf 1826971) (lf 1130493676355878932) (lf 1826971) (lf 1826971)) (node (lf 3375389) (lf 8781388847497343172622) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 17181474884) (lf 7231862348606289805445)) (node (lf 96218610196615) (lf 11678122030) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575583) (lf 9298167914032467279916) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 891802896575283236) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 900803493190197272) (lf 1153022670817132582) (lf 95118293049483)) (node (lf 59926403915789) (lf 8264961083723387158552) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166948361) (lf 8855446067257749012544) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080995317913796782) (lf 1098986071620747332) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626117) (lf 819749701120606252) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 8855401011470265925660) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 1130511268005314572) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852565098911132447113276) (lf 9127460872) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 972878684850667668) (lf 1008923975214694486) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719513) (lf 9297933724652820332584) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826975) (lf 1130537656821645332) (lf 1826975) (lf 1826975)) (node (lf 3326245) (lf 7969732111551181389844) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 130856380121176) (lf 10134610055)) (node (lf 3825541159) (lf 13422952520) (lf 3825541159) (lf 3825541159)) (node (lf 581699) (lf 7896107279136445759534) (lf 581699) (lf 581699)) (node (lf 132506789404873) (lf 882796796832153638) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961448981879698046982) (lf 878296495806578716) (lf 891820483728162884) (lf 9961448981879698046982)) (node (lf 3154436111) (lf 123155503644696) (lf 3154436111) (lf 3154436111)) (node (lf 128107668906121) (lf 131956428636256) (lf 128107668906121) (lf 128107668906121)) (node (lf 140753663541484) (lf 1130537660177088582) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87421443301523) (lf 819750800632234030) (lf 87421443301523) (lf 87421443301523)) (node (lf 1499191) (lf 9297915704756752678942) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 140747891376140) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 7969876220142187741192) (lf 3162371) (lf 3162371))) (node (node (lf 103364630364308) (lf 783709907710230552) (lf 103364630364308) (lf 103364630364308)) (node (lf 1007679) (lf 8855256902879259574312) (lf 1007679) (lf 1007679)) (node (lf 1925349) (lf 1130522263792844822) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 8560027923010472411158) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 135250937036836) (lf 1597575)) (node (lf 1400995) (lf 900806796556959774) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 7895990184446622285868) (lf 4362575925) (lf 4362575925)) (node (lf 7315693637) (lf 13288824902) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432581) (lf 105564056191040) (lf 1153012775078117412) (lf 84122371432581)) (node (lf 128105521160359) (lf 6641584554839210524696) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027664485213765386246) (lf 117659824472116) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104396091627) (lf 1130511270958104632) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79724123619464) (lf 864780749256523806) (lf 1108004263508508752) (lf 79724123619464)) (node (lf 7583686697) (lf 6715389547731715719196) (lf 7583686697) (lf 7583686697)) (node (lf 62128917192777) (lf 1130512367248523272) (lf 62128917192777) (lf 62128917192777)) (node (lf 135805995245751) (lf 1130534362850115672) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551489900678) (lf 864791194952532022) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 7379517371482252951582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 1071941932995690510) (lf 15101272265) (lf 15101272265)) (node (lf 3211535) (lf 90169483231246) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 118759604551736) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 900814493138354220) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980091061) (lf 7379562415175108132908) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 16375832692) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 756694357796782104) (lf 9076689887159191650340) (lf 9597722763)) (node (lf 15772000427) (lf 7084333434206809341976) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 117659958689846) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 140754334187576) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 810740302842593320) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308953267) (lf 7379517370382741323804) (lf 16308953267) (lf 16308953267)) (node (lf 16443400341) (lf 698139315498287116) (lf 16443400341) (lf 16443400341)) (node (lf 1693418338862825560) (lf 140753461534830) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10330573028832560988168) (lf 1135012667535654947) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543157) (lf 9298167906335885885470) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 1130504671472320532) (lf 8389402717) (lf 8389402717)) (node (lf 3490077) (lf 90169885884436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 129755660517446) (lf 2617319431)) (node (lf 127005875364007) (lf 12080775220) (lf 127005875364007) (lf 127005875364007)) (node (lf 864796144030826654) (lf 138550008840236) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040911015) (lf 1044925283906158628) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940485) (lf 1008895936929988632) (lf 9076770953051996094502) (lf 9731940485)) (node (lf 130303739125901) (lf 8265006119719660945432) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874249) (lf 138551351017536) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856913489) (lf 140750642962500) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6641530511650192507012) (lf 963864884028997667) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859493557) (lf 123155772080156) (lf 134702859493557) (lf 134702859493557)) (node (lf 103366625961301253300994070) (lf 137998105182220) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153060609606910140) (lf 134149546344456) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 237595) (lf 1135030262339436640) (lf 237595) (lf 237595)) (node (lf 101716973658265) (lf 7379481348182792060968) (lf 101716973658265) (lf 101716973658265)) (node (lf 1585320401457348688) (lf 16845553686) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260711) (lf 101165136543766) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 17181769832) (lf 13355901063)) (node (lf 57728185999399) (lf 16107307120) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 8855446057362144362542) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 91269867634726) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 87420906365067) (lf 864780749122306076) (lf 972885277557784644) (lf 87420906365067)) (node (lf 61026049777679) (lf 6346391615862070296604) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258696) (lf 1130480481410842632) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16443662547) (lf 140754334302278) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985504407) (lf 1080959579020197934) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633258023) (lf 7895981169550786134046) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348809) (lf 16845488142) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 8560262102494514708488) (lf 3227907) (lf 3227907))) (node (node (lf 10551816850382935736334) (lf 1080947483117223960) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548467) (lf 8265006128515753967656) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 1071941933532561430) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 7305658333195195957270) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3522881) (lf 1153056754604359702) (lf 155655)) (node (lf 855771350710796430) (lf 810733704497758236) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564843) (lf 109962437656616) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 11007123492) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143286557491204) (lf 92369916657704) (lf 17181818990) (lf 9740205143286557491204)) (node (lf 31338833158153) (lf 6715317487938654404632) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940559313576148996) (lf 7379517383576880857140) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1049465172316979368) (lf 1130531060959739942) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956871) (lf 1080953531236483100) (lf 8707836088069808390212) (lf 9731956871)) (node (lf 131403384938639) (lf 9297870667660967264284) (lf 131403384938639) (lf 131403384938639)) (node (lf 1933452) (lf 10402988040) (lf 1933452) (lf 1933452)) (node (lf 16980549875) (lf 138004547862608) (lf 16980549875) (lf 16980549875))) (node (node (lf 100615985488019) (lf 864790095440904244) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957911) (lf 7084333437505344225310) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401625) (lf 882790748645785614) (lf 5973401625) (lf 5973401625)) (node (lf 3514795) (lf 118756651761676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3244369) (lf 11140726822) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 864783497096069160) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074909) (lf 7084360466799689891884) (lf 4094074909) (lf 4094074909)) (node (lf 15906709733) (lf 14496235547) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187435657) (lf 131954482741360) (lf 9076626836764408348708) (lf 110511187435657)) (node (lf 128105521160329) (lf 8855193843688383250456) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503794375) (lf 138550545711156) (lf 15503794375) (lf 15503794375)) (node (lf 139104396091621) (lf 1130522266074546232) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731932296) (lf 1008895937332641822) (lf 1153049062452035672) (lf 9731932296)) (node (lf 7583834153) (lf 9297933718055750565916) (lf 7583834153) (lf 7583834153)) (node (lf 1761491) (lf 1130531058946473992) (lf 1761491) (lf 1761491)) (node (lf 135805122822326) (lf 1130534363923857512) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 48929945346069) (lf 1008906383028650038) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558581) (lf 7896071241543333707806) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 1130538755930636302) (lf 778333) (lf 778333)) (node (lf 3195157) (lf 17181032462) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 108864805060676) (lf 13221568645)) (node (lf 30239724216359) (lf 810743600102408238) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592311) (lf 7896107278036934131756) (lf 4362592311) (lf 4362592311)) (node (lf 7449927751) (lf 2097403) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957888523) (lf 878300893584719896) (lf 9076770951952484466724) (lf 24740957888523)) (node (lf 3020251173) (lf 7379508360984463310872) (lf 3020251173) (lf 3020251173)) (node (lf 57730333745223) (lf 138550679928886) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194347) (lf 972885282054144068) (lf 16175194347) (lf 16175194347))) (node (node (lf 12147925139) (lf 11275624488) (lf 12147925139) (lf 12147925139)) (node (lf 64325255864357) (lf 7896071240443822080028) (lf 64325255864357) (lf 64325255864357)) (node (lf 134154915823812) (lf 738675560435449868) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056435) (lf 6124994647185017716744) (lf 2056435) (lf 2056435))) (node (node (lf 119309428007063) (lf 12886237248) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362543145) (lf 6420241649148895789096) (lf 4362543145) (lf 4362543145)) (node (lf 6510338079) (lf 972862741596012564) (lf 6510338079) (lf 6510338079)) (node (lf 3490079) (lf 127553281785876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3424633) (lf 15570108496) (lf 2617434119)) (node (lf 8486322021408760414342) (lf 12214992950) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115624304824) (lf 100067235512366) (lf 106115624304824) (lf 106115624304824)) (node (lf 1908841) (lf 1098968479434702884) (lf 1908841) (lf 1908841))) (node (node (lf 10537246853) (lf 10939990040) (lf 972878680488017976) (lf 10537246853)) (node (lf 1062952877763674276) (lf 109961363914776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 110514274869385) (lf 9298239987019668127816) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194641) (lf 1130522267014070342) (lf 7584194641) (lf 7584194641))) (node (node (lf 47830836387863) (lf 1135001672419213347) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 6420223629252828135454) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 1130533258238197772) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303419248833) (lf 1153011673687425032) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1269899) (lf 16107462768) (lf 1269899) (lf 1269899)) (node (lf 864792845495894168) (lf 7379508369780556333096) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 140752589668568) (lf 1130504671606538262) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211569) (lf 135249997512726) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 108862657576996) (lf 1138821)) (node (lf 8191210140077751713934) (lf 1134992877669023772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466523) (lf 9298167911833444024360) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 12349300792) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205152083657170948) (lf 107213927612460) (lf 6789149506826970382372) (lf 9740205152083657170948)) (node (lf 7046897705) (lf 9297861658262689251352) (lf 7046897705) (lf 7046897705)) (node (lf 13490495621) (lf 8265006135112823734324) (lf 13490495621) (lf 13490495621)) (node (lf 16040960235) (lf 1098969578946330662) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480971) (lf 10940022812) (lf 1098987168514834502) (lf 10671480971)) (node (lf 1071961176664260750) (lf 7084306414808068325404) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040648847) (lf 747682759421771784) (lf 16040648847) (lf 16040648847)) (node (lf 139104664461493) (lf 138005084799056) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118208171532423) (lf 1008905283517022260) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 9297942726354516951070) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973286937) (lf 85221681266702) (lf 5973286937) (lf 5973286937)) (node (lf 3227913) (lf 738667310071709708) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 130853024677926) (lf 1409359877)) (node (lf 95119098552453) (lf 1080956279210246184) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389107741) (lf 8855247897879028072492) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 15570526312) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379382255801213173892) (lf 1335440) (lf 9002893903664964468772) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 7084324427007554584600) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503909063) (lf 8855301946572114755638) (lf 15503909063) (lf 15503909063)) (node (lf 139104396091565) (lf 1071957876786708536) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7748434236364146507923) (lf 10940039198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369155863667114024) (lf 7895990175650529263644) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 14430134419) (lf 1098963530357309448) (lf 14430134419) (lf 14430134419)) (node (lf 7986815065) (lf 140753058881640) (lf 7986815065) (lf 7986815065))) (node (node (lf 31337759285257) (lf 12214362166) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 7896107270340352737310) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608356753915930) (lf 9932333076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3408153) (lf 7305649321597894688782) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 129755526299716) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 963865987433283630) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228243487) (lf 9298122878036193493036) (lf 4228243487) (lf 4228243487)) (node (lf 6912794663) (lf 1130504672546062372) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 864780748853870616) (lf 7969822193439333613606) (lf 86321394720907)) (node (lf 3020201997) (lf 9297969744653746339864) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874309) (lf 8855401031261475225664) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194287) (lf 1130533261996294212) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516071190661) (lf 810742494416699427) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 8855337961075482624028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134154915709076) (lf 828747552983023628) (lf 134154915709076) (lf 134154915709076)) (node (lf 14020088513050675347516) (lf 101164197019656) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 119309428007049) (lf 13423108168) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974313) (lf 7379472340983537303592) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321375) (lf 1130533258775068692) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 135249863294996) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 2097232) (lf 10134560903)) (node (lf 31338833174565) (lf 12886081600) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441922744) (lf 8855301942174068244526) (lf 140750441922744) (lf 140750441922744)) (node (lf 62129453998121) (lf 140748495478820) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 878288799225069596) (lf 1153051259327840312) (lf 1171471)) (node (lf 1062952877763625100) (lf 117657945423896) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906181) (lf 9298239994716249522262) (lf 128107668906181) (lf 128107668906181)) (node (lf 141303419363561) (lf 1071965573368102982) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 30238650327047) (lf 11543273516) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002839869819446395028) (lf 7895963155152276619294) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 1130537656284774412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1157563658807279808) (lf 9002758780282980319240) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10478164998020038606860) (lf 16913031292) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1007677) (lf 7379517376979811090472) (lf 1007677) (lf 1007677)) (node (lf 876645) (lf 1130512368188047382) (lf 876645) (lf 876645)) (node (lf 3424565) (lf 7231862349700968775702) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 129753378816036) (lf 1138823)) (node (lf 417827) (lf 783713206245113886) (lf 417827) (lf 417827)) (node (lf 2056347) (lf 138549740404776) (lf 2056347) (lf 2056347)) (node (lf 7047258181) (lf 13154607172) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325703) (lf 100065222246435) (lf 8560036937906308562980) (lf 92919001325703)) (node (lf 92919941079177) (lf 8264852997332330070040) (lf 92919941079177) (lf 92919941079177)) (node (lf 1876165) (lf 9298059832039456702516) (lf 1876165) (lf 1876165)) (node (lf 1941613) (lf 140748629696550) (lf 1941613) (lf 1941613))) (node (node (lf 11745353871) (lf 774708756708950046) (lf 1044953867785797712) (lf 11745353871)) (node (lf 4362461229) (lf 92369446043676) (lf 4362461229) (lf 4362461229)) (node (lf 15973531790) (lf 882790748243132424) (lf 15973531790) (lf 15973531790)) (node (lf 2023543) (lf 1130531064315183192) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 12080930868) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 9297969747952281223198) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 1044920335231418382) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195149) (lf 6051198666989325418510) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 107764488110136) (lf 2483134469)) (node (lf 99517413499013) (lf 810742500590780460) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980123837) (lf 8855256905078282829868) (lf 16980123837) (lf 16980123837)) (node (lf 16443547813) (lf 16846258284) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793767399556) (lf 878287699444989976) (lf 8560181053094384680996) (lf 7379454317793767399556)) (node (lf 3154485291) (lf 9297933715856727310360) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 8855337975369133785142) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 1107986671658254392) (lf 15906676909) (lf 15906676909))) (node (node (lf 29138736029701) (lf 774711505823563816) (lf 29138736029701) (lf 29138736029701)) (node (lf 12148170899) (lf 8855247889082935050268) (lf 12148170899) (lf 12148170899)) (node (lf 14564352149) (lf 140747891343368) (lf 14564352149) (lf 14564352149)) (node (lf 7852597305) (lf 1130537662861443182) (lf 7852597305) (lf 7852597305))) (node (node (lf 10330573011789929414664) (lf 963875879145463872) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825655833) (lf 8855401012569777553438) (lf 3825655833) (lf 3825655833)) (node (lf 2056403) (lf 747682760227078164) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 9002749776382260445198) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3309933) (lf 13288210502) (lf 1105927)) (node (lf 127005338443943) (lf 900818891184865332) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819292335) (lf 123156845821996) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 1130512369127571492) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246859) (lf 900827138058944536) (lf 7969876236634862157862) (lf 10537246859)) (node (lf 90673421238057828838834188) (lf 9297978751853001097240) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259970569) (lf 123158187999296) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 1130537660042870852) (lf 1974385) (lf 1974385))) (node (node (lf 10537312389) (lf 864785690750451747) (lf 10537312389) (lf 10537312389)) (node (lf 134702591025331) (lf 9298122869240100470812) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254295) (lf 891797947766325260) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304224719085) (lf 118756383326216) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7969822186296669536392) (lf 14362632278) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107875993) (lf 94569274638376) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843297) (lf 1130538756333289492) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 1153055654958497812) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 135254426697816) (lf 11208351879)) (node (lf 2751782921) (lf 1080981567977685078) (lf 2751782921) (lf 2751782921)) (node (lf 614467) (lf 8855337970971087274030) (lf 614467) (lf 614467)) (node (lf 132506789404841) (lf 1130511269750145062) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1215988393071165446) (lf 783715955829489692) (lf 7969885260326791331908) (lf 1215988393071165446)) (node (lf 7449468967) (lf 9298239960631389061144) (lf 7449468967) (lf 7449468967)) (node (lf 1044953874296258756) (lf 138553498501216) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 140753663541480) (lf 1107994370387132486) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 100615582834835) (lf 864786796906020910) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772698647) (lf 92369580261406) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 698140415144149006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3187075) (lf 891787498379329544) (lf 3187075) (lf 3187075))) (node (node (lf 103364630364300) (lf 810731505474502680) (lf 103364630364300) (lf 103364630364300)) (node (lf 1007667) (lf 9297978760649094119464) (lf 1007667) (lf 1007667)) (node (lf 1990885) (lf 1044920335768289302) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 8781388851895389683734) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 17181212708) (lf 1204363)) (node (lf 1466531) (lf 1134993977180651550) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 8264925065921484406828) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 13288562758) (lf 7315693605) (lf 7315693605))) (node (node (lf 92918464454789) (lf 117657408553027) (lf 7305739405685070168100) (lf 92918464454789)) (node (lf 128104447402121) (lf 7084306412609045069848) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736542807803314182) (lf 8855446060660679245876) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175177963) (lf 1130512370469748792) (lf 16175177963) (lf 16175177963))) (node (node (lf 79724123619464) (lf 864777994370547742) (lf 140751984590928) (lf 79724123619464)) (node (lf 7583834159) (lf 7084324429206577840156) (lf 7583834159) (lf 7583834159)) (node (lf 184725470322760) (lf 85221278613512) (lf 184725470322760) (lf 184725470322760)) (node (lf 135805928259798) (lf 1130537661385048152) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7896026205551422750854) (lf 864791188510081078) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 8264961087021922041886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272217) (lf 1130534357884059662) (lf 15101272217) (lf 15101272217)) (node (lf 3244303) (lf 101164599672846) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 127555697705016) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 1008900884195442732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12684992669) (lf 7896071249239915102252) (lf 12684992669) (lf 12684992669)) (node (lf 7449944167) (lf 16846323828) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 774708756306296856) (lf 1153030367264423972) (lf 11476770955)) (node (lf 11745452171) (lf 8855220865286147522584) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 9298167919530025418806) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648379043718709350) (lf 891820488761327684) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 99516071190675) (lf 900812295390167080) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308920467) (lf 7896026204447548293148) (lf 16308920467) (lf 16308920467)) (node (lf 16443449541) (lf 1130484879725854732) (lf 16443449541) (lf 16443449541)) (node (lf 1693418338862694456) (lf 1130538762775740532) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 84122774184073) (lf 1135012670153392192) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638497305) (lf 123155906297886) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321693) (lf 882790749048438804) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 91269397528596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3309935) (lf 130855172161606) (lf 4764803079)) (node (lf 127005338427527) (lf 864791193677463606) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 98967723868206) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 1130531060825522212) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293082253) (lf 1080953530968047640) (lf 1153055656166457382) (lf 95118293082253)) (node (lf 103915460010125) (lf 8855301930079440338968) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745161) (lf 8855401035659521736776) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211049) (lf 140754334285892) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 9298239962830412316700) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 972862741059141644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1139548161054703804) (lf 135249057988616) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 253979) (lf 15033172035) (lf 253979) (lf 253979)) (node (lf 106115288604825) (lf 8264925063722461151272) (lf 106115288604825) (lf 106115288604825)) (node (lf 1585320401457315920) (lf 738675561106538518) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309863) (lf 108861718052886) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 89620399390744) (lf 134156257230956) (lf 13356032135)) (node (lf 57727112241161) (lf 16912613500) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 123156980039726) (lf 1728707) (lf 1728707)) (node (lf 132506789159081) (lf 137999850012710) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96216999387275) (lf 878307490923020316) (lf 1044942872669454404) (lf 96216999387275)) (node (lf 96218744414351) (lf 6641539521041959993372) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044953874296242312) (lf 698136016694919176) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16577880275) (lf 118757658394704) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171548823) (lf 1135002774548742190) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 8855211861385427648542) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 738675560569667598) (lf 6510288983) (lf 6510288983)) (node (lf 3260675) (lf 1153056753664835592) (lf 3260675) (lf 3260675))) (node (node (lf 10551960965571011592206) (lf 10201727000) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548459) (lf 9298023796645367906344) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 1130534358420930582) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 8560117995003019984918) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p37185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1744252856ea353172c2f24c9180fe46a2618c14d0a95309e2e685e8833b0674648842d184d0676211841d083e30c20ccc19d00320662943d28725124054143903ea5130a2c149900aa50f3d647a782891e953d76845901f06963f427a2cf451eba0d2c7a552858432012c11d528387960f1c56252818256057293fc59d0bc949f63b085e88fc7218c3f1527b8c72090a93cc39707260aaa29dc53b0b7549de34786d4a4eb02f407652738df618d438a420d88020fec2e7820c871b043c0144389871a0e2420c527188ae0e62937c60d005149b60958196a4d717cc934c5f50da9499e2d9851490a71ff442952658eee212a931c15906d9498605e8118a4bf17442dd47278e8a1db2391c7230bfe1c9a8b6c1e322da16ea92ec1452261496e10d82698cc209a292cc453236d082e2ea820a8fe721a43f952578e362b628d9c45b23654956390871f072e15c20fbc1e103ed494e10e82bb0051489602f9224a4a344e41ef815ca49f0de4127524d88a6119a925c107024920563c587778eee205424f52498a521c02923c01b0c1d4916327849f88ea127a921c47500d61282920c335083148fe200841305c948f610d865d0c1d48ee1279239a2921e2a8fcc4c523f148de2798680a46b173428a5233853619740388264a46302243e6c7cd245f21bc3c647e990ca1fa2916c673049a48ae8a4884aa45321b43f2521f8a6616ea8fcd1f9243e0222913d2091045489623a849f24470224910c815243f21b43c5521d9e1e486e3958f10a43313742618d1ca42f0ae418452159d6a0d146ea521380da1452908c60f0e8e1bfc2dd51f988ea084c3eb8815049e1c6c25045358dda1d5c8fc8534a41f13bc34051f98a7e47e2906c6510d0521ce00587cb10da1dd23c1c8730f06482e41f85da90cf1084230473f90ee1cfc3c2c78510cd121e2398486a41321b440a5207a40e40ac1369014a40f0a1413c900884530844114474f8e861d3a902c06f015d480e03680730a291d363a1874ca40319443404535a4021bb431787570d761dac3b484330bc614d40f281e70812104c28280e301d2119c90287150b3e44e41e69202a40b17fc305860d0daa00a408a830900fe1452901c1e503c616442ce81990e46480c10d865d0c1e007413352038d12388c7208e2f1bb2382c374837f14c514d63ab86ed0ed2178c3b58505086618bc07182dd0dfa1c5429a85bb0816480c23346fd8e8e1bf2901c357227210642ce86891c4a386c71986e9099e29ca900c6ed0eae47e28ffce411c521cbc71751fd88e6185c2678486a3f71e643e751f98ed247de2e685e48dfb1bf42dd51f5868a186401d822a81830ae40608118a3e71c443ad514d88b245328f8c48d0a0947be0ef844d02ca08028f6c70d0e0e183a8f5c845108e20128f4c1e304151dee2af8471905a1f12237c219008a18dc1b082a1048102de23883fb08dd02d605b800d01691de6005877b0ef11ec643487b0a3cf086c1c7829d04cd479630c8228a3c7149c2b951e18aca12d28efc5390b75477632b8266a3b70e5c8e351d981820bfc08c51d78c521a0a8eac65f23a71bec1c98724a3a30cf420c50cfa19e1cbc86951218e761cc486e50eb866a0e6a874d12121ce43a439790eaa243474488b87332241474639d87312239473e095819aa39b11ec10c80530051472e29385ba8f4f21bc3d3485990da21626cecd9f1b3a16ea408c83b1021472643787cca38f1bec39251a386820f8a3eac5650e491e063c087d48187079c06147c1a3461f028e2c22f00511e263e485dd0f1221228ddd1bb0f81470e3308266a383086c13451bf825606528dec43f03e946ee43e883ca373055c0a2802882a305040a88028a36f0ae418751b5a34a17728d9c5d503c6045c10651b18436198c13451af901e1e664328798a35b10dc23651a183c246823d4c85d0f51215643288548ebb1d143ae51ab90de20328d4c66304cd20a643e8828a34f1edc41f51a5a28220fa8d1c87d10e120be423882e905b1e14416519783c2465a8d0c43503ed467e408883b0fa546762199178a3371fbc43487b8a3332034437884ca32f110c0fb51958e0a10a43a851938d1e1aea8c8c2b906151a2e329868084630ae435b823105cd1a2634485f30d15463e111900aa31b1e1c43c518b818a1a5c8bc51898cb21c828c3c15b0932153a8afc42b22bd46168a09174a30710cc2335175884e45d28c0c3df08cd45fe1ed9136a2fb14ac014431387461034189517b843a087c20c517985720baa8bbc74508821ae43af51518e8645428bac7430b821c143a85153888e454a8b9d15708c145c640087b790ea1eda8b7c22d08720b928b6c12d04151fb643a87eca2d711fc2dd516981d208dc1765167893200a28b2c35322b5458e09891618e06152a8afc5c10d321d4a8aec33522b70ae421c8418a2b307742e081eca2af450440051558876052c898515386660e0a8a8c5c10ea1453e0a981daa29b078c0be820aa2971f2c8a4c86d0fad201e3c48806a28f04ac014514583c608328a1c5270a95450643a8872a27f1ffc89ec87d0f811f1e42387c6a2770314175513987b244de2188466a26b10e417347bd83c203ac21f81f68f0f1e1c3de5133888607d60f0814d03e944c60f081f4a25f07742df842103d944b60ef85c7089608022f0c0ab03b5177e2f085a70bbd) (ReplayFast.packedGroup 6 0x21d602c932e90df1b6c98f486d80ba4b02434c47b254d219603592a090c701ac984484784224792422c74523e520ee315920e83db07740f641fd83be07f2101c1df04051d563a18754844f0844113422584220892115c211045507be0ee81ee83e307740f841eb83ba07aa241c473090512162398484891711cc2454839874e454a102c1df040908060ef820083ff077c0ff425184260942124c2130491128623a84a0849b084c126424b8426092a41bc74322bd20d63a191948ea31d0c3a844a388ea128a3a9c7430ea5202626993568f9320243e447bf90121efa3d9c8090f651fee42387fa8ffb211c42247938ffa1e4a40ec83b10391e8641d87a09043218c41047ef90d21fba3fcc8750ff11dfe43a877e906721f441947f190fa1fc2413c865104d1e5e43787968eeb21b43ba45af907216ba419c8330b5d1fee41b85ae8ff320d42d743f98ff60fe23fbc7f907f11dfe3fb83f880171dfc005477d8efa002a3bac77500154b8e03292e2a35316448d4528b839e4a2a961c06b25850e8623e83a0a5c31324970527b843249ea919c21b246549263a39248a48b01ac92251f5851247d28c1c4532305476603b91d8825f079409747018e8e1c02161c21d0585099610d826484c7086c13141f383c207ca0fcc1e103f1090e10c824284830864120423d843208f211fc219047d098610d82608d2b1d2434a475b8e8a1d6a3acc7450eb112d623e84b48477086411d420983c60822107c1e3041d081e0f182068ebf1d143af5151885e45428e1c07b2385218632f8860a3cf01ec8f351b180fe46c29b0c06500d63ea29afc40d080e0e6a9aec17500514d6e07e80288bdf17bc36142ef85363242174c2e907fe0bba9acc6cf0de54d5e01e8488a45b09e49165355821a048a8aec4eb08fa15941d0430588ae4572133c29b00e2086c919865d06020c14133435b88ca0d6a9a9c07105364b4a3f0c7fd0fc14ca61479328a5db09f4976426784ce4d461c28418a69f084c321847504f20bdc12687e10ffa207c97484a0a69b196438f522d84260bdc36f922ca45748ac339534b808e13c494e45778c8615da951c12925454d263219264a387086c1cb91c2a68f4ab4339534584360e443308262a687175428952d384364b4a9a0c7570e294cfe3ab9273267b0d0409d533188ea4cc299dc6610722471a962c4730c2e4b12127c213049d4bb6109864525d94afe10992e305fa4afa40ac643102909a603d821b072e09a299cc643093d4cde2f786729923086c6485335805e06c40455333822200a2998c55509414aae10992aa891311cc30b848899230e3c648532f8c8a4b02996c6170c7e1b7c33952d38cc24b4a429c79310a619ca995c8530f254ca63728672a64f04a40d38172a633072498c5325a472021294ac07d25294c8e29b85baa51b14342dd486188fa01f42b684b490b7019c94647a385ea193c10984752646216c43088650ffa20643ed87a3094609440b880faa6471a3436d86c28f3721b43cd532190ca216a98fc2d30c3a1a6a98ec7d7065521761bf855910ba4b0a98bc64f00d6084c17b9316a453084c914531b83964c6602180b2a62f1a3412693158d861f843fe8860a62702e407c5311821a02d23fac87d0fea0fe296ac65525a94b06109827725814c3e37d871ea61b17b424f530b8f261ff440f849d88ea1272984c37725854c1e0e58043015d4c163928375257701ac95d92c2a607086c6485301837e02ca8eec21b23b94bfe1a489f6a5d701ac97552bba5761f8297ec653238d4bee24f92f981f21e7c40c52f78ca61a0a97ac40d061148a6126832d0faf48a43eb52f38c9e01ac2bb52f18cae0a7c96cc4f325b14bbe01e8129091205cc40587ab90da1eaa976c377049d0d6e1ad83e886ab0d6c1aa8418a5d74ae4959808ea57b4af4045408f8426023a34dc68d0d354ba62a887228417082c93052958caa11f42749294a5cf18043018028870f0e1c20c52a188ea0dfc95092c325674acc40e52d58c564b528f0c47d0ca613a48f052e58d1a1b6c32386c2a5c7191c24f52e180be4ae296fc5ed24494b7610d8266a5b7195427292d98c561a1a96bc00301f1493e109805d011f1934927408d811a000404752d589ca1a02969c39104cd07060e091cea5a3031409352cf8c9e4892966c47325894b2e0868124a5931edc3e152c785821062917c50f02492036917880ca58b00cc24452c38426193c12751e78cae479a91dc21303520ddc91d808ca5830bd412652bf903a4acc12652bd8f264aee3fe881f24894ae623a864b0aa6128295bc5270af14ad68d588168aef15dc3f052b390761f7a3bbc77710154ac632c9189255f181436a52ada412212a955c2f704994aa62398621091115de3fe881f093d15d62ba85b10aed478e2ca91e2a54f1bec31a860ea54711cc03484bd0ab24a849518172a54b0dfc9474f8f806200b47c752a38f5a206a950c64b0ab2128294fc85101161e4641d8790a53b071403780b28743197c03984b4873f0e7c20283a0a53718a434351f5842247d2947c213251d4a660cd81990022042c05752978fb61e7e432879ea52b159c25a5293802200340ca5291842609ec126923901154a3e3228067049d4a361098129034a0ddc127885d82e61f743d6c85d0f594a2e15384f501690dce119815b06df0dcc1fe836ea513)) (q (ReplayFast.packedGroup 6 0x402c8048275270d4a8e0e793c1201e4a8c805900904ea4f1a951c1cf2546403a9e8ca1d279229829e7d00f00ca404480a86430dd24f3624f8819277f209c28f53bb886a44c29cac455040d3f567ea8f9ca6c700f49544fd59faa4dec52390a727760294048936326d3195c1328ff90a2d4d8e8538a4726f64eec0528fd526d207249b15369a01e4da4850909504ea4e229b4d00f25461554601900926cf09d480552a380ca3fb49b38feaa1733fcc7f6873b1fe93f5685c90a7148e4dec03893bb014a295c9ca93530392086c02081a10a2e4dfc32e923325ba1b3c1ba838507aa3f640979369201e4efc7ea90c1218e4a8c8555395a0163f6480790130aaa300c1479014a1733e749bd8a4714ae429c80893bb014a4e5485c53cba7963faa9cad00927964e54860827927114e562aa9207180542e69ca90b8a797018c7f88ff504f24dba9e4c459040d4f1e1bb92baa6f701cc1d0923b278e073c9bd900a98ef404428086f301a6146401485b1025e1014188901518ee40229e3c07324764e427fcc6cf0d11291e8088a471ff14f163778680948f291c7ce53c1853e01c405852bf8ca64c3a53bca6302e229da523d011257e291c0e59374948f4f149e0862b25e2073c29f836f257e145c32892d90d0202943678fbd2016402480d834905ea291a9e2d2bf274d4f0e10d865d25ba00a419d812ea7834afc853901103aa4a4415393638a2e4dfc328929b0a954afe808807324764f049c750a3a6c6428c13c908e94af295c2824921a57e47f207bc0f712421df27fccff9277b403c25c900ca73b3fc425c8fee9ff301cc91d939c8efb1e7c3be4f81a56a12823bbcf811fea3fc47f7864300ca00e43bb91fc9f23209c4074a579f223fe40e581cf0a7e048c52b4ff99ff23e449d493bc9ff33fe49e0c1cf0a7e405480587372035295e1b78a5720163ef41a4901aa77f15546018cc9064e337a3bcc06304263ef47c18fd9025200d405d87789ff33fe47c893bd8246429c9ddca712773403c80985551fb14ede80a873b20154ed685090c104fa42527fccf91214e01cc1d092552722073c7fc8a74a7230e849c84c7798ee40627fcc0a51ff14ea6039923a9f234ea403980971f224ece28b93b18ca24b629d4cf91247618ac28b86510d021bac2834f91a0223e4403993769f2340447c89376a747395472b85ba9f233e448539011074249547fc81cf271d0c4e22b83129ff30e7c80590091ff22fe413e9014a72717541044f91a0224ddc13584b524aa18f415581cf1f213fe61bb83791ff14c368d58484a5334c3424350a7a53201bc853923b27254e667d784b91f594afe3ba880aa14f429c94cc06f257e004494c5395a16e09e484950a7a14e4e4e95f8047008607149b9d37f0a91429e95f801100de4a6443081c3038a4dcc8535199a3324eb29c6d3ad0c2e00f49c5c84d25df46ac24350b9a16e3ebc84993090c8a4ebc8a4884b0ce64eb430990a90a0242e295fd2ef00de4e5403792bf24764bbc808826b053e0a9c8478fab213e018c9b784c12142071428a93298b9a16927c9c57f0b1a2b927c8d38d2716018c17a824d0fb61e7c07c80bb1f2613647c852bfa5de01bc8089393038a4a749d493a3257e0a6c7d590a32652427a95fc26b202216942eb9097a12e3ecc7d78fa90dd24e649225097a57e148c411914924124ec485b9245212d4ec69d7909326c24ce29d7c06305ea191412652bfa6121ba484b864f252e4afc95d53ad8c2e19ca9d5c65b096931de36e82fd18ed4ea60379393038a4e8c9d3d37720214e967d984c31f5d4e8e25a865b274316949cfc5cd0a314e7680a84cf20194e5e7d984cf1f594e4e977806f27264e5c9ca539b8c861ba424f9399a44e148a9cbd011252209ac805829b270d4e5605981c320154e4e4309391a02a404c397901ca71f405426c9012a71b3ec426c8fb2a717425426c9096a52f018c17a824d252e03ea853d0a1214e1cbc8515381a5664b0a977c06f25de02cc94e81bf26e648ec28b937f0ca24e0434286ef203d4e063158548a5df01bc13592ef27020a7c91d938686cb0d942a35389a6c23ec49b79094a70f3e748079009270b01949b75365a6ca49129c0d2ef20224dcc0e2938127073e7480a900f2653019432186e926514e06430937ba02a1cc480e50c98dd21b9c8645373a0261cec80a52ef80de4dcc0e292ef02564a62977c06f26f64dcc0e292eea6ff16c428a537d88ae0e6a977d23b0a2e19449609299025a4bba9bdd01100de0e941559379a4aa4dde80a84c3201d4dce1d2806f20224dcc91d9375a02613048075373855649549485371819e00a29b7d2450c9e0bd49b2536d8ece02da9b5c5cf22894a4694890b5098643029b4c47b01a600a29b3d2450c9e0bd413a9365903e1f841265363851e09d484b534f8cba0992997d32f216a12e4855532f899a13048545329893e2064413931f8a46175c2d253098dd242da566c6e706922b32977c681107618a42a652c18dde309c2d252bf83f64a9e1ba8198a5431ea40055299832e066c22c85d522894a4626c84c1216d495633184b4a477195425a522d834e4bba8fcc64d23f1483e035934ea3e7198492a47a380c61e8a8f2c0752531465602e9290a2bf09ec91d51538c8a48b2890c6132651433e32392be90bb01ac42e45358d1e14d243ed121219d) (q (ReplayFast.packedGroup 6 0x4ebc8a4884b275a403217ec1fb254e09420e5d00901ee072c0e781c905fa13b427993728743194431386eb0d050bf60e581c301ee0bf47d88acc85fb072c0e78b9d2025072e07b8611096e072c27a84ed26ce27ea0e5c063096e428c9b790a300c6404405384b7145a1ddc17e83a1090213ac0e59375216e217436243a187423fca516ca2b0afe28b27dad01d25fa406a7d7c4ed201d2b3603284b7248a207c3f09013039e2b3480a4f97a02613ac80743a1a1824ed4850837707413e467c8851e8eef1ddc2758fea8eef42d427390aa85fb12dc0e281c3218242549da90a10e6e19140318731218a431c3bb90c3219e0bf436e90b5049a139c8a48f9721552e767d780f70af6120427b90150e6a1cbc80e8b9d203528b62bd91f714593ec624d90150e5e1cd465accb50a2d3ebe8068f9b81ee139c85b872f0e6a3e6c85e4fad8c4e1a0a7d5c7b7225d3ea61ff81f6996b40743bb901a98ef0d8c2a34acda0164bb47ec4a578b9a49fa308c0f7096e09ac30884f509da19e41538a57211e425439c8733213231dc84d4a5793f63eac7d88faf0e721ccc7db8fb90df64c124fdc06313f64dbc85a49fba70a427c39c8733217631dc65a4611a02a03dc13584b720222b343088fa900ce191437489fb1f5e21947dc8fb51f6213c47d693ad1096452452b928e9f6b1cd463b8fb693f712dc27584e71f623eb439787350c2e3ee47db91530eee3ed2308d01101ee0aac56680ab015209ac25b80610c223f4c84986e90c86127c40c9209104e212c29193ad212213c49c485550b1a27ea7e9c0f704d612dc80886451fa64ebc37487df229220744259245275a42d47f5c4f121513f4e25b872f0e6a32d49d787df103a49147cdd0bb18ef1ddc28b4611896e13ac2738611212a1cbc39a909b21322e7632f930e8c2309ac3228b9d0c8a09ac39787350dd24ebc8a4884b275a19cc85890af21661844309865f238e1bec85683cf26812b3615580f704d612dc8088acd18ee3e6c7d48faf0c8a1ba49b08fd31f6213c47d6926527593f4e39787351f723edc1c98777241e3ed263bd01101ee0aac56680ab015209ac25b93cb18ee424c37480650c86127c84b920910964eb484884f127123ece2c6857f13f53e5e42593ac98ef404425b80ab18ee018c322826b1f660dd47cb4fb38c8a12dc12792bb22924c2485a884b09e24eb48544c778c8a09ac3978c771f2f06640fd9296996b018c9b790bc98ef09ac1ba9279257642f2566c26b096e13ac2738c77159a3e6c7d8872f0e6a3ee48ea8fb698ef3fac84a872f0e6a426c8ea9098959b19145668b9d95ca42aa566c6450e5e1cd45668ae58c2e1ba4339884b22924eba566cfef216247548574a95893e1b749a34a5786ea1c8a523c84b124b4824922485d8fb21f7c8d5881d248a42a49ab8fd287431cc48638645049e1cdc8a490c510961bec9d6934d0dba430a07bcf9d01ee01c452392a301ee01c452383a115991b0e059804102450e8680890a7148e0e8407b86c300e2495414d885d201d24860a3812e90bb404442e9383201606b4809485d95ca15549c190128f4700e48fe47778df64d32361c07124aa1b0c059804700821dda361cff500e249547f8864300ca127c40c8827053642e4374931e81ef3e7480480f7148e429c1d08fd9248a207c3f0864f00ca1b0c9c987a306ea2172361cae50d8605c442ec2f504a103de07b93a9201d1e8e3d18baf02ca32d23d1c16902ce2e723bcc24f256612820b1d149049d03de7ce90a7074203dc9e58a470ef2481c0b1477981ee0e8413593868d874e4c54a40f78742291c853901100e64eac36180b30056011c020804301ed058e3d193c9107503de9c98fd900c21de442e8baf124a058c07b80bb1f0521760309015201205840b38f83201a084c4e580bb12411de603088d520123e0c80c877901760bf43ce80f890772a84601816716d91e8e5508c0302d22fba361d011214e0e8403993ab096a18f413586c30f46402403090152032403430b91528f4740448538a4707424e4403993ab096a18f413586c30f46048c04f860308fa150463b47a393f229c40b4816727a11b1617a824c8d873fd47f58ff700c60bf436e824d0fb64524990884b266e1b0a1d0ca4720221b141d08fa900e249549cc93a5008e0a7c05943a1a14e1b147cd8a57148e404403383a127523ebc9cc864f0c561e8c7ea85a50d123ee42eb86d70ab2128c91385208f47429c3628f9b2022291c52b83a127524e642a08f9702523ebc13582a71f56069442e8fb90ca6145c960883a87434e947d99397074214fc7dc872b1f6d1b1652386c50f4601c4951c29f159b02cc020812301691e8e362807126f240423bec77d01f11b165238acd26d24a8c52b90a7202216942eb92ff09721b143d193b321211e8e05a812320224ef496c85010ca2405c3d190188d8b1a2436b939d1fd64b6432786511fee148417e882310b21b1297fd2a3201d2b369b482a72016404485392a326d20a9c5238a5725fe048c7ec93bd0a7e150428085172582406c1b78fbd202e069456652ff9fb20a9c9de853f0a820dbc8058fbd25fe406a9bac6450c9e42da97fc1a525fd4da68089377254701cc9d58a57148e4e827eac6530d0d295e808937500e648ec9c74a479f3a3f540e7937b148e295c02090a7279e4a8c052809126d2) (ReplayFast.packedGroup 6 0x49c2a32c6ab0d42183aa31c09d024d5186122945c9f2f11447cb545f857251760868308a8b70f4c2335443887e037c0fc813d029202440529253288550b6220942ca8b3036c0688028a8af04040615455845a0aa2a29c33506d951460718126a89f11342e481710e3608141c1944d8fe61f12a25c65d04c5502e21f940aa8931b3c185544784b651160828308a85b1d84a1645eb8ec217aaa21c0df03f20bac17281490c660902a20c42f0b821a5c3a9543f82960db2a1ec22d06d550ee2199418a873149c2b854378e060db22ccc59923ed50d60a9836ca867167c8fb543180ee00a2a17c0e30a0d50b6357875ca8571ac4a14c0e305d5509e21b9418a82b116ca0a54258afe177aa11c13503d950868a08834a83f1034173541d880e0b9aa0dc15922615066229846ca82f114c18745e782d20e0a2e5c5cb0bcd5056084936aa8270f7c05b45e78b22179aa08c65704c5503e31b823ca81b21dc3c28740a817037c0fb540988a20f3489b5407809e08ea7fec25306113da6316823c9e9311441ea846a9e8f3ff47a4806b00d23d1a7a4cffd1ed2019c7a44ffd80b6017402f8ffca4430174264864f0116488425054058c4a4c7aa01c1bf24d9500631693ff808a08fa9fed3a909da061405953a989da4ea29fdc05901094fe60d7930927ef1f34046514780ea451a9fac64f04994fce918931ea7e317b412653ef80ee3ee29f6c03124624f529f5c6450c324fa63748672a7cf18b434147798aa20dd43bc53e580664da27dac0771f694f7601793dca7c7012c11f4225868a08929f0c2830c460d2c04293df8f9a08aa9c8c04f27213fde3128ff6a7bb135424353db8c72014c85653d9809e18dc1b38240a7af185c9b053d58c324c7a9e9c61727a34d8404453cf88a245fa9e6c80108c14f2e32184cb0062186442953c58066022a8edc6190c7e1b7c8ed931ea77300b49dbc05901114ed614a8c90a767159c271925490a7214c04453a58ac615842dd47d18fa208aa9d0c1b501192a5631f8a94a73b014c85753998c464c7a857c299215d4aae32492aaa72f209c3c75391854618b49c7c35f04814e263148680a70f0d145f353838c4a121a9bdc647005a48929bcc33507391f763d487dca6ef18ac9bac4ef0d0d4dce044936fa47209329b4d36101154d9e32a84e90d0d4d86977878ca6b7195c343535780f642ba9a7c66304c90b7e1ac82dea68f01c405953418dd2130c33953378eea1e540655205838a4812998c06d02360714057531f806e0b3c1145309807a4c161a2822aa5ff13d402282a525394bf60338377049d4bb631b8240a137426c42652e5866a115c1ce52c18be608fa95ac43922f14a9e31684ed25471954343529982a6450a93cc179025d497e03781c30165489e152804500e242ba907c62d047d476e8e4884d0ce54756293925ea35f00fc3128487068a466640987810455433e01f90c78c4a4bba862c06b0c9e4aaa861c9250f9542fe5238672a16b0a1426990b4a17b018c17a8645245142ee36b868085bf0b7c11d50b98a5604ba85bc65127891f463e887a9027542d631290b3845242c68cf8486a15f195c31690ada5ba09941208305047d29c631c824082c305843ba4a1d94e227e40b38a1ca15710cc233840705d542a631c823ea14f01bc0e180aca1434bbc40b509f808a08ea84dd1c90455425e03984ed0161424e2ea91e8a123011c27980b097e30e941cf837717e1423e01f8619201b4e2c3394ff7807e121a572c64515c93ec61c791b11f624c0a7fac64504fe09327f9c5d70ee13fc602e827f26693fbe327806b05ee4d927f5c03d09093f6635886f29fa7190c26193cc9f730c1c32e91c09f6f04ac9ad926c9f6b0c1c9a74fb184a6045c0cc4fafa3321e8a7cec06926613e6e33091da9f2f0f5423340f781ee3e72291c58d0a450b7616e8691017d32d62288468973b00e44114aeb8bb61fe441f48238a3e209441191ab24124a62566c06525c60be497c4a2d866a0da242ec66104c9192e2a2836a86bb0b04307435b861e103415f8029025e0bf62d8851881f704bc01440f781f601c407b84b706ba126c032885d05364d4c7038e09203a192c24f881910364c843d682fd09ea195c8f3901304ca4b749dc8fd90e5a0bc41ba93272036407c7de862903920d6c34182670de24064972901685fb019425b9353203a192c24f88172356405417e872b2026406c278900d0c2e150c243803d1f7921761ae849b01f603dc805885d09ea404c39c87331969217680590150e621cdc80e879f20351f862da85148eef4ad497146118936145a1aec0fb01ee18443bb885d0902199c3f08e551cae13dc51681cf05364d4c85e872b217642fc28b826706ba11941f44a2da13e1cc439b90bd21761e7e330930e8d271a4c05fc0bf05851846308879f201d217642e90b709ea42d242ec4eb09da43023f0c85d01ed0bf617e90148f3f03dc27690148c2303ec33382fda76e1cbc9a9901c84a3115423641cb8b1a15fc57540fb9f3a402430881cb01ee12dc17e84f3201a0194922881f0fc2193c17a825106ea20643cf80fb01f2000c40b91ab25523f641bf8fb485fb03dc25b8611270a09e480a40fb85fa03ea4fdc61d017600e416980cb235e121a308d00901ee3ebc07b86111f2d217627590128c23404407b84b71f36481c80a86450dd2)))) (q (q (ReplayFast.packedGroup 6 0x40447708211059e4f5428793ab0f961f4c0908d8f0ace1e444468a15017601646f8816127f5362e29181e503ce362c8e68d179a2e135ca824d179a3e133c68b4d8b8a46079c0f18d8b19f634ac68586df059e0a149ea87cf0fd254241958cff05e2474e09381189b1707940f384df0522135c26e84cb1d863bfc6ad8f8f1e124044770847b0dbe0b3c9ea87cf0fa61fa43c8832b05ee39f410d93b3005237c402895211b8935d678d932d1d8d148e68382910a46141c6c58d5f1ab61ba46ba4d8b83ce079499f8d8aa2cf165425a4fb9aa7237a26c5cd070a46474c6c58e0722ce4cea6c5c2910cce16d42dc93a327da476c02e805900b63bbc73c8d8b1bda3ed47dc93d7871e0aca9e5c1e503ce4cfe8e68504a6770a449f691db00b23c6c2878d92a5f7031c3ba516785224f549f691db0fa6016402d8791011a0684a9c8dfd0a1e35da6bad16725f6351c30c803126761e343c891ab10a24cfc3398d530c7e19042718d691aea15949d5533f9a8e00c430c8486a677023404481a100b64cea97dc29122ce11f40f281e7043218cc8e680291aa600ac0278d3d25f60234a9081a1267754e46a052fb8f1a1e448d5885125524cb49d68d6d1ad21904322868f1ae2352c37d923ca2cf07940f38d5722ce190c02f91cd1aa600cc8f9d50d2759474e0169522a2cf351c6ab8edd80be4f2a759c6172019399e2da85129bbf01ac8a94acd81762b326d9c50f024136ae03292fa9a5f0a149ea46698aca4cea291c5070826079420081e70a4619a467d8d170c6247341728d0b050a476c695868f0e6a34bc69b87570dda1aea699c02d03ca078c0468089034206d40d5805d1c9a377ca878e488cd30a442bd85070826079420081e70e761cd43978669239a0b946ba8d331ada3acc73393ed23b6017402c8f351d1e36841c88fb89aeb0a446b88e6b27da476c02f80591e723bdc2878da49a67079c0f291cd052215146998ebb1aea39bc6d593f727a934ce2a286fb03ce07948e686310522100420787570e2a0da469986d70dda3b746d9808d1b5707940f181a1035606c46d58393032936ce31f85b50b721e343c887a710a219cc30c8d471b6600b49bd81b1267e4e8c094865f1bbe15b48e94edd852235a47318dd127aa06c49fb4d338c6211ec0f281e70d7618248b346698b723a6c76a8edd0cd23b62291c57b0a0e120439d87350e5e34cc14885229a6716e46898d2f1a6e34cc334c62f0df61d5ca3f85488a471cbc39a857b00664f5c962880b23564824426932d0a464eb437486692a7a47cc02f953f0b0e022a8f9d1f31de519a602e80888a474f5c96291ab109a4cb440788270e5e12042bd85b90c86191433485470a4647ce2da85b91dee39e437d91f28a4754f4291808ca7af00cc9eb553f80be1282a9ecd5b1e124ee42878d8eaa771a3c91e4c778b7215240f281e10b7231dc0ae553983ca078c2b38196aa6f08dc172526f83ca079c305926eaa67017c1439532aa6b09eca99c1b501154b9e0f281e725cd54c62da952f8ca21954289530d81124c343c6552d8c4e54ae3758680aa53131491255278c5613bc9ad55258c6e1532a91c29129d9548602d81a30109547e02380430a91547605d80caaa3714fc1b84f919f22121aa8cc4dd0a1e3ba242bc8571022121a245c48b0fa5545e8e487e6aa2b545402980471a15545668b80451ca1544e1c79292aa233b442688f08aa1f0e3c0ca550da6560222a85c5c72975542617c832aaa0f195c13247d785ee192402e832b0fae0932a82c4dd1d85540e2b2839c891720442454d9d9b3a0be417a8e8a9b3b16d42dc8d8305ee3672a80ce7505ea361aa7fc47d0a2953e60f281e729f153f6054867f09f553ee91c8088a9f308fc10c85f9005153de2258460a9eb53c427994f3a9e609b41418d0ea9e7392413b8d0aa9e353c414282791c9153c672e826d1d0953be8d592a8a9db190c912494d83ca079c4a6894b005153ae0b381fe908b10f442254e98cc601fc9ed43e182b205341f054e784a60f5c15854e582a60f740eb54e38d3e1aa430754e18b7a45cc3a954df8e9216eaa6ec21d04360c22a6dc0bd0b76100c0fb54d98b7e508aa6bd1970092526aa6ac189031e00a2a69c6ad29a3123428154cf8a4e164c2a454cd857e0c3a387c47b0a051c26384870f0c1d532e22c85d3032247a2a64c45902fa081aa63c5d302fe0822a62c5d302fe47a2a61c459031a081aa60d1bb0bbd52fe33a84ab09ed52f607381f8a977080ca5cd1bb0bb552de2e8851aa96b171c5d654b384a60c32a58c093024952be9d28514a95b110c3ad54a787fe529aa22c3ff07f60954a2254ab81c252a2188c0a5024d0c361888407061952a60a681f2a90b10eca4254a7821a1b3c18754a58d5a140a643c3bd0766321aa51c14d0a9152869af830aa93f052ca4d549d81c2465aa4dc4432261526607081f2a92f114c18554958cc2098aa49c5bd106946062299180a92312c428a548f886e1d72a46c43503e9522e03b8260a9134c0c28b548790c249541cd5485829607e2a41c633047d50de0989436a903114c8bf52af8bfe4abaa3fc3630e2951f612a825b07c90b1e163834ca8f718cc11e547984a60c2aa3bc23d28eb18dc319875ea8e703848d0547188861d72a37c6cf021a1462a36c4b30a2d51ae3b08c26a8d3054c0e8546784b6) (ReplayFast.packedGroup 6 0x37f43768964818f104c9e58e2302c2141c20483091a8e031c6ce87a11caa00dc1678e711a5e1f3c3e98799102236a43d195009b53547402392e724ee1bb46d44e719b2e0bd47424e559c920bd46bf47a18b6a1bac28292d50a29031e6a3840908260c2449c840127960b9428381e10b6a39c44a588f7059e031c72a8e491afe018c282851901f21e843ef8db31c9253c49d78e5c9ce30584735cdfd0a09396651a809f178d37f60f281e708f6011c0144d47927205840f281e71aae11f46a38029008e14126a3c40908260c246a58d3b05ea048c44849399b16126c200841327960b9471181610a0e351c7338dc70a0a53c40f281e7008e00a46fe8e591c0e0b3c49c80a9111539664ad8e4d859e381a6fec401081e130c2608e5d1e2a14fc2a082cf1e52372c1b8834b12a1371e28381610c4e54c437592370a09351e24d85b51a96351c2828dc71ac613cc68985129b8f09b42618dbb948e4faa6c5c47b0a0935c610c8045005134ce209840903ce078c08c850f061524e60f281e7126e24e40144d2b8936399a692c3471791347e73a8d1b84ee4b3a556c4b90072147c5ce8825000a058e3cb80ca82c3058c2da85130a0e05840b18aad0c4e1bac32891f10d01344e31386eb24013406044878d23564b7c2434c9184d616d4614c3a10a252b1e32b868295631b8428f4aad9ac634947818ee903ca079c556933f1cb92ab602f84c5005a0a0c96f93f282c705840b18e2e8d7b13448cf8d8a82c7141c68d81630a0917be2f78ec709a23bfa2f7c4d509b63b0a0b1c5070c4e079c0f2847d02c6086c0148413080216d420791cd09ca014417292550a3217bc35e8d0119224b841b48aad10c2075c5638ab1059e404472c8d331cc61e3c590c6e1277d2ab6200840f06d249542da85b90ae62ab48d88185158e2ac41678e591c9a1ccc7354ab183c22c846148ab1026a371c0da8dba958f100420783691a8e34f46a781af068a2b1a687c10d145132462da85b9053a3244685cfd50ae53406272866319f60a749ba4cfb8cc633ec8e08aad821a29d235ec50702c6100420981e703ca473417285ef09ca49542a8847d043600a4028802b0cc61af46ad8d471a7a136c1418d5f23c24a546b88d4100b604a40d1952127c21e2c6b687ab253605cc14e837b1a9d1af62da84e50a3249540f381e508fa086c0148051239a00ac200840f0d7a40446e282cf1a163bfc0d88d0123ce0da47508345146e2ab40868185236134061418df12a421e348e482251a024b6a685c2830cc64a546f8805b034654849f0878d1e1a472494d82251a030a7475046bd89ca49540f381e508fa086c0148051239a100420784db0d7a46c49a7829d06d233ec72c8dc71d4a0b3c0d78345155a06140eb4cfb8812103c8f0929507391af627281e703ca11f410d802900a247343138663021a33ec73182cf21761af267dc4e503ce079423e821b005201448e686270cc61b8435e82cf1cde1bc434046bd8c4e290437886bd14460a0c9ba8e588d7b1004204840f053a094c1b48469147228dc51d83a71d7517be0f381e508fa086c0148051239a120467d8d1f1a56545437082cf25b63404200840f053a344c1b48345185e1bc469b416383ca079c0b18cfb1a3e343c35e8dfd1a560bdc32486e10a0a47346858037059e0cac3f387e5239221642f782289bfb55042824d1b9b66141235ec1631a1e346c283862703ca16e40f3826b04ea53cc35e8d1282c7141c68d862703ca16e40f3816304d609dc14694f31ce21af68e6939126ce15220b1c5050d7a058c6a5805d03ca079c8e695411f1e35a46a9c08924724aaa35ec1631a96356c68d81e503ce134426d8d531abe4734aa08541252a3e3c6b48d3d1a82068c99241639a3607940f3802d1d2e14148e681631cfa392426d8e810a824a546db8de100b6068c9f0853f1d1d058e74b8d1b0a0a5504016805d0d7a3c2426d8f1b23a6478494a80851e7237f43c5864d06fe058aaa0cd1b1b66141a8e9cf1b0a824a546e881a31bf91af620981e70b6a10240f186bd0616474c28c553d9cfa134473a532580ba4c949554e979d2e1412a91c08d2a4206c46f092951d01467e8cf93829d2f346c32a85070826079420081e7239a13941728db32a46017474b552383ce07948e686272a463a5e73e8e8b1c921b841678c490de23a5aa91c02d01121e3c413878b22924aac34086d70a3e3c226d9c6eb25a9346e0b0841303ca10040f38d631a4a3c0c74282772a463c9468d8ecb239a0b9472e82ad059e36cc5114d1baa463c9402e8277005a1344044878d0f1646ac8a484870bda21b468d552380ba09dc01681e503ce1b8417b92ab0fb61f7c3f487910656022416784d11cba4734765550f823a28920e6c1e503c2013c1af81cd02b93aa61468ea8aa1b352c7458e79159a360aa82c02d0066354aa3fc6550d014fde2da851aa7ab4f549fb8a3b063229aa9fbc317063e29029eaca3514a20c94525533b8c8e4892970c283051a39328fdd1fb0195452e8a592aa9f1f00c40168d469b170a0ca024d1b8a1e365a67fc05f24464b82446c3090da9148e14c868282c3362c29181e503ce345c8e6816119f6342c68f82cf006e0a149ea84c30f9e346c3cc850f2a3a33fa0b0c4010826079c0f285231a2e47341728d8b096e078c26f829109ba132c77f8d5b1f1e)) (q (ReplayFast.packedGroup 6 0x45248fe8e511cea086443a802900f207326a9c1e503ce015c02e8029043239226a5c0f51a82283423e939b0d42352c71a85010d421e343c891ab10a247f49f58e749a9702246a1c05d1c153506506847d01ea020471a802b006600c4017939b0a0239446df863318520b8c121835f0561283607a8e35141a34ee01985011c2d283669d8a0d1dc134ee3508d3b0f1a022402f8e1c9a7746ac69d91fd1c2d34ee2808e34891346ac2444a0d8d4253b2451c5011d8507362808d8681eb1a8406380f51a7601dc0e68d971146352c73c937b1d15228e35080c71a7601dc0e680f51b2e228c5069505005a00bc6ab8d691a7a377c30a85451ad9283606380570d4202243c591491fea0bdc3508645244a3bba451c0c700ae358c7428f25005a354a0e6c0c71a7601dc07a8df7039a3ba46b18e85005a346a0e6c0f51a7637dc063807500ae1a840e687df0f2220740449505005a00bc6ab8d411a7a15043218f9d1abd073635080f51a7637dc0638057039a190c912849f005a20646ad88270dd2147a0e6c6a101ea34ec6e58df7039a38d4063807500ee39e46f692a51dee19646f98efa839b031c03a807700ae0bc408281cd1dd239e46a18ff4839b031c02b8475039a358c742802d0c9e4dca0e6c0c700ae02040f08e6f1a863fd46a58de127da1ba40168e49145e228c5068a7301120ac427e878b0f1e07343f48db7065604a497d4d43818e015c3ef87911a860222737cd5b1cfa00b4a7d8ff49bef4d3c78184cb1dc1372e6e58d43805a350a6e5c0c701ea34ec03b8e350dda3bec6fb8dcb1a363a126fbc64309961a849124df38d1e1bb436a4d979b2e132c6e5c4c51e05365e77484dd1dc135fe6bf92e31cc534ee3f080f5818e02043508e350826102403f8079061203d491f82ad0242467c51291d314460c64517479d9d0a3a2c9968e7481eb0204063807f0f3a0ac403c807d00ae34ec07a8d9709ba363a07ac0810d42372c26e8d1709be37c46ad8e7d1dfe00b405d82f50a8203d46e2878b2a41372e6b18df71d0a39c4781802d0176136c07a8f150f160734a908dca9a7701e403e807f00ae1a8469d8d631bee365c7428e7129fd34ee350805700fe01f403c8da90b6a34ec28c4da99b1e37c46ad8e7d1b5200b405d82f529f134ee00d8e350d1e18cc00e865b0c1e01e403e807f00ae1a843748df31b0635dc69d8645005a02243c587912292214495286731b4a185437d8da09be701fc3508da90f1645249d78e0a9b534ee46a14d0ba36a1d4a3cec0c700f201fc04086a10f3a39c46858079095204845144d0b89ba1e8673e82f51b1d1e7620480c700f2104c03f83090102543a350ce3504d61a846d492011a1630a4063807f0f2f09ac3508da91a1630a4063920100ee36a42da851b0d1e1a84135840f0b7248043d0829105063ba46cb8e5d00be18cc61480c71ac60074006802d017648f4120823f06c20b14380934505e203e43ce87972a391e861488ea88d431a8413586270f4230a46f992f68d4316d4a97840f0b721e841358c29018e003490786270482007410c86830d42183c69bc70b0e0130a60258c288f431e8413594f30cae39bc49c8d369cdf1e84a79826b0506195c73789398c4e24e2a8ac04f0a9d47fe024811e9b531e846834d0b9c0e0a2c7174c91830a075263bc1bf015930a631982e3047d1e8663b8e0b00e230a413580c71b521e8263bcc2904ea383a614c26b18ee073ca8a8c9125a647fc0e785b5038616e49698573275230a2648cc770386073c13585b50b723244910862709da342c9d44c9199224882a8cc11b018d5456135806d00e201cc91085b52a2936a61718da8aa2b0e8428d4c7798ee53d60068041018d39ae0f281e71cd531dea8b8c76a9e301b43f04c77a9ea545413580b3015a031c08d951929e213d463b551983ca16d40f3821b02c153d6a8a826b2a2e02cc6fe821b29e9545e2da9202aa2b09ac2da8633047e0b8c90180c6aa03203499a47d18c460d2c3e854ff805a4ee405d94f981ea1e2aa02c2a326cd4f2e13b82f503520ddc9fd923904914e6e0f281e7043601fc01453758c4a00fc918d231045135c60f081e701da013428145f184e20222109c1e503ce35c207ac2130f364524126824901ea17c40b58774a69f1314a8c52a18c2609fc33951f39a2e47cc7614df39be6474c950533f9e124aac73e52e18b8210bc3a952dfa27e1182950c0c700f2399a93bc07f269d37ce8e9919e8b0b16140b38df2a46f130c9cd52219c5e09e4705520184ee0a4474251d38dda39128cfc5b50a3142ee17a8a24a16334bc7ead51706553ca699591209e3713149bd4f0d85ee4c749554ebba54204ea752c1ab0aaa488274bc03f0c4a42c4a024e599d2e396425e84d31dc93a5e75f8ecb098e3b1a72cce591dd139ae2fc85fb0051396625d8f149c9b130c2678ebe82c353fc01440c782c2031c10d8e6a9b8f11f42894da9808a53e249cc6f10d051e8670382811c1d031e0b085070826100420493cb05ca36a4063830b1cce1e8413594f10c4e54c427686868f431e847268d428f4339644a640c7818e141c0b08e232796100420982e51272371c3d04da9818e24e4200841327960b9471181610a0e36a46e38d469b531e846a3ce0b05ee38e23d0c5b50b72143c6ab93a31dd20b3c69786e90fa620443d18ebf1df6) (q (ReplayFast.packedGroup 6 0x228e954834b233121d6015887509ea341a43ace351a26399a409c51d1c451e3e0158d068a3700fc3128228839b16d4036851a81eb07840f386b101d900ae71a80f5039a12dc6898e6701ea38d42da802b018e01e44518518872f01e4699402b839a38d4280847d00564e6c20981e50812079c1cb80790a1e54f4a88802906160bdc4c04397839a12dc71a80f50caa189ca95919e839b0e5c0e68e1c872f0e5c01586a11c6a11f49cd8501141a21d46a18e1708fa4e6c0f381e500520864409803301121e2c8a492ab0a1e1e3a43ac47d00564e6c43a805d00b2360a43ac40908fa00ac9cd84130612079c0f28a0d0052086493783971c6a140435088751562361c73a8e5105ea00c44bc8089094a1e2c8a4934d0d8a193476c4ab1843238d4280847d00564e6c350803301121e343c591ab2292204c9c184871caa4fc2506c39701ea38d4280847d00564e6c350805700fa228c43a8c2905462834019930c941b37a473a8ed11d3619248af48a38caa189c37584a90d0121d63c788751d864cfc01994fa8f1f398c3c78ed090eb1b8440992ab277e1f6a409ce491cea1e3e018879c872f073401586a1018e0e5c02b801d1dc24e6c03e80791b510e5e28280c7003a00ac71a80f50102104c20483970f1e4e6c03c8309024229346d98d9c8f1f031c02b81cd01ea1a8471a8d571a2600b4044878f104e204a1cbc505018e015c0e680f50d4238d42728d57005a02243c78827102619441cb8efa90272ac477741cd81ea204c0e6802d005e34f4a8285411abe3e3c9c88d4f0a8a1ce46b648139c6a34ec0e6cd2b039a126c71a80f50c4e1a842da868f0dd6204c35d8501058a0b8c07188750a2a228c02f93751a3d228e0f381e3060e01dc08c487580be340472848138056073471a80f50dd619443c08e350d1e126c2da86d5021a14523c0c1e103ce1ae407645ef803a491a0e6c49b1c6a03d406385ef0d1e1bac32881cc8bdf017c35080890f1648248a48e3501ea189c2f787810cae48942f686471ad24fcc6bf82990d061bc479e4781893654346ce93f48bdf017c044878b2292031c03b8e392556382a0e6c5b5039a1b521cbc5b51be6073608a85148057073473380f50056195c0e68e350b6a1e04183851480570e5c0e6800d018e012c026802b0d4239d47248e7900be12fc3ce439780ba07340158e3501ea1a841cb8e670ca21e0417885ef0df63bdc32693728df7193c9b245ef9c6a1a840e680f5072e399c32880130c4e0054347860f001a031c026802b0df601740448d1b0f1a3afca778ef2872f0034063804d072e12fc2688ee0872f3afc2628ec2839b0034063804d01ea38d420984090caa0734122839723c24a54274952d061617bc71184d11c2d17be2078409048a0e8c6a38e411bb20dfc63143978caa012c024804d0056004c00680151c6a189c2f783968f3b0224863878c8bdf01342f7805d00561a84044878d0f1646ac8a492ab090e012c3508e350bda18941268e6305e21e0634786698dd61b521cbc5ef00ba1a8471a8dbf1ca23b1c1cb9335264a4f843c58ed11daa4524347860f0df63b64326886d0a1e361a0e6ce3501ea07343c086690f39202631293f88f3b16e400680c7009a01242a446698caa003431385b509d254b43348cfb0a311e060e680f5001a031c0258049009a00ac3508e751b6e392431293612a45073600680c7009a0734a9e80f5001a031c0258049009a00ac71a86270d4213442f78dc520224a5433486251be23a84a9087cd261119a614e9366839b00340638049009a36fc73a81cd072f06c41cb8ec6839b0034063804b009a39440248dbf01ea12dc01586a10bde48ec2a8865523c24a5476c8de900b6548409493e10f163b543d5929b02e60a741bd8e9a81eb020471a80f5039a140468b8e2e872f06840d18fb8865b08640258028839b38bc07a8e35039a0cb401988a2865b073450680f5065a0e5c3ce847d0cd10e5e07a8a0d039a0cb423e83970cd34e6c0268ec2872f28340e687810d4207940f38397239a40447848e7d0c3219a23c0c6a100ae01fc03c87811cf91e7673e805d0d42143c3c0cd8f29f621d2334c05d22a50e5e0408f090c7e1b7c73e805d23e50cb63508a0d0c2e07349b0861727160224196850f265a3c22196c0591b1d073650680f50d4235040e6800d009a0124025879d0dd20e5c2878d4b0c2e4e2c99693ad1cc6374432093f91e723abc1c8925b05e219a440788130fd21e4c3c0832d011a08ac22f81a1234519a699692a910123cd43348d749a97078c7288dbf0c323b4431f8673109a21448e4879123ea0234a908e9b0342544c6f443978dd20134025804908fa1a8471a83971ca236fc6c3861900b202243c687912392214411586730696190431f8ed51db2352c76843978dd21a848fe81e3102646ac3c9884d011202349d6805900b606843208d771b4a0e5c9494d4b8d1e1bec317923c8f3b03d40e68049001a350450686a10f3a0224046805d00b606846db8de12a7206c4740479d81ea0734025804d0026350450686a10f2221446a58d530f2221443c691ab08fa1a8471a8e750f3a1ba4347865b25524eb474786410c5e3a4c37d860e9aa71a843c8885127d5352e7288e490c2e1ba43228672839b3504506847d01ea1a8471a81e503ce4e6c2808d4b1aa602243c6878b2356) (ReplayFast.packedGroup 6 0x10ec9314faf878e0f245524f9b82a60dba574c16903710d7620683ff08260d7254bcae902e22a5a7c9c13f005132ee8f4916d03352e7e56a8cbb02ce2e7a7c7c3390e013e061b5836d009e08fa4b0c95f12c2183a79ec33700513ce661483709e6b0c2c78a830e9ae335c4283435da2f60d7420c4f258096483a78ac07725b907060e083708c770ce420c449189221c4c31d4e9b9d360dc242ac8550f9d3c2603882609e070ae421c802b22ca0b9277fc48d0b42153a77dce4506093bde1a984189de705640fc4eef8a52151a774c44722e53b9640384609dc31684a514edd8b92080a76cc43f01d60baa76ac16503f93b4615e86949d9710eca0d4ec782e23b0e2e482009d7f10e40ac8eaf81d607e2754c2b922693a8611a860e9d3710341764e938d8e1b2c3074e8b845a0aca742c5d10a313a0621c82391cfb0ae41734e798d921b343074e759aa6510a738c03b27c12e7625c8b9c907712f441d4e6f84ee4c92735c05d2795399e32292a09cc70784a6d4e5d8846538272cc05d2a693956264953299ff132467f4e51850a4fb2726c03f21692a562618a949c7b09e485e4e358c864d02714c29926ad37de2678fae95cb133c5724df380ba457a6f8cd870d41084e31182128d7b00c435e4ded8b9253aa6f4c02f2a41378621d943e9bb3109ca114dd1887250f26e5c4df1fe1089601d82249b8b0a148ed4dbf85163b726dbc037270536ce2c48f928d8b018c36248d3885e234a6d4c6591be5369603794029b3b15a47cd42df80960b7a6cbc07d2765364e13c93ae9b1f11549b546c18db6191c17c86c09aaf17546ab48938c66224a6c3c47d2735360e02990a89aff0a94a004d7780fe49526bac05324f535b622a94c49ad316fc213858d0bb6469ca6c4d63a26207dc05e91b89ac310bc2e087b7228207b4a1b91509abf10f40a9871106d9356e12992709aaf116c08b820e9aa7037ca424d4f8b8e15fc0b8855f225a16a4a5c4d4b8b8a16fc2ed4d479ac2357c2dd4d4383224f223bdc77b040135062038d3d87f60b9a699c0bb006a3aea68fc5c902ce080268bc10b023d344e2c085de9a031d8c8d64cfb8baa2ac60859144943b115c7fe4a0d82fa11641cc49a1881a0ff411682e6927f0c2c18780bd2861248e21c941f06d5234e2e081ee9147228c28c48a78d721d723c4c7890405228e93080790a25224e02582e304852226317953a907700cc30b93690c8600cc30b85871f02121a360c68d0d811e8602e8ff48f1f18cc170823e8f0347549d446a189ca01fc2dad1d524751616037812b037e066a196c1e503ce0cb2115c5650e45084e1a5822a839b00fc9774161a456093204cc075033d00ae01580991a0d026e1ef82a88133026404d80f580da546204dce350426026c07a80730fc103d6a7a81e50b6a079c06385010bca03d423e939b005214647118e170812104c18484cf099a3c546c98e810dd60bd44bd851d12f903d670b8e290976387204dc09929ea084c35081e50b6a079c04d80f502c235ec204821b29ba25e417a8e0a81eb53d40f285b503ce02a40b084090436537449d8e0b05ea35ea04dc4130b6a10242dc81e300e60254038806f01260244184857117ba20ec4534099a9ea1a8471a81e503ce026406385010136086c014847d11460a7c444409ba9ea079c0f08099018e03b41628e350a02345c0e684b70d42078c04d92611a660bc4558887519f5026e04c80c729ea38d468b81e70826079420483090136395444888930051026e35081cd096e38d4a7a8099018e14040f381e101da0b1407a81e50f1e21d423e84ed1d963b0c01486e9114902660e682130d4216d42dc807300e2026c04c806d00de15c420484130612078c51289f3142628ac0b388a6839b1a841098781018e1024038841300da0c242c281cd00e616d42dc806f0ae2078c73887a1114e28a404b8a1c914f378417a8d768f431e8426184d91dc9161603985b50b7201bc2b881e3149a28945278a17012e16144fa41cd8f02031c71a8d1300e607323c0d4f5042638d42da85b91a2e14043c092e700e601c4036806f0ae203dc3c78e590ca24fda3c7c1e703c203b416286a110ea34023c0ce3529ea079c0f080ed0d6e140468b878104261e3ca8b926f016202bc451847d27360aac1ee87151c7a38bc39a8e28914738d40f381e101da0b1468b80f504261a8472c88a71cba3b2c43ac62514191e3ea7a8e3503ce078407686b71a3d103e312803f1145084e71a887508fa1e3ca7a807309d64e6c73592e7018e084c20780f50d0234aa207c6a10f1e21d403984eb08fa53d49cd81e703ca00a410980c71c6a140497384b50ace457420784090746234c2da811b0a32344c71748d3818e53d43338d2b0236385c71181e3127e029426789231342234c69dc1651bb124fe2048413061224fc49d84cf0f4134ae05780b1039e0aaa68fc0f50d0121d60158d0710ea38d4a7a94f1018e14046958d1f018e1a8471a85b50a26145408686cf1a2e229a695c1e30b6a079c28a95190231347e7268ee1097a3b0a43ac8751c5d345e0f081e705c603b2680cebf1cea4e146c348a783c2079c07682c503ca34040148d170c2e283445390109a2f3b0c453c6e9114d34060f1821b0fc249841788ab10c32283467dcebf0df639d2558c5b50b724e8c72486fb80d61bea506c03f2165))))) (q (q (q (ReplayFast.packedGroup 6 0x462011c5ef00460462af1c50f09ed578615582a901561a02aefc3dd0466028c154544d889a5132aeec115061956360bb958ca73717549cd55db880a4f8a757c43f1d5d57661918c10abaf1a2483e4c53981a088c629547ba8f64a146ba8508832306446ab55d588461d4a908c65f2421574e20591d4aba3175437e8e92a75f1f143f993aeab9f113466055cd856e10943bf53af86660eac9d7475588521d52ae5c3ab06a1569e8c9868f2b4d56be29395aeab8308bcae055c98b421782ae3c441083146162139184a80319f4a0055c58042006c08c438387560e0aae1c69705d12ba62c38ae8a337466c6ec55c181d20b92adfc3a72af155c622086b92ae245daadec333069d56ee22b91908dff1c8c37f8570ab7314c438055b78e8e0cfc20c55b58ed250eaad9c6af0ec6523aa2dc45128b556c625284fc914f110445355af8b2a152aad6c3bb29b63762ad5c21904360aaaad4c22f01d20ba2ad3c5f30da9569619d839cab471154ac4c43308d9456657a813522b155f62e0957ca2b3109c67b9589233645623acc6ad0eb1491e3b19246ab4311441e98468ab3f1954307559d8d5a5432acdce472b3339148ea559781de057cac9d5931439565622687f1227a0e040fe824501de0c22ac9c40d1ab5564636794b2aa7b54f43dc5185a30a2004ac7c3bd08c1563619d8d5aab1703bc50e558999822bd41998705026a0d42ac3c25b0611561619d8418ab0718b412055818f7e21ec41a557f8d2e142a8f1c1850ba2478aabed57322e955ee4009579888e11828c5c42f0b821edc8a0918a9d8f1134763518b91a6462c3a955778f6e07b2538c05314e151360b885c90706513410055758c521c52ab9c8790f0e3762a18c5c1085e50c4469557185d60b9c976c04b25d955bea918770aadb012c0248368aad73304ab4c71b19d9559e27c84ff094e1a0aab2c4531a0143ce39190f2802b008c00a80ec995b19d425384fa95ab2b54656556388764f2aa42d539008a0da29e5c14b27c6521256acad5279532b656a8cacaac310c4926555f8d9e14622afc5a90abd5576316862906dd34ce21791591a66234aaadcd830a154e0e2e89382976b05a40b28bb4a91352241865559891a1522aabc62f0d75555615f80c2aaa7087410d830aaa730da4a9c823eaaa318cc35d554f84ae0c32963c749258d553636886d30c1d552e2938593091a151a8f0c77f23c1552631386830bfa1aeaaa3c18d030e00a2aa2d4cf00f60c2231dc7470c75533ea67830eaa87197496e541b8d5a141a00bd41b0082005c07650bd887642f22f3c71b0bcd49be29785ba82ab10ec0aa926ea69f17548b5934eaa831f14a9ec7b103714f8ea9c93e306d154e61b4863706d94d5e2ea9356aa6b01f40cd53ed8a321b1c9f655338262526aa98d13d1bd93a860ac8fb906de0ce4750552f85961dfaa95c36b0c663e02a91c6ad0ebd54863a291d4aa3318cc8c955178ea6544e06286970a0d544603a8194aa1f0aa41598657238154362838503009a49d2107c5d3041d5416930800d24e953fe8ab9150a9f311548a254f58baa146289bc455226d53c632f8720a29b17548a654ef88aa45faa18c7bf286153b62278bbea7db1464365860f29c618d42814f9fa7da40fc7cf827f1e9d53ae2db8548a9c34fb47a7902104fe40faa6dd17108c11dee2e4877aa99f1b4c96e8308a8cf0604a334faf9f5e2ff41e58adca6bb10e49ae542388720d4ca1153bf887208dc9df54bd8cba1b52a51c76310895256367830ca8db10bc8ac5465894e145aa21c6b10de950fea3286958d2a183aa1ec769016d50de19a8398a86321ec3aa542385b61062a0fd1e900ea4512a0dc04101591f061c682068e9b1f043a654039a2a0a3c69354018cee183a060c0c124c20baa9fcc4a527e54fde20682e4a7eb010405753f38ba2144a9f8c6530e41003e0078118a5274a4c03780ac84df09bc143827b201109be7a6826f1e954fb69f6827d04f63d629f6d02b05263d329f5c7f10f694f863b4846a941b05f4506839d0cc2099403b8206a33f10bc8cf53cb876e2b729dfc04105c94ee611c8922a7670c3c184865d1d0301c496e46ab8d563a029d7c16507054e6e0af91e8a6eb512c9ba538b81d6141a9c1d37f0ae14deea4a91b104c201ec2ba5375a362522c28b536988461d429b3c7271c8d4d9615c843d0d5e4d763af836105cd4d5e2028337269f0e348a2534d8a8a140a9a0c4051abd4cfe2e88d76a6670314992c22d05d132461e88c90a61b1ac417453098da600a48af946ca5f71d7c38492ef85821a52973c4a509f14a861e883351abd49ee3b88844a4df08cc1b45201887a4802931c7111dfd496e3889176a4ab4b6c28552478d5a1d7291fc43d24571ab4900c7110ebd47ce2528516a3b7175436791daa3c31f0c0fe51db822e14628e9c21f1e7946368c688d2a33f45043db84390b8235844698753081a03148cf51b58e920af420c51ad82f64d728d1c06d0161467e34b82ea871b044c1c64c318b2a149c618516d8b821d4a8b2d1410ea5457e08a9332a2b7079419b915aa16b170421790b503d9431e2bd81d8a17b0554a5e4f9f9f3e522c81050b5a31a4542859c15306d142a624694ce9ffb01ec13244918cf608e42484143828605540144ad587920ecc56a4ff588960f2496f8d1e9fe30dbc6c1854e9f73) (ReplayFast.packedGroup 6 0x248ca70823900460ce49248fb9162a175c3b694090dfe15ecb1741178dde1bb47658439018201dc03a95f1240203bc2eb876d079a0f64281849700461d1c19c8529249216ec37f92210af62c54b1741138d5210e408b845508ce045c22a8113021e078c00c86ed0d5210e4b0a85110d960f348f48503092e1c3cae884991d26474c0cd81c1249158fe3768356ac2b0864b1f55fd8bae1db2af8c7130e16008aa86c5a109f9541627e84fb0a8214fc23d849323a60db2354c0190dda3b2ca86411780321bb42eb83568033045c2eb801920e61db48c186a8a36b11f47ec46a980321ac435448a3a9c228ca354c0190bae41cc3b6845f08721aa408b86d7018201d403b85030a0e228c24685d1236a16942a081d0a36b453c8da54eba3b231e4af88bb29fb316cc2894019822e175c76580192ac2591a00ccecb0d52045c07785d72a0a53ac34b802b2b3a47c43b684312812119c20591d5003251a4b248fd8a9d71bcc76586a92a0a1bc428352558b7a16fc50751d98b7a16fc5a84fd99fb244de2de8a7e9fb354c45104f358ba2371a779c42f18851aa608b85d70d5241cc358876d0a06123492a46a99d96567489b876c8d3f10ec7794357a4021db208bd64f1fb2045c2eb964b08be10c41ed8463079a0f64b2783570de61a5c0158ecb0d521a7c79a85a50ba247546e385130e8e12bcafe4f35a3e212342c99505002a32b43918f352bfa1034b0a43579fb21bcc34b802b1d961b5cb09965324ea0124280918729d60d5c8ea84191b66476491456538a0a360cb24901320ca41c47ab90751f0e594626e8dc4ab633eccad89648ac9f592c1ec83db08be175c378964f0a06586c27785d10b49593e36b85032c3618ac24685d10d0e36cc32b9228ac931624b24564d8a562482b25c5d72c5559262c689f8822f175c08b83db2c5748fc3b6419b8472066aaf5c3392c29045e2eb811720e61db41ec86b12c9546d66d99228833710e408781e3043208dc1a9836129aa0e348da87232c55045e2ea85d72c92118c1e691e9022e066c2d285670a25066e2ea91e91d96044c2c9819b002249d48f84117ac920f3408b83d92916117c36b964d0de2584c91496010b1257ac18a8a4cac9b59241ec964b8baa586c37956499d96175cb23d59d0ed9590e3b690738d5e4802145c28b20e5500ea01828d05223aaa92acfd90d621754087811308aa47a46e385132272590c0749254ac8b050c8985643a4761954a6a85fb0d0d59062c48c06a1370bdc84d5113884207ba50aca15220a12fc889563f843a0b9a50ac4cb09ae43da509ca15142541ce8328f5720e21374839563d8d2e00aab1dc66329c558e60c29436ac6f19dc8e056358c5218b41b550db84ee0a4486d52299eae41d4814805d05ee09dc84dc649245141ce8388f5720e640a480986131cce00c484d5633948a295418b8a6eac63114422991b0ac5f2f8caf88b76ac5b10f4384875eac5756e43074f91a5b63e44019904a9f231b5c37892db20e6412c30e8f90aa63171ca8585db089a20f465e953115b158a6b0294f6ac4f09a42b7562382be4252a8dc15b0466546cb115625913a0f2443f55c987ba054cae452798a5649e2b04c2192c11588e0ad962184660152b0fc891062e222a664c589199133862c48ce0ac3b0374014561b8a064b6c2894921866e248258ac5bd0b7e2c52b0cc63327fd49e619b9278a973171ca5c81fe949f29247638a4eac2f1c4c1b54e5d8766397250aca150642286ab0ac70b2491584e24684feac2318ac2a35255a4aa1bcab07c1db03b204fc0cf560d8f6e07bab05c0a902493e4e0248f92ac13086c1545607a21a445c2658f7a97370e942304b6997360f1c1d98b68ac0b108420f8423164d580e0e481c301f546ee0398045016143068dd8200a12b171ca5c82009def0d6477b45ef9b0617bc27f4f63829e04fc1c6428ba1823d8c139828b1ed53d8e7b1827f212943068608f7d04e2436ab00c58d0b122a82affc40d07fe0dc2afec60f2aa6008a0bfc17f0b3615c2afdc07500ee50daafcd1ab259957de2de9368abd7162451e4a25944a57aa79ed17b1e7a1062af6c5c7106557ae52595eb2bda2f329c5c6b1271557d607081f6abe7171c10155f1889e542a5cdcb6b076a2e6aaf7c5c703fd57b618a8a26a97715fc5154a358b8e112ca5d4a25abda28d41908a249487107c2118a428ab717142ad55ed862e0c6c51155eb862a28eaa63c10b298d57a628c85bb0a525532af3c0a5024933ee22c8cfaab9f112c5df42fb82ce161c22782faab2b113c68f41fd83fa33d4608959528760c7463f559598220c8c62b5269a3da1d6a8b6c25d0da60c328acd20d0ca249a23f5c42f0f6e4504469916d018a570a2d6c58702ce0beeaa08d1e83fb328c05b83a507a60f7c53d8ab1177e07f4a398b5c83fb330419995cf03be2bd40b2842722b210dc3f5913d0fe247bc0fe83810b5a1fd415a82fb18fe114caca4ab18baa115455847eb8fd6109c09a83510e061d6aae2c25328b955ce2e09573106d2e7e20c838506112a5e54b8b9ea75f11349d755118c4e464a9abc6370e291f3604587cd0451008eae280230c1d003e036800f015d02666ba82430c66140a00cc01901312ed600c9510952f2ed454b51c79d960f8a0e0c39329aa4d5c8e381c0abcb070c8f445ef808a02b200cc01f0032)) (q (ReplayFast.packedGroup 6 0x6600c812701c6066a0e0d20724420b6477b8d09052238ca0cdc8a30a7a1bc4377819b07b20704a688b151b65228e00c819b07b20f3409281270a7a1bc437780ef018a2ac43b181c111462c562e8961a9147228c325883f2a621edc5c190bb161114f60cd83d9079a0064092810d291603bc0938ab10ec607045eb86f30a1e3dac9038b150a792f5e6149207162a58bc2bd96132c0118a623d847d09f1066e0cd801901c640a21abc6292771066e0cd86ed2402066c377835705623a2c2eb876d28124fba1abc19b0d9e1bbc00c8357024a3ed4a708c0117ae0c5c5f14f7d8ace3e421abc19b0d9e1bbc0e0801915620494a0480ef0a1e3ed47cf83570a7b58bc2bd84fd2c010d5ea398b14833748fcafe801908623a2c0cd86970de200ac1ab812708ce101420596312ada0ac4a9c952b0a7a4a3250ac47d043658ea1abc19b0de20064745810d01de2ac43b18357038213f4093850128e6144c2e88db329d62854b038f75099e3df20cdce8b0de6066c2868f810cfe586a7c0c0190de6066c32a8e8b020e10c425a846712431024ae9419b80323a2c0808107156210c40e085070a061c3c289804d0b621744a0491d3033224848e6819a8d2b10b43a843578bae00640e08e8b06ae3e0434a913a921b16f42df890c8d2b1bc4158869700560404083810d08621a54a0491b09f033e041ab85d722771ab43b64f8186ae1a5c01586f100323a2c08081070382175c21886950a1a10c42338f8108164c8a7c0c431024e576c23346959fb254148ea85a486af175c1ab80190de63a2c08081070382175c2188f810cee582433f867d0b4a17442938dc70d2a144c94a8921005255b4a8d4f8188621bcc8148467080a58d47c0854327c542ee21581eea053049c00c4ef38a0611ecb164ed188563bca745c125003138f621191648383175c0e0962a9a6f536c0f74a25827e49e20e0c3db229e10c400c83db08ce101409280ef088a2ac43b194730af6054c2ca81d106da08140af87030382228e10285db0c9716f42df8b62840b171c2e28bba838320f441f913d2282081458491511789006676580188337192c1b44019914600640e0857b0336175c512963e949f15042814a258ec6502492a8923924628842ed883d227a27fc8f78a669147175c4518a25293e1db2512d48d114707042ca80190dda48042eb876d00321b3c37681c10af6066c218876307b650244514a178a7e0db2451c9231146284453f81dd0b7e1d0c2178a210bb620f441f913d0f6e19ec6b08a4f11a62914198844f2a5d248e2e38a20914744dc5088a7f085e1d4c43c87fd1a9629e2433c44b1a3d1d5e03d926c8cf71edc46980c508720bac2068d6082273584469840d2275006608985d710ce1d5c33d8113038200642eb8431079a118c28b82fd0de6181423e822b0d2e00ac8bd91d50b4a129ca7183391a6d1d5e08985d70eae219e3b686ad0de519ee08980190bae19ec1ed83dd07a21db437994890d5e289237fc44b10cd19ee08981c100321bfc33d82b08eaf044c37f82b1003210c423396310a2d1bfe08980190bae1bfc3b6843d0a2e1bcc3ab86af2a560cd498188a28dff044c00c95610a2e49dc45146a9949e285a33dc5950b4214466bb851684c7138c2d24113838200648609295022651a4131428bac121a1a089c1c10032430427486550de2175c08982638382006486084e90bae3a142d241c180320a2c2888ed12812558433d86ef0d963a2c13181c1229e56c233dc511229e14441458ed10cf63a2ca0486fe8cf70a2c21c85111da2119c20384052812117c0cd80190dae1bc4860963505ce19541168687094a12a4b0786a88c0b16cc28c451180321b5c28892292182248c3678ed108be0f341ec83db2896592471e45118516175c924867b0d9e181400c8ed1079a0f64981851103833e8481481c1217549261ed96429c7b3e848388e3d20513b4614585d72c8519ee302828b00321b5c2eb86f30d5e1db422f83cd07b24922302c47d0bae1bc432a86050cf6044e1ed83dd0eda4a6c089467b851610e437896150dde006436b85d70cf61db422f83cd07b21aa233dc6ef0caa1bc423e8ed12c59181614584390de2585400c86ef0dae175c33d867f057a1814b16876d08be0f34924c3db0d5148a627e90c18dde145a2f7c5d10ae10a2e145914f0bdd3e4603e84b49eaf43042ee4a4b8cc6183a34ac21f0d2917be14586d70682175c52586ed0dde48043b6843108ce17bcb248f57245241922f7c4fd2c620ac42f74a4b80320a2c7c88a4b1d0a36ca525cf5720ca292c914d07109ba29d2525c0190a2e1b5c37886551496117cab09409236248a27c8c517094a3ecc7ab90652c2612dc33f8f90a1b716342c48ae6a0eb3a1425a4a4b8a2e11f42eb876d087a3e8481e907505f2589497d89f50792292a34ac40d06721a52145c6d70682592c1ed83cd07b2248c37686ef0d9e512c2f7964905163dae6c185028bdf13f425284a90bde3ecc1454923ac960f6c1ec83cd0dff117c00c86d70d53145c98192290a2359242528fb2857b183c15e943e8383436c7be82791ed5066e00c85d703821bb490085d50335070600c94f4833753e43b64117885607b2089c43d0ebd008e20283fb06d5006607780190dda1bbc367850f0d961b1c28886a90872480408980c12be201d403b81171d16) (q (ReplayFast.packedGroup 6 0x9261508297054a09ac20584112b6e45242508eab1d0e186c6fc856d1dd609248ae84eb1e5a0e6c2558f7c8adb128415295b7052e2494743424989420a9413595b722920a8475582971d0e186c6fc87470e52366417a80630d8a0924047863d06ea15b47964729854a0a5c15084a1224211f413595b722923aac7438749082e16cc10c850f1e4e192417b824b0e520de49088f2c8e5316dc6e6461b80ce218c1bb92ab1dd6092455d8f26894356dc904914905420a5c135840b082236a442691ab09420e6443e86451b26362430d806725fa4aac6c28eb11d4e3e742878e9e8c371d1c2d985b71bce35e46fa8e030c3637bc2b8806b0e524aac32c8dfe8c371d2420b85b3043211f432f92112aa618cc31b8deb1bf6186c7004df59bea0de497592a89b13364c3228d891bce35e49528e0306f24b0c954c24b1bde0bdc2878dfea54b45749228dee9b13191497e92a51d7245749228e9e90fb0a5c70644a184d60a5c1508da9109a46ac250863d0c8a4aa476f44a184d60a84adb91490e8e21f46c48d93049e0dd4ad884a10cbe15b62b687288943482413591492556093c1ba95d10e8e12843948659248a3bc2250c5510ad21284aedc73b1dcd57463a38eb10cb21ca42a8856d09423a7aad8c26b2b6e452495582a12b623614758850f124a3a7aad8c26b2b6e45249559209011e369c79d850f248a3be26c4c87d052e56dc9048d89093e39ea6c4c297054239cc1358da9109a46ac6c4958ca55310442058297054236241cd847d0e921d1c2db82192aa6183c73b86371d224d8c6dc85850ace151a6c4c47d0e92105c2d982190cbe4844aa986330c6e39dc744861b1d2121f613582a5052e0a84adb8da9109a46ac8a487490e8e105c2d98219000221f4ad8847d0cbe45742b688612422554c394863706ea362473b92a91d2136266c9824b05ee57446c492a91b455746af18e3aab630a5cae8487d852e0a8443e95b12b1a01acae9c7311df15746710806b1c1956c674f806b1ce53c8673f806b1dc521f614b82a12b62574420584110736479443e91e51e4256e475c4f21a3ca0de439d8f20aba356c414b82a12b6e45247068d931b4e0de46c255b1852e0a84adb91492ba256c46c98da70e623612ae8c29704d656dc8a495d104963832ae8c2972ba23a5417b850f1e755746208840b052e0a841cd91e52b731cc43978ea6a3cb13ac2b381c523c956de42582a1052e0a941358da91c65554e3a48747043211ec31c860e8c37186c2414dcd8c6e151a55dc2f50a1e3662255ce8706f21054205865b06163c9c17b8c63095602ac2758c6515763c5c2ab81b31bf216146e6512188fa3a1c7558749082a1d1c20b85b30816104410c863909ce48443078f2d0736196c1bc830b1e4e0bdc6314da98e92105c2d982191b5211f489086392422554a890d1211ce63a74322952fa75a1ba4751512188fa1d243a384170b66086489092110c1e196ca9787311db554be99687311e75448631986372242191439b8e90a243448439b8f329b5354bcadb8edf1b520bc4adc8e7b1cee185c71a8e7eab731bec76093ad0dd23b8a6d4cedf1b523a7c74e86171c6a3a8a76fc6430c8a39ea6d4c749224256e432c86d50dae4eb47678da91dbd56e63988edb1df2185c71a8f10ab6f1d243a3821908f618e430786592aa556c6739958d8e623a52aa9d5532af31cec3978eb8aaa7554c7538eb90a7e55563958eb4aaa71cdca98d5312a731cc479055318a7e1cc479f552faa5e3a7c778932d0e6e1cec7608ef50a7e3b9aa97d52f1d621cdc79b95311da614fc39d8f1caa63185c71a8f0aaa5f190c36f932d0ce61854a978fef1ced54be7f78e731d221cec29f8e82aa57185c30a8ed6a5f710dc97d551b80e20a6c058416184f201ac0b0550585a208a2a7cc06304f20bd40b054f580e2011414b80b094d710d40fc44a380d215642514a41948228bc1908a6a82c319140b051ff808647fa5ebc42d0d322f5aa75c3b32af151a62e7845523d14c060b291ef075655023e6c2d105061f32976c36125d94a7e01982930c864a7c9d6511f80de010c98051158dc23c32885c2d1179143ee885911121f6133488a510ba8d2442c25c911ea8d3126c2609468a9b7038428554d98d6250baa57c37522924b0aa4fc06d015d490e01692428be300c42f8548780ba490e13b808890df193c92148578072215c4375469a20612ec8884c9fa01640841388f4e98a7314c64f40238862008c234543f81c60ba2a1ac58d0bbd4ee60b2844d21294bee3b2875aa28716448a14e9b887208b474d52c9a8da4b2410052ef886e1d9423652798cda0ed43a05263866a0f44a1a52558e7e4da2924c4331f2d491e2df8a10a46f078c8ea486b886e491a417c82f10d548b6359870d0ebd48a620e958ea44317142bf85daa3f301dca835075a0ea145a8b2c15324c520ee02f883aa277019491b4e5580623952572c27915c93b462108ed0a0530f5cac642138076084a7dbc42729b1044608895549f3f0cfcadc46d18da24bba7c0c41300561a5c20082ea86b753741ad493faaa624fa7b5c5d1295d208e25c882297e3057c5f84e8b80ea3eda6a7c473245934de03591f89a171c6c6a74bd78b7a342a58ac07d290d006676580189147124cb2680288a7b108469b40198bae0064b1542d983ca56da0cdc4af1fb1) (ReplayFast.packedGroup 6 0x12f468e8dd38cbe159438f48d784d61d1c3a293ad265a1b5c696876b07a646223bcc9a308d115de33c877911ae132c02e85769b13207499c4ca98c7211ec3a484170b6608646e086151dea3c7c908872f1e7d323630b8ca891af1de48a4884b0fbe1e4433c864508d209ac10c89a31b1211ec31c8dc100ba184c30a88d71e6613749218c8c9b83370426e93e89b831d2420b85b31dc63c3c908921a9b1311a44d187792292212c3ec91ab0cf209aca958d8909ba367e26b8ec49b13191433992c50dd23b12654c4d725991de602e867904d61de426e84cb190f364c9558f0b1dc6143c6c848d78c2a3c3a3bcc4690e8e1d143bc8e3f0cf2235c02e8ca9109a46aca95826b2556191412783750e564b346434ca9aa5609ac02e92ab0c8a093c1ba86730dd23c3c3958c870066521cafc878c990f1d1c76d91891da5268e3a387450ef1235e02e86790c8a11a413592ab11ae3c2c37489a306c20d7c79b8dd30c2a00bc4d8c6732656521a4d1c05d2556364c6cf863908f6191412783750e92105c2d9821913463cec9088ef118ca490c0468d6b11263cc4733884b241221bc0b48dff00ea26c2632c78b24124ba443749a380ba4aac3a387450e56268a4d8c05d112602f479891cd1cce04ac4288dd30f2200bc04448d78cf2364caa9826b0c8a017412784690e8e1d1432c89b1102a490c6328c8711ae1cac6548d8911264d5c6b74d898e8e1d149ab8f3299530d847998c8d8a0235ba643c67908d201749a489b098cb017492183751b4e3c446b986e90112023401781a11bae0d7c44990811cce212c904886f0aa205a47018075239d26c6aa986590cb61d1c3a28ef90e561de477a49a3a6ae3cda46bc6e51ccd1de61b093568cf311a41518e3289571b6c78644a3aaa6196c79382c500ba3c343708f0488d337e471987791c26102c20884a30cee194c33c8651073612ac201840b10ca11a465c83b3199916166438ca9075a3232255c41108160e6c10c862d1bf612ac6e08ef8895713144328f12894708643168dfb0ef2384c25182490e921d1caa9860f09563b04019858509a23b8a2c2c26b0e8e161438f87210ad2061477381b511d5161673d805d1df253ec92744ab881610442558033097e16141cd88d70822102c1cd8c65134619fc4e949a390ca3a6246bc26b1d2a193c46b867f1baa3fbc79d48d78d02268c1db91951e860bdc3778f3a8b0b12ac25f826b0e8e100c20587450e3e1c842a88569030a0dd44d88e83036a235c33f85851d3126c69c0886e895709ac3a38e770c9e26c476d871f0e4215442b4837509564b0c959953e936339dc20584110e2e0de41cd89b08ef337e470984a304920864693862d1b12554c3bc8d189b13344420a840b0822194c328839b1a6a0c2c6c48d2c8ef312046fd8d1d1a221d1c7538d350ef212ac2b4871e8ef3193c035826b0e8e1c7c3bc87209d4f3474688826b06f24aec68e84b91a4137ee3a4874708fa567a6fcc2490cce0ac26fac02d005e34fa36cd5530c7211ec3a484170b660864908865b0e623cec36c90809bd71cacadc853f1d69379e4328ebc9bc700b40444dd58e921b5417886fa9b9b3b9c7648f1d0cb6554a431c4d7278915c69049338894710442058399049209ac2d985b7056212842b8863d0cee194432a8579094621947a144a39e8e102c208839910c6128c6e0c41508160c2c73d8ef11b130de46bc44a3882a102c18584a31bc60dec2ac8cbc8947023c1bc87df103a128c6ff8d7985ee319a431c41508160c2c20883991ce6379c74f8eb106fe1564431457184321044205839904920ac431684a10e921d1caa9860f056211f4208840b073215c44e98d791b1234d477c84bf1db536264d8837906fe379a6bccd111cf612fc73b457188fa1044205839904d612dc33f857110ca3a647a18c6586f226c2432c40308161d142c2c4670ed515c67398de71d3e219475c44ab8956348c77384bf1d9112ae2558d1909923b02255c4bb09aa3472250c74727e1092613587470816104414b82a10492128425583990b0a53c42b8485b98ca3b242678f008ae3216c208840b073216cc2db85710e45216e8ae8d890a7e216c6bc8e9e90b745746c485410a7e3b7c208840b0732130c39185511d461cdc7488dd510b638026c4cedf0822102c1cc8d89097a37ac73b8e9d0e6e1c8c76b855110b636a62a18dc09b133b7c208840b07323a7c73d8def0e46154442d8dc30e6e150c77a4d859b0a3ae439b8f3e9b0b1cc4aaa4d798e6e3bd2632c4d309b23b12431c2f718c91ca676d861b8e623a722c2c4a10542384c3988e428957092425b82a1052e102c208806f095621841cd85850ace47949d586048b0b0a8412484b709562184250856d0956092425b82a110c255e425044ab852e0a8412484a104d612ac30d8e20895712dc02284ab157648142b4854110c512ae25b804508161044255839b0b0a1ca4902886315772aec26184cf1d812aee77184bd1d89218e02284150806104431c853f06da090ca15886309863c4443ec7311d45218e201841106da102c1cd8e9f1cf63be46e18ef51dc60de41a486e919111ca671084c70adb54e475344ab895615b430dc4c71c5915b6aed8e9e895738843a384bd09861c7c0228403082217cc32c8f211cfe3c2c76286df0a7e1504786836d058a090a250c2a51c65)))) (q (q (ReplayFast.packedGroup 6 0x42fa6d6cd27082a102c1b3865b1a221bcc696830b1b59046611584b31b061a5c20a840305d63ad475384b32aa608ac538805308f616cc20885b704321454369806d023602f408c80ad239a3d8c8d6812e9d6b08ac2598d830d2e105420182eb1fb23a9e11584b31b06139c07191ba9b6312ccaa98a739496379a451c6591fb1066e34b88a3033526c66b28d730e623542451c4b32aa6228c525865b0de5228e25995531bce12cc31c847b0e8e086474986f28337066c04086970966554c45184a30dce379c27e89b08957017413b84aa9147066c04086970cce1b8c45189b1896618e400f822b0b6e3014283940325da0702451c667033602042599553094e13f20e0cdb90a95066e75386e30966554c31e822b14e226c42778a730cba0a4400f86130ce621443c88db11b061a5c20a840305d6138c93380bd033611ec10c8a2f011a042c08381a1114649b40e04ea7845612cc6d8955314e619744d884ef1d0e1b9c13b8c149b6312cc539863908f61d1c10c8e9294e712cc4d884e31fb126c634b84b32aa608ac6c1801f0a0e038c4d88a4b0cb61bcc53949b193623f62539c6e714e526c62598697149e554c00f86510cba07067198e0d1b62184c017827e8337020434b84b32aa608ac5388d83003e100c20584110a0e038c4d88a4f0a7e0db40cd86510cba0704514419b8966066caa949b1891a12ca13fc27f0c8a1ba44d84e9d85ee37fa74cc5b32425399e03984eb22ba02cc94e81cf073938fe0e780b29c071cac39a8d350ef2348a63bc06f18ed380617b87a09bff09dc02e93729bf309e47064deb80ca4ce26f3c6511fb1375e3778fd89bab48f47ec4dd39e464afc84044878072121a6e6cfef1e61372602f802f035e022a1c8c7470cc20e443904db9809e4e3a6d4cda9098a12fc7624da99a4212e468c401f803e12dc11585b30966360caa986510d121ac4b0d44b3845614146148502803f38cc259801f134534163a287689347486469084cb1dc5007e00f806d0b6612cc28a401f808a12cc25b822b0166007c23d85f90c02090425b84030822268c55d8d052536340e7758ecd09723c1200fc4b70456011405984030822007c6818da914e1007e11584b7008a02c46dc801f016612cc20184110432268c98d81cf0a0a51649f1823a9b7308ac02284b7082216dc10c80290e52340e25b822b008a02c425984150806268c6c1942b0d12340c6dc8ee3098e3c126dcc4d909823baa681cee71e2e130c78049a39346340c77384b91e01340e26684bb1dc5268e7608ec509823b22394d29d263604ba259c4b70966268c6818bd90456011403980b31b72216c0e7915d0e5136e625b84b31346340c5ec822b008a01cc05991bb149611f424d8749082a105c20185b3081610442db82191b0618e4538955306ce484432d8153285646446d4854b08de43a426c86e91b9a3a0c6d6c27905ee2f826d4c53f1a09268e2598a4b13463b34251ca4b043218e41b38e870456360c13b84a2934712cc26e84df1b5236b4398872b1bd6268c7874dad8b6611f410c8749082e18e49088f109b531d1c7648da91ba63b6a6d4c7310e563a744d18ed69b3b11f43a484170b6608647698639242234e629f8f3b0e563cda681c2190966346431c85b308fa1d2420b92111a6a292c6938d2109b2348c29f84d38e5634c2259c47d0e921d1c10c8d030c1e12cc6818bd9099e134c26b84b71a72348250bcd2d1a221054205830b04f2285a69cc21908fa08ac20a84110b6e01148dd823f1e024a7498d812f00525164a2b4d05a636073c1b64d0397b2133c26b8481096e08ac31b8d2110b63c3c02280730166073c39b8ea297b338cc525c2190c5a37ea50bc2f717b11f563a3865f0fa9092698195031aed08ae124822b052a0a6410c83670c6e38cc71f87371c2520ee3308e9f2ba63baa124c2491c410d9e3a4874708fa292a124c83b0492341468c8a1704560a646938643052a345413587470e8a1cdc6988d3926ae0d9c4328d030dae4e32682c22b09361d243a385b308f618e491e8512942f08ac14c82491076349c24d8dd491af150450b483b907608ac14c8e3290c74c2c045483b845620ecaa9866110c61cdc39d953090c708ac41d95530cc20a546f58eb89077132c321822b052a09ac41d8e9d2a5e00cc244884c90773414115829504d636a441d88631e3e36740d48e010e623cfc2b4c56911ad3676265805f253e1b5c4328f4090c7017c115826b1b720d9c6ce88630f1a32368d58c8c9b3b20ec0d781a91b9236b46ce87311bad36e63a3874526ad36a66828ed71b7206d40d78da91d9136e6265864300be09ac24f881f0f260232682c22b052a341439b8e9c9a0b09ac11582950996190c02f92651a09235e3a388d69a0b190c9d687370dae379a46bc6610e3d1de63a38dd28cf316cc23d82190c721d2420b92111d2a268c2bbc72b1d2108ae1158e0c88d339fc4d18e910c2a132c02f8e3510a21e44044802f0a8236e2115c7791096452412484690aee19e413589a31a621cac39a8d351a4608ac1ba8393251e3412115c7470456462468e90c51a591de612484690aee19e4322826b0e92105c2d982190ef2346423d863911ae268c69886150e5619cc69a92111bab486469048d78dd234823bcc24908d215dc33c86450ef234c439a8d230e8e1cac69a8d3911ae) (q (ReplayFast.packedGroup 6 0x1b6408d85750cbe01042b6905b0e5e41822b6c0710ada1b8c03480651f3115b60388fe71c8241ec2aa8c03050a15b2371d2b90aa61cbc40d8fe51f8e1eb499383752a86145a33cc6650cbe0754038821b02360104069802902ee4b74130865d2911199632f80a7023601040e287328adb19e407b42118cbe029c08d80410cca15b437181c5039e16543948d770172415c833847504223f147f0903b007647d4094806910e51b8e42788a303a915b633280a702360104371929d238615b2371c6650422197c05381a1023601043718815039e16543948d770172034482d84750972235c034903f1f8e0d1401d81291d75235e1108fbb1ffe400c14083450a7e14041b7910b20092056332865f014e046c46b46e38236199432f80a70986133c371881511af0754427d3530adb15b436cc6d9260520562ca853f1aee411a371c65f014e01c410d811b00821b8c399c0d30e5301c410d80290a561ca49e18405081a0cec18782608dc7034c8be854a8db3478c6bb46658cbe029c038821b023601043718665065a20ec40a87330c6e1b642a746e38dc6197c05380412022213c94e81c31147470c874484f814e20ec038821b00821ccc31b854f039e16546bb884f097a438439b9100909f439439b910e8dc7419c32f811b0cca1b8c40a883b81c6360a40ac041014e4a74038832d003e197c08d854f0c6e42b432e86630a2d1b8e32f80710436010439986390c6e153c0e786e28e6708fc120964d28b11b8e020811b00e2197c19680a703aa1b662ca8d770cf3007c28b937f0cba42b49ed95248ccb01c407b859525224c0c8f1818525a6075232fc21b00e2034c0a8456d88d2134e2699067098e415a269c4d90982416a259c0b708ce10dc3b444a3850a0a0481f4469a0b23e84832849b20e211a426192ad1bd511a6838905906f318641428e348457193c2628df283370b4414082288233014c00f8d8729d1007e00f81191e0212ccaa9822b14e20de475183611e1e1cd4396819a86f31ccc39d819b9e22194c782401f803e08ac2598a710806104446b401f823212ccaa9822b14e20d8400f8661243a12ccaa9801f0cae38ca00fc1190966554c00f8a731e09007e00f8119045612cc7888a7106c21cac787401f845612cc53883610966554c32c86530cbe046400f8ee31e1e39fc7828f0b0c2a377a08cc4b3045629c46c18053080610440cd811909e214fc2a0836d039e02cc05a806d01c6048a08cc4b32aa6046432f88a2838310bc8b992e0823304640e09579023215b40e0c19b096618e411585b7038104660cd84b3045618e42db811909e20de40e0c46f03810de60cd84b3023213cc2788f1717b23bacaa9863908f6007c3a487471d56134c6ea8e868233066c5ec81190966554c1158a711b06014c00f840b0822128c2348eed1dd63a7c35886510ca6195c7788ef9073639ec3708379196d11a62d9866502a611a2332c4030b6610442db836d0a7e199432986890ade1ac46e98ead0e663c62332ceab1e2e134c74386610e663cb2269c27525d63fbc79686591e4d128e259819b17b208ac31c80530b6616dc2378db90a96073c234d2130165066e25986390456066c2348db909a6199425184b32aa618f400f8eeb1b86194432b802f1de23a7473d466589a608ac259863908d236e453883610336554c31e8d83058a11ec00f87490e8e08643328ef51b86185401782910dd209fc6e08e7b109e214491e87e90f223bc419595091bd20bc46c68def071e522a332c219096618e41b384690cf212ccaa9865b0dd208ac53884d3043218e414885b308f61d2420b921108d20d840cd81190c7a360c1628481003e017440a80890f2221446548f0d1b39134e11584b314e211a41b0819b1a3a34c45258e031a4d11a60cd84b32aa618e423d822b0e92105c2d9840b082208642348d1d1a2a292c1b392110cb6349c688839b1a6a0de450b4469833612ccaa984690cae198c41d4469833608ac2598d83058a554c23484a31dd63a7c73d8651051a017488a8ef088d3066c08c84b32aa618f400f822b0cce500c2348c2909a6356474f8e7b005a37fc39882f71df2196477844d38cce12ccaa9863d0456360c162863908f6007c3a484170b660864908865b0dd2134c3328eb11d3a39ca332d58d00ba1cc47868f3a88d308ac2598d83058a554c7768ead1d12196c36c805d1e1a3cc20cdc49b0e9212cc23d87470c72375400f84b32aa6066c23481190c7a08ac33286510cb23c8c7438c2904ee134c912466580be12ccaa9863d003e1994746849f16422062332c1190966554c115801f04ee3fbc7988f271852194c3718f3b005a34da234c49b1bce349a0cdc01f033611a46888d2d04f23fba234c667093612ccaa98665023208ac00f805f052211a44d88089005a1b8c6148dcc93631e2ca578c648dc73fbc6b54469823208ac7448e8d18523c6c6a6419b8cce04642599553045619640cd82910dc63a2474a8c2909a633fc74184690e6239ca371c4b32aa6196408c881500be007c3719486902b199c2598639045600bc2698c292102373c3988db91d591b8e00f881489a712cc31c822b005a37d46dc89b0833712ccaa98659045629c469a87311a2a0d8426941198966554c31e8639003e08ac2d982190d2e066c6d881191a4e1b8c3098dad1a3a144c32e8d1104f2) (ReplayFast.packedGroup 6 0x1e2c8a492cf2556417a6c5c57108fa40647f7900e9ad720f49104015802a22cca0588b3002a36c475d4c9f8b025302447c451111d31961e690ea93df114c8c849138ae211f428b48f581be0b92475c1651a6922ae1e18740911f0f349bc4881993e407a42ad0a305020a1413690d08e1f0434186401588fa11ec3878855002a029c23fc5a109f1005623d80150e1e11fc42ac8811b161c3c75a857108fa11ec42a88f509f1215676689e10ae211f42bd851327f24d0c28b85c301de23ac2df89128e1f274c387885518c91c3e387886b13de223c34b8ecd13c216f445588790ffa274c015808f0af63bd48b585c30bb523d608d851691571d4c970842d11e9223e77a8d6b0b8611ec28186971bde274c047857b10d63b344f0888f115610b42de87830ea53be621a8f9690af187442b4933814e049a475c5db107a44f449988ea9deb15c48da4edf803e0b4480849db882a3b7a499c9331bda276a766c571196d3a8e141826d050a3db26e3c3c90a7926c61ea918291b715ec4d888da8c8f10c46e34607a83a56222b8c6470c0e1b5c23e847b1d46140c28286ed220644448918ecd0c86185c4f290110ae230a267fc2d110e915c613593ad201a212c000857093cb185c01f8285201924260848cfe8c8f191c44089128c8f181c69b864713dd1cce484873313c93b9ea56854329353b8e06281209dc31a0c755497180561b94717484f81c61412303c6010c0e1b54427857b08fa11ec459810d0a2a14142e885cd018a038407189e113b625c44898d4b085616fcb06883e9dbf007c1734ed3814e0492766c47d08f6440c88884bd22453b263b494189d7b10ac16981ee9d7727bc39989129d73007c20a840305cd11fe23f847b1dc1213e427888188f6141407088b2909f023c4e986010bf211f423d84f909ee213c23d8eb511021ae4281488191561ccc4404eb588f6005600a85049d5b10d42334eab88fa11ec27d4ca990ce44fca7b49c382ce3fa247fc8ff13853196654847d08f6412463290569d4f4bdc903419b88f6066c82a4ea388f61bac2814e9fa3d6118247fc73311fd3a76a10883e9cfb433413690de9cf704d40dc48db8b1a15fc46d4df5803e42b26f9c2a50d0d37be23d8de781c214126efc0e10d3d37563578e7c9ba7455ca7b4dcf81c207e26e6c44303f1371e1e68cb4920710c44814dc3897e3d626e0c333075a1c6ca264db9a13209dc7b24db188f61ae407185089b5b0f6c05b417f8ba605fa6c6c0a703b535ae0f0916a934326846e84903866a0f341b648ef866a0f342288398833711f4831819b097a41f245bc8b71206059c4774c9f9ec209c481a426f84de327a4d8c47d08f626c269bc47b29491cbe15282408d37114c90b408f811e34dc260869b03361cba69bc47b0d3611f48234b218c3e5412397c47d08f61cbc87c84d921e91cbe26384c121fd023e397847d08f636341358dad1ad60a7c04790d7164243ec36b8d6b0dde1bc469b9317220d36761679430811f11ec6d68d6b096e18042fc86811b5a12e4047911908f635ac23e86f121f5023e6d6872f1b1a11ec6b5829f0972436403582a71b720a946ce826b0c02182c6d887cb22924b0c04783750e4244726dcd0e30972439a6d8c2d10a352c866d88b2120e136c66d684bd08f6412a6d6c47d20b1363623e9059096e18042fc86871b19367623e847b265e40426c6c47b1ad735ac87e84bd222d35ae26184b9220934de88d84b922111cbe397847d08f634dc7ba8f7909723dea69bc47d08f634dc26284d121ed34de23e847b21fa12fc8864d358b8e11347ab4d1da78e410a67fc45b228932de2e68dc6903717342dd469b88fa1a6c0cd84d28e6711ec32390490e66191c0cd881b18cb12f4833481b8c8e11f482b419b88fa415c837881b097e12dc30085f90d0e1a0485b826b0de241ac7aa9069054e0a9414f861d20764044813803f00d6452c0cd46478e6612dc30085f91952191c343469b899a12e482c46478e6632a45ec847d08f6319436b86ef0de2191c26884b920ba3d4c82f861d054e0a9481c93bd007e0b4434d819a8c8f09ac654847d08f6411c828904f098a191c3468f51053e408c03582f7262a4aaa654c47d08f632a482384c3209932a625c84cf20b53196590873297b311f423d90550972418a590c4b710ab18042fc86808e5f1cbc23e847b16411a6e42a869a96432c847b884c11ee52c8626684bb1eed1cbe26a872e94e715ec2ed4a4b87a258e250bc215042e1dfa4d8c0a709f1235e23e847b29f9206e23d90488e67274c399881b0b3a2782439c47d0baa042c28a481b8e661704439883f103521ce23d8872914710c423648738f6e450446992e1018a55fa40dc57b0b26206c2ed484f81521a0a40dc5c513b52056381813121691f3606287ada31a4b82399c47b08fe151c28185050e061a5c06294308e5f11f423d84db099243d2394c61f0f990e2e1c593508dc71a3c348830e8db301c498c467980b21374044456d80b615b2332c05f006248c232fc6190ce515b601881a9050e022a243c05d248620342434557886a50622aac42d0d3216f43a94553886a358a243c61d090d134e269907120ca130c82c446988d23f7c2ab906088d315542a98fe68423029c08d865f0cca19e49a986d9042211a4809883b08de153a108c2110cca19e49a981c3014e))) (q (ReplayFast.packedGroup 6 0x349c775861f0506199626286648c270bbc3a487450c621aec3768fd887230bbc00f87490e8a0e4431885010d761b5c37686132022397c6868e571a9239941488f1a8c270b3c6b28cfd1b7e35621c8c01f091614841c88e611e463bb43748dbe8723148400f82d10dce397c197ce5700be3f4a016c1cd06fe391c00f802d065e14841c88e5f05a23c8a290c01f1a1a0b4469443919c8e0dfc0e6802d065e38dc24584dd05221ba400f861305a20e441568e4b180a53e4379850f1b010e4600f821b06ce18d4734872b072239b2245cedf1e0d0cbe24d801f065e14848088d21050a00c424588468a430cbc01682ef1a121ba426e8c49147a48bc379432f805a007c72f8f051e46349c373861f050600c411487cf0fd2209c197845f0a42175c39346db803e1e8436d8e608f430b441678d6689171f2c8a4848b1cfe086c1b3863511c1122e02e8c86805b0bbc00f87490e8e1d1431885010d761b5c3768a15055a122c01690111aba3c2c73f82f710e500b620a840b06161e8413c802c8f43007c6888e4b1d1a59446a6402d803e19143d087d71a1a39946a484dd05ee00b46ff47d78c320b3c47f8cfc8f432f3c5e384dd05ee34b2245c01f1cbe349c6b28f271d0e3a8c16787d685df007c20a840305ca14044ed41cd86fe38cc2818e47003e244c8088ec50c4a0a141778f0b039a007c808828505de3b1455d885b09ae348403981cf091634bc6ae8041015e046c302448b803e4044312803f09150bbe762801f20221d243a286ed05de348426b8939058a569caab82f11e1e3fdc40591490f42223249cc4d7003e21d480848e19e1e2236395888c85df1414205874511c20bbc2fd94dd2326143c1628abb10e9244e2818e470dd2386c267891312721bb44e6850505df25e420a85b3081610442db804111c2262493383090cc635dc14d935305de4b7473385729313005402084110b6e046c05e9603015d23863a288e12b4d25e60398e98927338ec4ad863f099e1ba44f24913802a391c1bf85031c36133c3a487470b66244c49c89791a5a1bb444494bd1a620c1c701851492f3007c68682850c2e073249cc5031c3624e44adc01f1c1124e672384cf0dd233a414884cf0c2e1bb471d81cd839a4cb2489c01f055a383426786170dd2007c20a840b04f23014376830b17ba0bdc7328d2d007e09fa47fc4dd006209fa470c0410e9216cc20586d50cb61454071806d11af02bcaf29260911b3c441c88e7e839b0734426437f802a391c3a4874706fe086c32b829d0c1e24e44e946db85a635221bfce470e921054205891306fe195428786ef11190dfe32a85b706fe235c1bf801f082a100c2d9840b0e8a0a9c470830b05ce1b6c6968f1d1e163cc447f84db0dce256c4dd8c488db7007c36d89791cb63a0c69189891e311b6e00f90111cfe3c1c16882f70db627824bcc01f0dc225e46888d0d1a520bdc16889e19842252c4dd497984d6007c26d89791d12398417b864900ba4dbc2f8497992f237ec4e9c62b0a0525e600f895b12f20b4417b8e4a86ff10542058779061610442059295074638344e9837f1c85274e94a8ddc86ff38ec1bf8d78937719f46fd498985a212aa489ce47121a375c153826b1c421d242d98513216e194431586d51b520bc437d8e0c921b375c34448ff803e39941688f3091c31bc42f2876891b70bdc61048d7a5b64a6c2a348d1877632a2463c53b0a090bae00a82eb05ce02f48e248b78572287422b84191ab600ac03a8697065a0b9a459c01508ae0ae419a830522b6079c7c0956d005257ecac348a7881a0ffc1b44873850a0b3c85848238e8a1daa399c01501a65872314c01501b24dc2305c01523fe00a4067815c8c03180454f83bd153918061e183c917c911fe00a86332a750cb600a832d018d000e6d58003244911ee23d8f5904ee40aa23dc29104f23d32047c44b212900761e892e4802b22cc00a847b00390056766801513a6023c3b68d370ee111f621094ea88f7029c23e847b08fd17e608494c88b2f1dc4453401d803a22ca2b8cfab107d099620e83bb08c1066e2e98908804f1dac613401d803a009c4e9408f97b2066a013c01d1d9a023c2d285711e6900767668015003a1dc400a801d1a6e1db200ec9e1004e00742b893f911b61bdc27a9078804f005400e80a90ae218042fc8683210e41f436f88e113760f2482283e91d962114399401d88fa11ec00e905520c63d841328ecd096e11f423d802709f50996019805f0dae208c837401d803a3b342cb8265002a278400c87708b2f005423e847b206e40e47a790450066017c3b886d7104640ea132c265002a0f241e1898884cb005446883bd118d009e00a85710c0217e423e847b0ee21a0c843905520c63d841358db0803b00542b8859707d218a400e8cb70032278200ec57127f200542cb83e907ce18a423d847d10e61b5c19a83a50ae21804013801d0c16065c65b8913021a278438f82651d96211482a906320de3fa41d18f4711fe24345ce88b7088a14f2314c5970c0217e4770459790e609ac2cb84b70ae211f423d908720aa418c6d88f608b2f18a446b8015004e00746c581970b2e1dc26c5cd8b053a3aaa6c5c47d1e8e3aac13584b70ae211f423d82a31b16408c7a69025205e36c6019933a9b1715c423e8d8b1b623d4c7f78f5a9b6315c423e80310be2) (q (ReplayFast.packedGroup 6 0x54750462f802a3a4a30dc0150f81184e00a915e871b00541c6460f802a4c221aec01506b9181600a8d628be3005449f45eb802a54ea2dbc0151111161600a8e788aef0054a6a4151802a05422b4c01529c5159600a87088aa700548dc4521802a5162269c0151ce90d6e00a835a89170054745437f802a494a1b3c01524790cbe00a91ec855f00543074029802a00a2145c4d11fed09f603984e723aa12d2124c04f215d082e022872e82c354049ee402d8ec23b9c2f540059c8e0014145837f0416092413e8667003e100c2d9840b082200b41b388611efa0e6c32d851923ca0abc0b0854106d214fc1978bec86cf00b4205841107321f541b3853f09163c442678eda8917122c267887c891714fc30d4367805a102c20883990faa3612016c01f0822100c4d18667005a14fc20582ab08ce4d2c39383991b0a46a4391424984160a2c3338005003e0aac002828b041609f46034211802a154a105c3670a4201c41b384d31c8e0014145837f0492102c2088211069209ac105801f1c42382471d8e251bba18640348a948417102c2d9807109a6391c002828b06fe092420b85150916046c105448b9c8e1d2426994bd0dda141a108c2490e9216cc10894bd0dda14542db8506842315a4124821104d615dc24585850dbe1594426895b239216dc6e28d5123ea34fc86785411aa916de02093308b0b3cec3988eb08aef122c71d86df0aca15dc7104565803e197c2b24577909648249718d7c8423199c94e80410421159672787311cd90d9e723800505160d9c1bf41c580e20714052834889a7391c002828b06fe092426989a309a614861458667000a007c15994031c8e0dfc201840b08ce1c9c5fd859f15420f2470944d39c8e00141bf828b10ca1b5c124801f0806102c208807106ce119c39384d3260e0da42cf8071003e105420180b5015e094c020858505ca393c6a882cf1895134e2eb82f1003e38847048e2510e644ec6a2811b1af90d9e1248e210986389207dc0152696011c07d424989a6198c6bb807f0822102c7be82490aca0e748d886670aee086c1b385210c62007c20a85b705660c3c08693070a9915de10d83670c5e134c290c6f310c9134e2088d770aca102c3318f7d073a46c436788648917190431f8f3a869321741ce8260851300c402d808a84fb007c13e83491c9d09f600f828904fa392a1bfc28b000a0dfa1c8d2730a910dfe716873b1c250d2614482731ce50a2e71980051c8e007c3a484150e8e100c3a2834906fe55d414588650de20b9c290839109a6122c527832e8917007c20a840305ce2f9c5e4848b09a213142bb82d11ca64b6c72b45779d9e4b6c7764521802a5824a0044d38722007c68a8d0d0a4234946984391803e0e4468a82811a190e4600f8283051a393a145ce47000a16dc3a2874706fe55d4b088015003e1d243a3828a86ff005400f87490e8e100c208963505170a2c6fd860f0cae0dfc154868886ff19dc486428b8c060a2a1a4ce331c8e0014205840308ce208c3a2876d1bae46a49d4432f803e0cbc7278e69069236d2197d215068e0d2c6de424b8c4e092a194c071053e4c6a177c657053e3a02125c6f10d7507366db880d1bc5058e02e85f082c3058426e84cf1a3105866cf8d20819b0a6c71f402d9576340a002c37f1c8e1d243a385b308161d142db81cd05de00b402381610d2e18c428086bb0dae1bb41c88005053601c436c80b3039e17942a5871522fe1c9a002c5b30b6e00146b28d5d09a613646a387790a7e35cc3958d6e800b1054205830b003e16cc2db8577000a404472f84d90986396c19793a2800b15cc01b82cf019a3a1c17b8f0d065600140b187e6819b0e943a28e0d1a5e1f3c3f487990f96452431f82cf006e0bdc9558c2304960ca40028447038203322bbcf271e1613642618f1d1de21de469c44d39aca35742618d5887230dfc0e681610a02391c3a482ef0e8a18c435d86ed0423256c71d8e331b8a35120b0c015039a00b4023837f0aee058414d951b01660844283416189a60dfc0e6895b05de1054205839105e20c2c184850f1896122c1688f231dda3a2430c86e902c10e461bf81cd005a256c2b9857709a6011c17787490722184c30286350cb6186436a86d718960b446cd94f91d110e462698577039a00b402382ef0b6614541c886db189515de4bc802c8ae70a141368e8689a700b42d992031c8e0dfc0e6802d0ae615dc14d84d3008e007c69585b30a2a046c28344d38ae6134a2bbc0470166073c2694573808e1d1c20185b30b6e15dc92f80b3039e17943eb87a10c0a4eac2b991891f2e1c9a3ebc5b30b6e4d4c2b98d768aef256c1778415081609ac14d85771e0a3c8c74382d10dce18d428786f31e4e0c2c46d46359e0a3c8c373861f05a23a1c6cc82f500c60cac3f387e523921e6c96b82288aef0a6c31a8e7f09b23a0c3bc853f0aee3a5231ac95b053609ac02382ef0e92105420587a10612181432d86d50dae1f5c31a82f51b2213646ca87790a7e369c3958da28c6b00543a487471296183c31a88271b22368c26c8d950ef21cac6d34827a63a364a3ebc2d11c6d1e8620a840b0a1e0c2c309c507072316cc205811b11ad0cbe3bc853f1cda1cac734402d839a0bbc1bf8e47003e00b41c886130f4240448648e5f065e34323d0c7a11346312a3d0cf051e46) (ReplayFast.packedGroup 6 0x23e4455890b0d2e1be45f28fd7190e04d46888906915723e434b8c2311561a6469886f91217180c2fd82a70d0e4b6427a854e912b262c3338905086a10c447c8465117e1d5430185fb0436183410c81cf07be1c5444a8c050a9e4b6490348958bf6183438a86970c06004c10c8021184203b405386870df2242c34c8943112a2642485c993128a22561118894920b22fc3aa821d043e1064480c21911e30b4470348bf8cce087400d8025043e23c41ed9409086222fc4aa841903c6245c0ca8d3a91e3199c4c585fb0436004c10e801b0c1a087c4788419018e34e438a811b061225344b48e8f05ea3682478c5fb0c1a10d4232871512d223e4478893707be351247cc013004a07240ae48f18436086473e466792da262c233843508621d5410d821d0c1a08643338855016e55d447886ef061623e418a897e91f323e418a897291f3086410d885504d6180c2fd86870026008447c80a701da1c1461048f9844608641e08d3f1a7a4292478c2190436215413588b58c0617ec34148ab8432264c6a4890a8ccf262c3aa85fb0c1a086420d8431086a27ac33388f1127a170438a8c0522ea348461046678d321834ad595750cce180c2fd8013043200846988681184202a407646678c1a56acaba866700260864010867f26da34a447c8905120234f42c485bd18421a540768877014a1e1445588b49a53265c0098219004234fc68680ed1a52308269fc013004a057410c8d4911cd308616982d11f29262e3aa8d3f1a8e02dc21a8431184235344c54d49826a35224c5c5fb0436183410c8715131624dc16890cc9a9b086c10c8969180a0b447b38277213930862fd8013004a183410c809b24a21c54610896905a2407a610c219219a30847eb4d4985a23ef26a3cd3f08d930861688c209a7f1d5410e821f1a7e106469f84670432086ca7981e10bf6004c012860d1c0e0b4449b9139013649444b487151a8b30847e64d3f88ca34fc10c821b04dd34fe2329609086a10c420d88f1127a251444385c1024e45d4690c0c510f21e1c0f7498b9a4236e24a8c10906111d56015875522f5225610d8219219609e484c475588621d5413586030bf6086c10e8219240e1a0c44a89511316405c3758315061625ca4c5c9510432086c9038013043a009413682cf062a40b47c289730dd617c244ac2190436481c13586030bf6087430687150d06225438289690446405c3758315061625fa44ac21b043240c4136901a8eab10d421885fb0c1a08643aa889511e224f44a289370e2a1c146a34895886a10c42fd8013004a18344c5846524a2225438a8d489317182410d8013043a183410c80212b5602dc69f9575049603b408d9041202e40b483f83091f460d1c17a8972912b10d42188013004a119415392511a8a22544c989510152262c3d686090bf608640628bdd0d76048c37b850f059e4e9a6a3cd9d203535162fd860d0e2a08647ae4755886a10c422f85fb0436004c012860d04321d5415482ad0136119492887151a92351c96888951a8a21fa6a4c2191eba23e26a3c45f0f5a238c4c98d458c1217ec10d82191e8a04d47df8fc900ba1aec37586d721363f2a3aac4350862106c44388f1127a25142e08d450f7e21ec38287549a8b25142e092d103dd026e10d8219013534fe30480b70496183410c8f892082405c5ee957512a20d1c83f4d3d8e0a242a69cc013003600840f080ed018d34de10e821f08665854b1e84189a63264438289e29a5b263c38289dc9a5322a438288949a4f1ae422096149a4b115421b917a9a47071c4f04d21850609b47b74d19874e342268ac21b043e4df2688c90b0d3223ca686c0a52c1134263f5957a8fcb1edc8a087e486a31c0c1a84d03889624ba47fc5c902ce23fa67ec4272b59233e67e83ab074e233a67ec8c30762261a65bc1e10e8a110c8bd4c8793261a644c84c498ee21d724b4c9510e0a25a2611c8c30e0a238a610c951117e04d44794c05927a1c144a24be591be1a644714bdd85a60b3c80b447f818a47c21c1c3330705035622b82b9061e078421f841906760cf423f80d501ca00a25ecc0a3045e0aa25e7c71125312f1e12990ea8bd70c3c2f5830893b71ae43b445b7866a22cc3a3801f13b616dc1b54abb8ba2129428a4a9daa7a51b254ac45525dd293e96f8200947b1ae476c4a1582ce160484a49e182164e4a4e9c45b0212081a4e6c453227126ee2c085da92b710d40fb895b2261268e2ea8989a28a507c30249798b02352a4add46910ba363a29cd22d0e8a078c2ea85bb0a52146428a895b0fce14e43af495b8a3214543f38502927f12942f7447f857211fa49cc2b9236e11fe184917908fe0b92489c15f121b44f489640158b9e4dac00a91e891ff112c470d5410401236e1e484231951235e3db914128da458c3a8488d8e0a0ef492a41cd89a20732444c2db05c2106243ed37f2511219613b92aa90c300cc268805d27a1217605e80490029216e26a93a0908f45141fd81f6904f556c1b74823857234f48c8428983460a22406cd9324724fea3f3c68f0cb60aba3f2c8d32a264b823ebc17703021cca3eac4c50119005600a91468f830054b2242bd802a0af23d0c01523a51de600a8f3c8e5f0054934472b802a3e4a0a1c01502851c9e00a95e88e130054aa346db802a46b2320c0152a9918d600a93ec8c63)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9c1d78929139e24ac68187eb2799006e333801b0e420ebc1e288b880370e9410e866708be086c00d8025043e5824054800510460adc50e8d1524e203d40cb85270ad616ea411c3a5043e10e445b88ca8e430f2445e42ad92da086439088230cce226415689cf1a0623041d28d0d128d23062108219043a193423088010fd625dc4a2892b014a23da44cc219043a193448742ad9046199c390821b043a0ab444c845728b9226644c83b3119e108410c821d0c9a23040528d2712ee23dc49548c19a4e251244ccd2713550ab62108219043a208c32686670e42086c3a587eb08ca0b543e1880107f610e4184899701de22d44438899119e0ab244cc6670436087c44c8d0d24e224544a0815f2bdd22661d294f712b1221e4a189a907ae2302411c72108be08648de8823059a243c21088a911e60e94684888707ae2262479c6030bf6086c10c95e1110d230630185fb04360864af08942916b108468c48238436086435888228e4322bc10e82190c9a1c84210890e8e43199c49783af84320874326832704320ebc4f3890f29ee273c40087eb13d5193621f88f4875f086c10c83af04ea0a041dc89ad1c96392418289968b47115cae24465843a086422ec0e305c908a601b91fb04510ab648d95f3134d06ee20f842111e506562e785e50c0617ec10d8219014a168c2324085832a271c04288b50812065445787450436006c69381bb055a043418681250ee202a48fb85cd1ed64eac28a42ad92860c9449b4085916a0fec0ca88af13ba02145e389850c9a0ab410d90350c12180c00980250daa117484383cf121e0bdc0ae8973118204d47e8464d843640d4301860d03f6116408587211f4e42343269296855b22bc0ca88b5178e26140428457108a0f8a042c8b5115e068430185fb0436086481a901f178e02941568f610d0201740188085096e39bc3c59087124a48bc8314bc78c0617ec4a18683123341f4374906e916b086410d826b116a481a0cac6030bf6086c10c8195178e09ac341891908c6215248cc74512312f1e3a28919032a22bc2318947130b180c2fd95ab2c1202a434049199a6e026a0cac4370e8a087410f81951c8a10620cac21b043206542d9d03504da407a0cad4270c12180c36a8451130a086c81a908705ee006c012891912ea24eca0981950b6623024eed5f5115d2756a4d84430d5a4d34a9149cf888237524dcc0130042349c076499388a634da4c5c5bf0a79249e4c78927134e37044ea487d894a21f24c0c4491301230e1e483bd11850b3669382cc930b078c3a28d2492ef0b544ee4573886609ac10d89ef08a6585469b83a10ae525a621783af08c125962be8d4a91970f241d988ca8fef53dc48088010e061edc3fb42d5a3520b524afc59f0bc9256630185fb04360864193891507ae57824a6c439129925561e78bc692a3086c10e81bb28ba0b321bec37d2c3d253610f821905db0dac40a836885ab243c17682d48e3f087c10c90b285db1834301871f13d60bb410d821f04320e941e483bd0736239c4a6899685db170410e821912a225b44aa87b72282234c9708835018a1a5c176899692ab108440094f708c224bc2248981282a22ba4a8c421115e254440094f708c224bc2249415130125463db914111a60b4c97042d58c1a180c38f890f0842087c10c89eb13ae26b44a885c1088e1c6c23e853d0382240440087030e0a1edc4cb946d02620dc421c896d05aa40724a8c3b313590bb621c82ec90471b3c411494d87f642ca4a5c5bd08460ef46e98834927b16f4afb8917a34a4882485c2d31215233e2238449119e199c4ba490b85a23e0a483c2cf1c9924162e391ee920353fc23048ff884223da47cc95f062e25ea47bc5c70b7e118429e87ff018a44f410180ef0241233e2258447123522fe2e3858d115716f42ed47f7a8da04c48a147558b0e23fa333c21b043a116c4a8458f91823edc47b44658d020ab21bec21b043a5122166c89d11160c9445242b7919e26144ce83bb119506ee0dd894b12ee0c944be41bb8376256418f896483770c5c18c89b881371d54333846508a6114422a844507f6180c306872112da260449781df056e086c10f8219062a251c45783d92c12026c0548369010222ac47389cf026205941db858f1ff63fb48008de503760df416687b10fed22ae00d8025037e06523aac46508a226b2333c46508aa24bc232845312da26043338315128e026c457466788ca114c4c0896d056e265c2128451135a0ccc0ef8455088a006c012819511ce059433380ef1bb64782333c453130211444d688e702ca009400d8455032a086c7ed82f51f31026e052809a8b6705947f4446588ca1d144f584650cce17ec30687450e2a25b4201846d0b661da436b8755112b1c144cb4755800a12dc3a28609043608647348e91059e0b446b78f33049614047958ed70c8a27922d9c465000a16cc93f4667a272119420184670cce0f6c1e6894708ca239c4d6896d0c0617ec341821b043a006c0128315115e2604184830b02121bbc0ca892f02ca3812333c7550cce11923aac3d92b55199e4a38573843608646fc85731cbd1196232821d043e10dc20c886b00561a5c3af86030cce53449c4466788ca087410f8437083221ac333897112c9199e480802a88cb17ec30687551316199c45f8905086210d423288950e2a) (ReplayFast.packedGroup 6 0x364c842864f8a1e3e9213fc0310fb24724127cd2f164209367c685012101058e018805d04da093c0b18fa505ea4edc3c6878b23924524590824d210217b4280931f1f19058e00490610a1e058c842424f849e41dc26d906c849f002483084e50caa00c413685411efa3f3c7f38de903461e3473791c9210a4b5459086eb210100de268906c801300dc0048f5f098a41b2004c0370012084e82984b920d9002601b84b704fe193c035826d008e251483684c120ee14fc2a090891f9e00ec10987cb0f9e45243cc86c5049e3e9408d806d1f1a0b3c06580090fa2068405982a7076e410a4a2c27f006e12dc023826d20da130483b9205251614fc2a08fe7208642247e7803b025206943e84037928a00dc7af49458062346a13fd07b0c3225144b98f5f006209fc8364973928a00de01b906c928b41ec261906c90173fdc829403784da00dc6dd907a844f291c71a403784da4e147d2806d006e3e34492811b0f96202c7fb90530a02424484082a70c3e2c8416890430076089c7e7834710b31514844403784da3fbc8428e9720a613cc86180370ca22c849cc908121121bac9c448118fa620447fb485384da21644a2806f016202bc15381bf10a6410a4a2d06104da2514153928b20ee25662ba8469180525167f3826d1a392166136824500e6425c05782a7208621647f3839f06ee298242cc1bf10a746bc7e7406780e608841228e411c861e04273907b016202bc30c91530556070c0338fe682c7058c36ed23910c91afe36f863f0436137499d88530ce6418402d88511fce1e4442e808d1f9e06840d88fb10ace41da346c7372085120e36e863f099e185c241868d1016216435f49438e76410a4a0c4ef09ea414c7af861d0066017c9e8493b8a5216ea39fc5bd0e0a1cfc41a48238a061264411491b88861d7a003c033000e433c3c6808a922b01149a345b783ca14847c040d588ae537415c830904b6245406a91b70b6e287448d94151a86532449b4939907e25e249bcbed162e30446058aa912573edc8d3897892370ae450e891b16ee115ca6e82b90612096c19e891501c63e0420c841b01aa46dc2db88f3143a305c5f6844b0e0a0ef44808b16925329c4285491b88ae537415c830904b60cf448a80e31f0210642198a1d1801245675c874908ae46dc15c83090e8e1adc1b348f58e12355a19ec45707fa0cec19e8521127123ce22b82b90612096c3a2844111e614840f2958491e711043a2845705723e048e889388b6f10e42db42e9877a0ab20d3c4210ffe200489e87b7225a069c0f642cd85d21ef415b845f05d20b3447994ab146523ce388860107d252744f9858d2936150c81e48f18d5a536a473c8f10055222600f888891a316545e748cf883a2342124c01f0491232e00f94e89183007c9ce48bd803e38a245cc01f215d219602e8864916b1baca8848a5808631da44cc45118c90ca627a83288db30a6c36c4891898637aa1aec40706b9221e00f9226841718b4105487fa83e32ea43ac457173d208e0f1934e901309145f847c188761f0215ec62f0579179e1db85e68fd70edc5744721803e508a307c6030c1d163e143880886af189c1ab4415803e3bda1aec41506b90b3615b82e90886112ca9187eb0b1e0c94511872129560994166458f900a1ff4411858f295630c40a694bb1dfe177c28e8a288b1f07842c789f315460384a12851d23e22a82411c8050ffa1ffc89e81e10896347c2c794350a3a300c2468de714551fae15b82e90886548c0f0874517a628bc20f94ab154e3fd48ea8c088e43288c5e481591b9d1bee8ea87e103ce079425887330052193624c8504881310248ea458faa420ada2b9c4511a0115ae64f886688cb149c2c9893e887f1d141d7c1e123a90c2e2e8955e85d316fc58b42cd954e2a7c1928a9a856f16f460b42ad9d3e176a10fc4410d7250a210ec0e32619006e4b6821d043e006c21996150d2e00ac15686af010a0ada156c433043a086417280eb0866585434b821d04320b9406289eb0f5a243a00dc01b12da087410c82ad2c2a0ba489a8441087e03144cb830b137e0b3447e430b932e0314185844901c6243c45485c1077a14f2185c90f12fe0b362e0958111a50ab600d896d0d2e271c16686b1010a0ab2166c6970056087410f82b70d620ab61568891063e229215bc7452b8d0ab610c821d0c9a1194487841b0872265c1568449063e0c6c4f185c1116a56b444388de855b086410e864d05aa243c4be897f12f60c9c97088b5127621e44ba87870b1e0f5c4c241c1874a3b9200dc01b138e0bc44b6821b043a08644f7899308661a6c75c800505ca12dc280850f0ae6086c10c81c10df6392c43a8e768383395c43a8ec0803725b4156801b0792239a00dc01b08be08640e084411baa0b320e0c2b700360c2c1fd84452c2a1a5c0e088a886170adc00d821b043a086418586cf115217041d7869725c221e43c388d3018a0b9421c89971bb221fa1d7c21d03d2117c16a8013004a08641749135018a05744cb88d30f7e21ec8a887030ede3d7215bc21d0432243c21f80eb05c9065e71e88008037087410c864d121e086410e864d0842006c0cb82b729ee1ffc4008805227a1edc3f587fd1a4e238c4bb85bf0b8e44b489781a70bb50ade33389151a4e108410c821d0cce24ac68485a31235065e21086670432)) (q (ReplayFast.packedGroup 6 0x1b1414884cb0c863ca46e44067807640740018fa5009a41ec03390851f6a0a5482187370103423429a908880cf013483d805785223f3c017803b203a390431f86df00ae1e44428906d09ba4cec33990610c2a232c844829520861cec29f907680af013483d803b203a3f3c8368291005e137499d8de9011a41847f381af276a410a01dc0031f4a013483d8fcf0076015c0b1908100ce21348e48d2f0a023e32033d07b02323d7c83d82850102143c03341639ebe0024819907b050a00ec11086e516421f4c8e48791109a020432f82890c7e3f9c8428fb527ae4fba040c4dd20d9015e83d8057239221340404119a0c20de48364081801240cc14286191c82390c8368e3520c2198c13e4057850a093a001c04d20f6000c80e8619050a015c0408f5f09ce41848368891255a38d2040c057096e000c80e804d20f6016472881190499019e842863f0dbe197a02bc003203a0024819804d20f60a147e7803b00ae0bc417c9085010242043728b212392213403381191ebd019e026907b1c82390c919904302c6418499f91df00cd058e321865f098e058a08cc04d20f6000c80e82851f9e00ec59087d30f221b940049033276e37a46df84df1fce41846cb90768103000c80e804d20f60a1430c850104fe3e3202bc057210214047c6887300d71ba48364057850a1b9459082d11fa9000e077804d20f63f3c0018001006a00bc7c68f5f00ae18e402980ef1c820a5c0388119185237d483090810cba4214360808110be12dc6c440038c72014c077804d20f639040018f5f00d60a5c03881191bea418432e8065210a020425b9339159a20647c6932118521b048404081852e53d441d812280d7000c7af80ef009a41ec02bd03305ea364c3ef881d00d6013483d903304f218e40298e411c8609f4273865b210a0c3436f824500e60a8492f823f048246ec5f0964d06fe0d64a154003809a41ec7e7829100ae06bc0d190431fce000c8198d930fbe1e4433c906c80070e3c14a93b500f6098496e906105e218f4265800280af0a44720880d2066015c04090611196138c14a81b1928641da040c057096e0a449fd878b2412016499c405785224fec3c59209101a40cc7208e4300ae01ae830889120d9015e8ea8d76809b3f3c7208e43009a3e9402b90610f023d7c017806b2066002413b901d00a6089403e8fe7034604a47358de920861e3415187a7267a560a035ce431c821a8202bd06d009a3e94032862b1f9e01ac328822b0102015c81980091be6407202bc62b00ad02067e7804d1f4a0194115806b0ca23d7c092802f098a346c81980810416410c146826d1b9254a44fc878d0bda07448e481b084170a749bb41b19c82082a040c04d024a3d7c7e78e4120ee06c404089f9203a074c02988bc8457126c72084b709e613bc7af9077005e346c0d89033010e1e343c591c92412127c24e85ed08d2082e03d91e71182410c80e8281260901ae026861080af0a7c9ad404d9f9e013403a806d00f201dc7f38f5f20c240cc004901d005e04a40d18057001a09dc752907700d6410c15193772b0619441a0908502761f74955406b845641b2026c62b1f9e3904026901d118240cc105907709de01ac15282a31ebe410c017826d1cde421485b908c80d7013480e8053041641dc2778e411182390c1129061241e1364836903309824214162806a898309d413b84c080d71b840358f0c89b319449bb44c19ebe0cae71f90428417390c720822504164182112c4e50b69082e026901d04163d7c72088c1206609dc7e781b1005e017426492bc84173904460903300a6390c1528d7f0f0213cc10591a320c210e483684c1044a497cb26868906fe50aa112ce431c821e04830904304ea3fbc9d89084809b41b40049033009a089483b92f11ebe549c14e904304da14fc7e79043068a3d7c110908906de39c44fb805f03a24a5483042259f9e0024819804d044a02047af829f008e02c2040c57b01020a0c26d81b1145227e414e81da844b15ec7e7804d007612dc27984e51ebe418414181b100be1f5499d87290f1a421484091c91f6a0c1c375829d0bc2410c4fa89fd06320892026ce4325e23d7c0938283009a14046f8908120c2187c168866484db06d40d790770a823f3a122d0430e76058e83b853f00cf1cdc84440638a664a32004ce411c86002483081631ebe1e0483d906d0dd209b47d2850f210a0bdc031811b10e63e32031c06320a6058c7af800920c209b47d2850f210a41b47218e410f0241ec02384e700e608841228d2b00ce136483b426d82c63d7c721800920c2390403190530f0241ec83686e904da0bd46c988730fb63e343f4850106560b448404063a0da018c7d2800920c2146c0318fa502c63d7c004906104da192437085611d2e3e34020811b211e41ec27688528ac3018c7d2800920c2058c7af8e411c86133c266907b20ee4ea42b0928c8d8b143c830451b8a1e4212031c1631ebe1b147c6804100c60bd4004906100e609b48368ae520f6195427687d10fb2146c3e587cf0f361fa407c832b01721b5c37390810036189c9c487e71f3e00a23ecc00920c2058c7af84ed0caa0b44a9690808fa3002483081631ebe13b4039865501de41d2362c62504da09fe16780bb0451058e0b190530c4a09b4430906c82c70174004906104da058c83d827f2556) (q (ReplayFast.packedGroup 6 0xbc80e862d054609dc43290850ca20e8434389412101013683b929520c2001c9799032806f001c819805d0006414c019827b006e01443ef8791103a3964045907703523f9c94a804c806f000c01b905280a3001c819800320a600cc02f8fa500a239ac7f34051800e40cc02e827b0006414c019805f00a24184044878b0f363e94017901d252a01f483b80651f9e05842f6886c80cb08640039033009e04ac01480b905ea03e202fc05120c2001c819850f10ca4212028c007206609ec02e800320a600cc911800702c500c68d58030809b491483040318006202a017c04d000f000c8298007053e3d7c01b800320a6001c14c901d005e00c47e7800320a6001c14f8f5f00660a748218299203a09ac10d93b70ada3e947f3885d1d2e3e32018c00320a6001c14f8f5f053a410c14c901d20da13442c7400780be01447af800320a6001c7e7803d1c8241b426880652086163c80e828d00ce01dc7da91f911724214018804b2676049c83089f309d2076a033d06d00a201948218f5f051a001c7e7800320a613442c7901d0c5a017c7208fa5024a016451489f303b6074427488bd20c22b1c02586d7173a3e32032c0511ebe479c7f3805b0006414c268805f000e3f3c01e80870f1a46ac001848520a5017e0288f5f000e3f3c0d781a32086479c7f340518006414c0038fcf007a3904443901d00a2017c7d28f8d20da000c82980bb0c4a0b3ca8e812304521e64140880f208636dc94584cd20ed017e0288f8d1c82221c80e80712a0e195c7408fb5210a41b4167800320a61b845569061275213b48f1931080a3000c8298e41110e407431280712a0e195c740845706ea001c7e7804100a23ed417f811b0be2425c9e080ad20c212dc27a817720ee3f9c034806480a33e9402080712a0e195c7408457000e41b402f805120c213b47fc835a80a33f9c030800320a63904443901d0c4a195c740837500e2001c7e7849b0972019483b84f5019a0144059406588d2353a028ce41110e40740038fcf0cae410c0ea805109ea4a6c844405f8082000c8298e41110e407432b8e8100e2001c7e791e720864ff483084b9050246ba028c00320a612e4140840e800f195c10d80031c82390c003855100a23d7c19480711d02010c9d490772a0e115c234812b037e22946d283950052122c8a282bf0b62106406183650c150146836800320a600cc26880511fce016c02f901d27224f648219089035218849b0808680bf0a0c83680511fce016c001905309a200cc044878d23560a2a028d06d0cae086c00190531c8204ac8f3807b1ffa410c12482f1051a40740289061252a41dc0da805f1f4a217435e8f8c80bf000c82984d1006601640e6808b1f1a1e2c024879b262600a2028ce4100f6092480e91e720860a34001905320da1344019805f0f3900be867878c800f000c829800727224074312803f23ce3f9c0178f5f0db212dc276906100d2428424e402fa0da000c829800727224074312803f23ce3f9c02d84d105064f42003c00320a6410c0178f5f000e014483684d1051a04945144051800e00bc7af904323f20a3483680318006414c2688d0e800f00bc7af90430436000c8298e41096e00c483084e900fe4c0c83b824906ea0a340da901d00a23a5c7c6885b10ba1e2c7f387ab00b6001c0b940518006414c3128f5f036a3e9402c93e48063410c0178f5f051a12dc7af805f0006414c019930b011100be10d80710086541c178802f223e04ac45284b709da00a407f906101723e940328030805f01c4a8382f10cae3a0422b8e41110e407402190430436000c8298fe725ca0e7419d8029017200bc25b84ed20c201a40188fa5017a3e341408e9680634be424e402f8086086c03886571d020cec01495071c82221c80e832920ee000c82993c1016603fc19e802f20c2478c9d4402f893612ec2ba8c03192a088c623400380623d7c017907b00064bc4819400380a2000c017907b0a8241dc0188f5f09e6019c88f84690aea3f9c004901d2722410c13a880880cf00bc83d80311ebe015e152805380124072028c0311ebe39047218781005e41ea018c003005e41ec2a08031203a4e4483b90430a8a00ee39c90888063000c028802f20f6390c01890611be20132018c2830006150483b84c900be126c018803b1fce11a40d58862807700248198003005e41ec2a0907723ce410c01d8858809b0024819403b8c4600c472a8347050e4f7a017c0030a8a4224017873520ed00be2a0800380ae4184026907b20da1ba4261804d20f600ec80e8053005e000c7d2806d023213c40d8853f2112185402b90610c86019c33941b184d60a3c19540678076407431c802f023213c40018fa500da014c7e7884d10961e9c0338241016602c49a583410342046c7f38f8d025200d409d4067805e00ec80e805700ce418208cc04d20f600bc83b803b203a0464237806282c749148194119836241ea033c297124a40ca02bc0031f4a013483d8e411c86015c83b850d23be018e39a908880af390c7208062805f000c7d2804d20f63f3c7208e431ebe00bc02b806720c2046426f806320ed04667af903300ba41ec14880890f164524700851a80cf3d7c02b9033009a41ec7e7802f0996346a02bc04d20f6019c02b908480cf019c840804d20f600ec80e80031f4a3f3c7da82952086) (ReplayFast.packedGroup 6 0x4c01080c501da343405283a5024a243c077803d0a7a11842d387ff227a080c497405780b6251c02b88fd128e08644df805d018a234c3df887b22ea45444cb870307ba3e6a02ec05d07ba343444e405d937e17ec3068219130e1c54382901b1f160b3c00d405b938e016c02989470c0617ec10d821900be0aac68695e100ba243c45488a11106252c4cb871f129a0fec1be405d8432349c4dc888b1216017403286f11f11017e48783dd07ae0e9430486030bf6183410c805f124e018c3a28d2712c2239c8ea4063884225dc696890080bf0e9445785bf0a7a0314188405b928e180c2fd821b0c1a086402f95e107ae271c02d87250002018c01d89a880b75314042805b121d018e38d89d680bf014c4a389c7121e016c693896d00ca349c031805e80cb08643568bdc80bf004c10c802100be3e0a031cd270026008416782d10d5a3e2402fc0ed1a1a199c1d2898b11f1017610c901f00360b44356908280b708643b689eb203e006c16782d10f59016638d800080af349c04d889d1a1a0f5c4ce83dd130e0ccc05283a5024a166407789b5289e247401ec03d0329014e026809b00a3271c68189810cce22ba026c2c5003500f62e7927c80770c9400d403981c217540858846806f03842834033a0fa09cc81a40319b065452017c151237d00767b082772069002612a95dc800f04a403087748007018405d877c8003001c83d800320a60004267906c800301440008f5f0006414c019800910a21e449db8fa5109a46ac01b903304360074003907b0c2e41b427d87a30a1e02240468f8d210a016c35f8fe7208621740174009800e41ec0358051000e41ec0019053265a42140008f5f0066185c339864320c24f4c02c864e800341b40009081006240cc004901d008a0864003907b0c8a014400190530dd237dc01d8ae51f1a41847d2811b017a224c17180730f8249d2000c00720f600c4819864500a2000c82986170dca19cca7c884d10963e948d5892520c241b48fe800122a6146a018c051003a001c83d800320a6390403880310c7a190c83084eb20ee013401c908119fe407414b8df50c6e018a01cc00720f60074018864320c213ac83b863f210a001c83d8735010100c6003907b00d6000c8298051000e41ec759800720f6000c8298039007a00fc7c68fcf203a0a5c9ec8c2921124204018868c80a3014c0288f5e80a7001c148907a80a3001c83d805100a6420402e903300e2015c842826b000e41ec7208e43185218cc02296191f1a09046fa878f05b60a3c331904320c21c841c58acd1e120c0c7d2405d800e09e483d405784d6001c83d8e411c860a4413c8285051e3d7c819901d208601143c7826680a709ac003907b0006414c1488279050a0a3c7af9033203a410c0188f8d13f6215c7d28fb5210900c67208e4305be099c842906d000e41ec001848320a500be0d78fce803b00747af800320a6001c83d8c8d109a1e340019053003a3d7c019800720f6185c148932d276e42147d2850f00a6418200ec00320a6001c83d8617003a4184018802f109a014e71a906c805f000c8298053006e40cc038802f26363f3c01e8007091241ea017c053006e40cc003907b052e407414d90430e6e422401785431f9d014e003907b006e40cc83b80530536250a029d077009a00c4003907b003a256492f89428063001c83d803100a30a1480e4031806e40cc038800720f6000c022828f0362410c23786d90a9d007601b903300e2001c83d8051003a0a140d880452039007601b90331aee01442b3807100624c0c93b8053203a0114a7a8915019a043406a801d0475014e0288037206601c4018931b1f9e49dc9818d770ace014c7c68041019a410c9729386806300dc819800720f60a5c80e906d0dd200c4412851e80a7000c74b905280a341dc028803720660a6c82180070e7641ea028d077009a00dc8198d7700e24c0c8f180b2809b001c83d800320a601040228f8d120e407201bc00720f609e401b906120da00ee003907b0006414c30b8226806f00ec01b8fa48077000c829800720f62b948364037800e41ec322800320a6185c287908522a61b7c000900c805f001c83d800320a620448fa4007800e40cc029802f009a00dc7af800320a618b402292a720c200ec83b84f500ae3f3c02881cf08de02cc343908900da19449b18fa50eee4212028c0371ebe00ec83b92ff1fce13d4017804d000e01448194057806e3d7c01d907725fe3f9c27a802f009a001c819939100a3410c1cf837704ea2fba01dc0511f9e4e4401d4051806e3d7c02692a720c200bc00390330006414c922881723563faa01dd043009a4f6401d402f805e013601b8f5f000e015c819402f896e00bc80e862d009a4a8c830404d8006084a01bc0072066000c82980372086013425f84d520c241dc004901d0c5a5012026c007206609dc01b90430006414c0039033009a01947e78067203a0a8c028805d02c2187402f406780ba1894138816080cb00dc821800720664e44029405f87424202028c007206609dc842804d006e410c003903300ba00bc80e93911f9e1b7499a404d800e40cc029804d1fce00dc821800720660174001905300664e441518fcf034609dc045878d0f1646ac8a4936310ca422484292ed07423e342439080809b00dc8219077000e40cc94a9061009a)))) (q (q (ReplayFast.packedGroup 6 0x35c07380248233051408c81f5226627b20fac58d11d1051608c81f50b1a05142c4857f11aa42a446c41459d9616f43a1857b08f211dc46285890afe20d446a88d910e2051445d81df2bd907d608c948d139207d420d814d0b7a1d0c2bd847908ee09140ef85c7089609f4419815f0ffe2e6c0ea424583ea0fec12294c5126109162bf89d8828b174c293814502ae0b44731805f004a12b412242d18ba6149c0f09145081616ea157c0e1283508262e98208852f47543a3800529a2016c2c9848d297d0466157891102320a5c21f89ec8413042c104884729ae033c02f42af8232276214bc9d904c20a5c49888b10ba624244c18ab11392502c18b896e853f11e423b81df0b8e2baa14dd1d50356079c0f28e17020e0aba14cc10d03550a5e2e3829682330464488418182ee06040a14119823252ac458429783be11dc23c85bd0e862baa139c47908ea0a7a08cc11911d1084e0b18459040e061c0a182130491058e08194c28233058c0b3811911da05a447d8459273509b623c84770bb609cc41e83ef07da20ca08cc16302d2059c13085c502320a5c14c893102d2057c4f689af04da4f2214cc47308f211dc3a185bd08462bac1398e151c4e06942a08dae852f057c48f899f08b2424a136c443293609b4033428f8b7a245c41a427584ea16ea139c47908ee0ab41f983f515d5046621a913102ce24c40af9395023209b603c847308ea411c2a0905882c70984488826d08ea11e42e2855d105a21042ed85bd04e6058c49681bb1381058e14789c90886058a147c91f28e6221213ac52b00d109ce13085c508ea11e42ae882d1082176c2de89ed04c2171423a84790aba244441887b308860f240dc81311b9e22c2136c47508f217142ae88310f92244413694731161098602689de8493014c0f941cd88b207320ddc43502c711540e64161886a11540b1404d809a27240b0891108e647dc2cf88e9037627b43b292fb108a150c29f8999026a3f0a0ddd1f70b3e23a48d489d90e8617041308931156222c20b0c29903d2295ca468ecb184e1d940dd89ed02c223a44e889990b060f0c33587050b9209244178740841b04c448141bb8ece27a2026d1a9051247dc4ec804d0b9e24c413a828e809b0a6c4ec8583009a244410689e914ae17a43b0800513da167c139893103c611648f48187037616ea145c47308ea0a2a144c28913b108368fb828f14ae47dc8d485cd041a001414d866b0dae11cc23a89d904ea24c40f185bb0a66140c82690470d6651fa106c6d708be009a026d43311d246a44ec8275126222c42e795f529320fec1068157009a47a20ddd1f7037614cc34b87cd0a0909ce474829713b2172c3b0827313d90af68ea852703ce079415e8183096250e215ec05d004a12642a442af8932009214fc1711d8e11c42ae429b94ae274214cd1a913b10a5e2e4824908e2219a147c59f11d10a2e70c8e1f25aa38c2144c9af00b31c8c02c4287a9a21a5c3e691f0850b12942f793f3270614b429786ef2bc601fc24a80688503093c3a9416192620584488427f891a534401d86b31dde05ca13ec1df08f211dc2d787c9040109d62e488670b0e1f14416824884e710bc3b389c908960f243fb4271884653da136c20108962722133c903135d09860ef847908ee17242c387f910560922127c69729a1093634b919c823f029c08f424b814e075a124c47908ea059c2ae42458ba650e211fc431248108ae381874080fb593403e4229a4021c4479c42279bb24fac1c1422587660edc1d68ac48437108c7749368843301e491d421382863ea4061403f8b9e022c8f4401b807e006a108c17d2992074407e810300b9082e358919c805f17342894013802600ba0e6c013134506ee0098822836b004c47941b1802616da0d7c01311e906ae00986fa8353004c42e41a3802614e20cac0130fad05ce00987e6802b004c00a4163802626220b0c01312b503ee00980fa82bb004c459415180260baa0a1c0130c5104ae00987328233004c10840f980260af2076c0131de50356009872e819b004c39540b98026050a04dc0130e4d022e00987088113004c36d408780261902042c0130c690206009863080ff004c317407d8026186a035c0130c2501a6009838c80cf004c302406580261612031c0131bf9017e009857680bb004c0a8405b802615a202bc0130ac9014e009855280a3004c290404d8026122a01ec01310d100ee009832e8053004c1574025802600a2010c889047d006e7fb86252331004e010801300360c844e340138026009430485fb00761ef401e86bb0ed60864841901f05a2006a01ec085196d00ee01d89d5002500ee0098ecb128e004c2fd860d0e2a27ac44a80250c120864845901b00360b3c16882c5085a3e2c83f874f049621ec02880e12b56201c5cd889c804b1ef404d401380260086026809a8027243c4e38053004200f402d87450432006c4738013087a45ec91580848027230c009802502ba006c01d84210432118440087b700ae263c4c885bf0d5a2f7485d4057803600ec10c805d059e2f747de86ad00ad0176210846110021edc29e81eb0b7e04d446e405b938e014c010803d0eda086480f801b059e0b443d6897711c616fc6e34057826a237a01ec9c705aa349ca35808512a10086029894700b6015c0108311115d008616a8d270376) (q (ReplayFast.packedGroup 6 0x1bc0564251a9c209bc32993e682271a2405a94e081831a2405a847a815b547c0564075a882044a034c06901f2504c06080f9086601a4ad0825108ca01d2128c251176906268d89626818301a403a84a50ba212dc13585270b2611942b782691f4e418c9c2903480eb102c034c0f90866516c060829501f2175c034843308ce11541c48075215501a607c82950182118c1ef84d90ba647a40c4806901d247c2060c0f9018210cca2d40c1800a0a5407c84330bae0bd403683ef08ce11541c480c087df03e41ef9237001d0e5e28e83ee85eb0a5407c84330bae0bd403b83892b52130406042f5800a03e42198409052a001407c82c507be149c2e891d503c600ac6838e0b072e2ed42558579256238e214acabb09ca0bd400280f90866175c14a838905ce104c8ea42f585ea139600280f908661026204846685eb001407c843323aa104c0158e0b1af61a5c17a82e714a20a8c4b844a1894a1f8425285d123e64dfc250449d82f21272271c68f0ca219a2260c4550981137e219860685b30f7c1584231857208c4ae0825705b201aa25dd2590d36197425d84c689b716f49dc438b8bae460c1c48eb923aa0e248ce80e908660ae417386d108a6079419685f100d61b3c369869b0ed203b4a3e43898d62276a1acd183057210cc1c4835910ea0e2c95b850f13dd0e462938391251113665da8464844b17442198d6d044a1bb406044d5871e4d1495b4075a4c201d423244cd914e45ba264d3b918cd01be03780732871131e2e8818488d316f42df8468850b0ac414282a887230e442a544c18ba247a40c4806889771d1c1f68eb885b30b6401444ada362522ca2594b68943537c36a449fa7f2001224ec59b127d125619981352b95122e2c68ae286f71cf41bd8740891310e48b4448782a642a2242c5d724b61dca241c58914e911e605a801888ef051caac44758bae1dccacd4473888e2e8a238c3b3168111a62c48b5088370d6c3ca440f8b7a16fc5a442858c5a1a0207cc0f9028b164c2938145127d043e3b68e4481f3103c2e8810f0d5e11043af870d0e0e03e403f84af0a25043e2eb80050eda566202fc4a50ba20a1402f810f0a29103e7f9959a857b16542e880050579102e002959887f70fec20584bd1b85102e82d84d71ea50fee823904d09963d421fbc1e524dd0fce225922884370ecc10d43ef8b8e1e220c9c19307dd08962528512832708941f9418b8326062c01243f5845a44d21f9c3c9077a2b0a1f7c22515a60f0c64243ed8d6e1a9401443b7876e2b641d38ad0876f0ec41dd8c8a874347548f88004873f1074adf4395900e48a20bcc18302f10e36357917882f305e40124149876a091c3368148810b1bf40424387862e31420d1c44303c21d140d14383825a54d21a5c34b0e810dfe22b947886fb109c0f743798b122eba089c7b702250dde33683c10e8105268109411207d03960a480e514d501360978024800f01340034003809a000a1b2c04d1a65002e026800a86b701343ba435988a610cc15c838723050d1e2189418867b17046ec432f889233f2195c723065355a400043038b7e2d5a17fc76908d90be641f88be83ef462c41f40bd8b1a4ee2024c5bd1d3a22fa01fc1f72262012422c803f017a4daa176c45107a63ab213ad3af23dd068e13a81a285d71c4421e918700d2068a16fc439045a0cd417642d1859e407a14fc3c9055909b63db826c853744f4145c7ff107a21c423088ab0e7257da144c6b922ee03ac75785450a1109b6026842f0b8251b40f78129006a4cda018c23b281e00c2131c5c10f6a21c4130cebd25c107d615c8a3c8233175c93d404d84c6078c0268745023227642e991ca82330a24026811903ea272421082610b7e077423c84770afe4884575826d10920fd41e483b3100e0b7c4744289809a1d1413181e323aa0b42026c1f5009a1db44f6826303c611d414d91d5000a129477e426384c624c20fac1f504c624c46b689d905a2046413085bf03ba11e423a8477053627b4435857f24420a24575883d07aa0a2c4148e110e62156a14dc9d905a2046413085bf03ba11e423b87430afe2baa0fac261023207d44f6829b0af623a42c0858b13b22744293954b102a556214dc261023216fc23c847703ea27b43a181dd15d6098c49882d103c6099e8ea8287000907d60fa88e904c624c40f1874523aa046413085bf03ba11e423b82d113b2176c5758d69107a20fc1fa83ef07ee26643f887b703da1c442f3813104cd07d60fa826084c7098c13085c7023216fc0ee847908ee27b43a1842f0b5e1fec3df887904e7545c0f7426384c61d14239829b1161098e08c82610b7e09cc175829f009a11cc23a8e2b1c32098c70f42eb84c216342bf88d884e709842e381190b7e0bac13989b70842112c17c826d0b12272c44f80a711ed0be61d983bd134a4a844c6427385d609842e3857f04e604642df829f07ea0fbc9108849100e0b7a125c5a104950b7e4e489af2b1e0b7a175c2610b8e27642bf827305b626ba16fd2a113310b6e21b8f9685ab1c0c93142d184c217144ec427d86c244d2122c5d5021614620dfc3cd2ac1065e21081710b92293a0c2c59505790466026811913bd05fe0cb82648233046448840138a4e17bc0c1818502fe17442b781bf00264b9ca8681e7094214ea0a2c527157655640d491f081cf) (ReplayFast.packedGroup 6 0xa6467681670b5a161c1f881b90f5e1edc3f681eb059e0d322f0c5cb09631d145ae8af518fe328c09a94ed078616b42588cec8b970e0c17695d887070e0c66b45c98b1e373a247c7ed031103663ff880110061fc43f687b101b10e0e1c18cf481b3062441c872d01b10e0e1928c56835f3a142dd852d010d063622d82990705004e08585d50a32004c28a41118212350c2ea8d570a3206340c3851502564eac0888505091e06ba2cdc1350446166c7e045b7887a31221c1c5d507050ca6391832919810e0e0f1810b040e16ec1c1937e8b6b1d14258c5d107ee12c42d7c101020e0094095864c896317447428515002612c42cc459ba80e402a2ccc12b0a0d164e1e487548b1f174407081e1118d161635980ec87474bd41d14033888651d40194583881a0ce42f5457980ba074a2bbc0fd014a15a40e84211814a0f5c10844a1857212822b6c10700490146068805102f202440ec44a193a617e422d810902ea05ec25080510ad915be129902902260f5c2b74575812200922b8c3352ac515be08280ff17b200922b6c0a5023915a609f814f0049159e1eb9592899b08b41ee84cc8acb0c9c18f8bde85770aeca2b41978766065a10bc00b0275085610a82170fe901162b2804515bd159618f8319155d158608394b08ab70f4c9b64553885e235a2a1c3a7032d14ee1f4839307cd14e61e38aa88a6b13fc32a84f88a5f2b4c1da8a9e8a4304a41b24271874a09c228fc3ab0117022c6ec451b842616a49dc450f8e361cfa286c5bd2ba9084e226871b0ef5050e15f802481b30eec73d408b826a54f2033c19307c63f72029c163042603f4033824900a60ff406c8143011642e216bc7bb0fc60b5a112c437291e1d6c353869d0e0e089401d45018b8a26ea27dcb8d064a2de227bc31f164913be2e2805e871b17141c644ed88920992274c2bf0725139e03e826489cb160415644d9883e1074619425997060c5c5c840b981be0f3c116916f114e0aec05c809304b2515226acf810609130620683ff06d902be3a29365015d12ee8a084232bee1d4c15687030d2e0e944d0867b161912b602c8a66895701645d144a1821255144e944959fc605a40b38ba2892310146b0447398e62eb4235c44f1429069628e85de831f10842df85c70896063c2ed82ad034a4252232c8bf234a1552231c2330565102e05481268813175cada43ef8d9a553a1c9c45724810e460869488871b01a45c0438b81fe041401241b3820a095418641ad864a2c720c7c4210366063ca7b87b5035a24320d9d12f0842063c0d994f686bf2c6c1928b3686b30f9c5b4904485eb010405942d9821a564215ec3e9208a18041df9282855710d48d0925d02850a7e21a91a124ba050c12d810529290a5608686cf291109e68ad935d0d2e1ad40158f030c76014408285ea84df04340da42699ad2329a128c07f0de908fe0af92c8844b01fc112423999d6162c57d423180ea2cd2114c58b18f1089633a86f684170f0c73d41c580ae3e3a0d2c1a50ae1012e363804a832f11340cb41a7887a08a2010c6330041063e2df81a680274abc0094189884e12520c2c451047d05ce3a3893a82c3112c239415d88820e320a8c00f14f1044e15c8a1c81f3115c4aa40e98896293a060c1cf038902c62238968815f10e40ae40ada3e6128432c887c80fb11242258b9080d316f403440718b1a0f24225806f8b7a108c15640698846017e2c6829e809f16fc21082ac80971b2c01d86ed1235002e3d4800a808b0c5c55a4043862e2ca2019c243009e012c6e64013a4d605ca007c0f9001e50ec07c8013001e1ac475c820b01d2114c21985d10d9e1b44aaf89ef0a2608c49818d8706b1004e07c800f0026520415c84330bae17443b4838909761d14ab8811507ee0542009c0f90716003e07c800f12425622007c5d101f2003c2ca803300be004c1ed801900de011405882251575004e07c800f0066010c2ca95b3094a004c1c8405f81f2003c924800f0b2a149c07c803300be010c055867f05b1017e2e891b1031217ba021c2bd001f03e4019804300d2003c32395b314fe16f405689228087003cad180f8807b162c53a400f80be01a429380f90066174400c800f0b261194252928900de144c37686ef0d961b1c24884f7005200f438e91bf0a95003e00780b5045a0f6402180af096201c486082aa80eb450403a405f80d203e4019801900fa164c02f407d88aa02d411683d9008601f40c780ae80bf149c00c951f00bd01a601980f92b6601a44ff8a2114fe012452e40ad8b1a27fa034c0f9006656cc2e9816113fe29fc52e957d1421011602280438086229c9df403381f200cc21980c11e9201a42ca937b0226102c81a80ad04f241f2089c0691465030601985d70ba21da43a28184815b01a48ac93f8806701a407c8433015a149c01984ad018232d2019c527015a01a407c84330aa228cc81a840b096e12942c984652512418c83c886f102e207c8d587930066044c235825108aa1144949411387260f9411b823906be429c97b8fd11ec2372c83e4033896e407c44080331fee13cc82a40c1895a174493b9345071e15e2056c06901f2175c05692770ba212b422884d5096502b603480f90bae1da42938a33015a118c06084a508ca164c944839307ca48043cb86b50e423a9a056c5270ba2044c2c9928904a2))) (q (ReplayFast.packedGroup 6 0x1f9459643a18bae12ec3b9846501c6184c75f8ac1074218562e3844b031e01a459943a19c8a2e3c5c683c9208a18542e283a1171118560348447064e2e141e78b668c27119407184390bae12ec3b98b87157a31bc638858d0b7a22fc9dc883f18c2450419a8ebf165a358497083cf0d2e2f6c284866d091a575a232c4bb1bbe185427d8613031e2c645988465166518565c38abd18de30642328c708c272afc1928aaa8c232c641928b308ab31234aa594bf0e16016c28145178ab200020b1c335079a3584641404382c62ac4021416382c62952021c163008631ca0b1c6111562058a150c517043a0a84a28416382c6010c649461182c62972304c7e5107d0bae11a9616838f14745eb416380860bac3048ab102c6531c3918cd30afe32cca638cd30e36042caf381c7180118362bf8cc88c130bac02194ef14dd180e38d8a6685d7010c17586031562377c5a5460385d63b2c5084455a2821edc21788d328da1d4c06281310d2e209a175c2eb08aa10f40f18ab102161754301811888ab010c17584550917078c2ea807f048911560f185d70ed22ac42458cdb02161754009851529a2140c2e992d5199a1694335912685d7010c2fd82eb0baa16fc30487450e2229e46a5883f0f6e183421581ed14de04c422a890310fd18363889177148918262df85fb05d629e46a5883f0f6e450453f8273885e09ca175c2eb14f216042778afa85d717540f187450b7614ac2bd82ea8bf7078c2e9d1d5028a0012286c7b72282545c85d44ef8b0215f41438ae680bf475403f849e8087017c0218c5e84cf1624027405f80be175408585150a32196c0f1807f070617ea021c05f0086099a169c7230002319c38d8c7a84cf377c59a845f0bae0b5413384210b7e117c2eb876d190631ec910883f0f6e45040f7850d018a1a5c1698c2509de4c94640832717c5099e22f85d70ba61dc40f18267087a1822133c2671905174e0f182670ba6320a1a4c83f0f6e45042f64173ac9a051c096854a80ff1b2c0b9807f00b60d22021c04300bd182e2c6857f15151816116821c8aef15fc6d9828715d905f6052801882c7116419a94c907a205f450681630aed010e08f845f0bae010c302927a8c13004c3ae46058086174e21e86048087010c2fd8013285d010e22f85d70eda010c277c0e30d62510c28593250df2194496c8d168087377cb0285d3008611242df831718a213bc55c45d38ba6078c0858abb000a472a0d2c58b034913de18b84f68c0f0c5c18f8c588b6f1ae42db4605aa46078c08585d50109180e0429522887f078c08585d5087d047ea63810b0baa27840ba817b023d1806188955a823f14540958519023e4eaa2fdc317063e316a2f7c0050355017e02f8a548bdb3af4286405f80be29722f5c3171865179e99991128bc315fc53c405f80be172e22f84bb8bae0b5621e87112ade211202fcecb14fe491c224805f0b96054421c85c5063648842bf883f00de45041d995f705aa12ea2e5c45f2c65017e53f8423248e11242e58151001e10e42e28fb3115601bc41f83a500ea017c4f845cb862e29122cdd22114f115ce5b18069152115962eb8db30b4a41e2272c075107d0ec62e28447084616f41d884e48a2f038c3588929043912c68ff9280891f038409141c9832a0774095404d813a072402644618ed207f221fc5150a32196c1c1d42f02e60fb21b5c1772b490d2624b850286570044006819e8143028404a80248013015c00442db86920e620daccf5064e30420d8c745036a0c1408281b0858f0b1c2b28c7d06363032163cc6d19aa0c745fe405781c61ae4283400980ae48fc00442478ec636b20e3c247076a27849ba90d3038e4372104c1d101b30294a4240338d9e1c3a004cc570066015c0048763086e5064a098c7f062a3042004ccd70066015c06c82090d5a1d14367810d098e002428b935929a248ea06cc0d918fd083e07f94cc84130c8460841dd8676050485c40d9862e335a033c5d107ee04aa019c05710d6315c6518cd700ce08240198af507c60eec66082d702122d7409a81dd08b6111c21282c7041e057c06c8460858f0ccc391956919da3adc3f582c70f5d0b5e18b8c7e858f10943f682c70efd019e019806715aa0f8c70795208413328c0198209177e33046e0843f19d9019e54b819900cd082610483288067015c2b9803285830c8418b8bde806700cc16083e91f5e315c6088af51946166c5ae4033858200cc1f48faf1822315c8c78ca28583015c16c8cd718fe0c5c62b405780ae33d213ad285213e04720d7c4372682119a0a4c10d0ba206ba076c3cd066a58d43418ac70ca6226202bc05715620e0a02bcc5701da015c0a4948107050526076805707060f6c13a92a118fe30440a48cc084eb015c076838307b64d0489c41eb824e158409540ed80ae03b41c1843723025762076d5d901da015c1c183df014a158409380dd0132543a076c05705b60e0a02bcc57177e03b402b87451982480434b802b23aa0caa076c05701da1d146608ca31b820a6467641b9a3de09d498087c30e5a123a076c38328e612c202bc38308a206e41e685cb1d5a2d741918c11066a0f346ad842b086e1d1408685a322da0ad4160805701da240c1b586970262088414c8da50242031416b81ea8b970c6463f41b98b9617845ae8af519461d141e181350856) (q (ReplayFast.packedGroup 6 0x36422485c51d960da4280883f0f6e0c6c0d786b100d22dd42f38b06835f48fc06c831708920e3206cc0d908d63b2c20740d9975616f4280883f1d9601d63f28b00808b02f42e28551046e010c022811900ea03642248ecb063e2a3457b81cb02f903665498adf119a2b847658a8904da15f40d7407581b21ef403a846b031e219c2de913d16be20f4689851d141e476407191f080eb11241b48501063e2c1403a8bc081b316043de840f08d614045d58b01175220fc421842f0f6e450441081ed03de1d4c3a88131018a1a5c3818e9b0a122dac240848d174a1474041866f09c1011605e82370086046406c8044835f0a1c56d40d99d960362087cccb0a3a336206cc0d90b7a181c20740d988d609ca066c131089e17142a8846b02ce16a4470877b074a1c5c9bc875721d502f605e861d021e10c402180d902a2528c0d783db03820c0c102846719e610142228bbb16b235843e1883f0402080c2ed815f01de15ec0ec812303aa024406880cc81b302f430e810f0862010c0d783db048e29e48bf8cf3040a10142228bbb01b22d646b087c30402080c0af80ef041204fc31041af8086043c30e80bd1d960834a51821b0b8e0c0c0d78cf2843718747658b58841b528c1818b0329462ee410281af8c621f9490540bd8086043c30e85d7041a02f41ed80b70ed20f6c0d740bd84362eec31983030bae1da432380bc8437015c0a8420d808608dc087861d177608341ed844f0b8e18cc3178a79060618d46268b5519de086c2ed857b0462162466f46358c5e29e431983db089e171c18c895d1646313c136857b04621624623462f98a218cc22785c70c5e2d542df8a790436176c2c4916519bd18be22785c70c5e16fc53c821b0bba14748b28ce2841b010c11b810f0c3a08345dd4633a8e629e2318cdb3050e1634576420d98a218c42df820d079a02f657780bd19790836215844f0b7e171c577858d0bb642549dc883f02be32f43db8451066a0e6444781ed0cc24c3c106463194f251cc5aa8319164518be53c947316b118860928123012204aa30fcb631652071c5a9421b907e1edc41e913d085642ec0f680c50435187630e86230c3d1876310861c8c53016c283461d8bae1874312d2012c7a54822bac09d0ae906a60d481d88c47174cacd8417003203d40d546218ba2003c02f963d1ae1187e2da85d70c3b1da4acd461b87ee16ba30cc55516e9185e5ab8e5d167d18562c48b448c2710bc2e3950b212a176c8d38520894b285c29041c19aa6054203ac439084620fc42481c100e905f602783a502f9043e08784a5046e184c53c84bb1bbe33cc30a8b59050e16246714615889e171c0378317074a2d640be8c508c27043c6694605956e063c59345c98ba2017c20b84c685a7054c2ca8c90821f043c16944e58b12332a252c2d3046e010c0878a79174e0c6c18b8b6f0c0a2df224ec0a503d5043e91f85d70ba2043c02f43698b7a16fc58343038b7a0c0a169c2d319e208dc765836905a60c7c66789b3168e0464668826d090f0a1c306426d8b7e113c2e390952a16176c03080f1107e45041364475814a057ca72441ba152339a1b6c5270ba2129405384f909261274080851484db20dc1364369808608dc1698bb7063e2e9a169c4bb08e90b2e2e8949084e709cc18f831716fd09ce5d4831916f5092e0718932847f1624905423780a2317a118cd8d014e04c411f81d8843704c4309416f889a171c2de85db212a542c41f816f0f6e09b405d88d282fb10e427288aa82c7106ca8e40d9a2fe10141ed80b7086205f49e5405182c6086c1ed84310c2a16f40218b910b8e08c40a980d91f2e45fc202844506d20db416982370e0628942ca805103aa42ac0af86970e9a080206cc3db02a610c49e7917f05a610142ca80d9229d08c60b186150436092ca4681510b7a488441f83db086208c2125c04302c6185410d8b9107b610c4a46824b163209cc2bf85890c2e29e2139c42f02a6171c2de85db107a20fc89e91411ac21d4419a87032b5e1aa2125cb9107b610c412582730afe162453c8487149909ce21685c703be16f43a185db107e1edc8a08d6103de1d4c198833505962924226877e84975234502421b8086058c30a8b910b8e09cc2258423051644f4896815f0b9215ec2bf858922aa086c30c815307a2092c63c461982c616f430c421b82c616f40a98a791922086a2e4c6150846171c225828b227a44b410185bd03be1d0c0b181a10bb620fc3db8a170a42455459a427382c609cc2c485c884e7010c0b186151722171c2de85db107e1edc8a0915504e62cb2290c0610a4207b230cc21b165e0a1c63a421b8a4e054c243854b18c61c0c10d4617890e306a2e4c5c9090e31a230ac1631906234495082d28c270f6c21882010406057c07781d10412024404e840d01861e8210bc035042d17262bf8c6a899305c410943a18e8a110c2e4416398be010c1d084c9158216344358a5528e610c459a85bf1722171c9dc85db107e058c63344c980860e845608a550bae2e4430987690c8e51cc264461380ae171c2c694730e2213244818131166a16fc2ed883f0f6e045c61244c98b1a2cd42df84c88a37059c2c6851a88cb07842e943a18086295423283a11582377c30a8b90869316342de834911550e8691f83a088cb0e845c38abd247e31c445f883f1bbe) (ReplayFast.packedGroup 6 0x1949b38069060a391403880af0ed901c6242801680d3005c0a8805f0439019600b815100be0d0402281bf0439017e00b84390682011415c80cd0bae017ca1586b102a2003c1fa848922f244d475c925b00ca1db47228393071a0d62032c6ab0572114cab081bf22b610541b083530e4617c42dc870100c9017e00b84390682011415c80cd0bae017c3b4943b00d201c40a8800f26ce0e34722839280e301a42eb8341008a005c02f8769287610e415c80e31f0245bc172801f072614ec76590450792163420785c72772176c65881f7167501a62eb8341008a033400b805f0ed250ec21c82b900e205442e293671c8a0e4c5d68bc502c201a2038c341008a033400b943b08720ae40718f8122de0b9400f839306b1017e15c85b722ee1ae413e9560802f056402f80170bae01c476581690aee182a0b4c1590af6005c2ac90da82b305642eb801700e2017c0b483411d96072c57d8ae311ca2a44225861282d305642eb801700e2017c1a081b302e62bec2de80a102d242540d78632836706cc2de8afa83670f3419a84310b8e176c41f914115f62ae434a8d610e063ee454841738bae01c40b98465039505ce2eb8071068211940b4c5c70bb620fc3db80a1212a542c030816902d62bec4728365152105a64648ad70c262a1a0acc05f019a2a62038c86b05a9017e02f85c702d201c4765805f02d222fc41f91410f6e05642de8c4504c22d2a0b4cecb02d2017c225818f0b8e05642eb82d50ae505a62eb815905aa337202fcecb019a05640b4801702e61d2c2eb8b0917061db41a48e450b86017c1024173819a2eb20b4c159019a175c16a8bc482b31634a0481b30b7a07042e385db107e450441e913d02d2078400b8341008a03342eb869f02b2174c3198199142a37b4b2683eb01de039c3a987510d2e1c0ca6885a50a96153c294849700ca05ca0e0c16928e6033451041698b1a50240d981690b8e16f42ed883f27721f945a141698b1a06cc2de80cd038208140b485da8383005c31180170682011421889cd2ac2506411884788367005c10d81b32812078443581c10ba618ca0d9d4090436005c4358b63046606cc2c086308367033411981992c9a0d04022886b16c616fc229822d0d9e06cc1c8423390d6188c2c69247045b4ee4532421b802e21ac0668bc48143113456c40959676086c61a40178682011404a80a10aca391c14c80168143005c1a0804501860284116857b0a5611da116c095002e41bc25b9079045a02a427a84eb09e241f483190550dd2190c4f2901f2c32140a116c341008a4b2c00b41a78a6a13fc0adc6830c4e534204ac5d7012a50243b840958682011400b80c3019a175c11981992c9a02846d9809481870afc07f80d3018502860508125024e0414095409583325934682822d0ed21c8c2188453139a5584900922d2bd61a5c35180290056069c0ad8355057e0094082825704be04943288283012a302c2d28302834f1c440cc964d034e47c42d2854f06063e1c6c18c51059e404a0d3d201034e04ac08285828367083c0d982b18256009424c815b013e588212bc10502e509565ab8ec71681071615882b304aa0cb416182b1004a1e843bc8257258e0d7429881c48467175c6828017068201143b8876908a62734a0482330292043420993b302490a0e90393ff08f509ae0868aba846717cc2fa85848463552c1b190a8802f0bcc72280170afe006e2e98a78802f0bccacd8565091a415425b88451d9603341a08045068e005c135801b203e08cc141845723e2534493a8230850729e4102821d071a2eb450f8161079201ba00bc34105e6566c2b2848d20aa12dc76591f129a2005c6148f61203e0a0c00d438d8332270c10e42f385e6175c11687692812189453c858104390bce2eb876924021a8c1168431245a1c440668341008a50241c68a790e460664af5964d060600a42d2848d010e129ca32851300d616c4179438d8bae18943b4436796e618645b24303892a08720b9d417061a097c1ae41478a56051c0b982eb0a990bce0ad854c85d7360c2a0836e85bb55dc41f42c3813e118a123c07b23b908c63719550843b15443919257000102061f7843b043a0c2418786c906ce1c4c04041438286533a116c2d50ed9087620682eb06b9086e21585bf03d9084e1e79592841b0ae421c9536831b04440c640cd868246cc022c045281203320e5c5bd0b7e2a3a066c0cd017a08dc0218ecb15322a442df857f089e42540d7c17115b106167638171227a20f4a1292210b52176410940cd817a011411b80430199036619883f8819b160421885510bae036423585bd0b7e06bc22883cd019a514c38886470ed22d8c75f8184835f06bc06c41c18a36331a0d7cecb08d616fc28d8b42830b0f3419a843103c21a7c0ac90bd1f72035c516801f030a1a4c16e82c30bfa4c3c4478899117a1bca06cc0d910d63b2c1b48501178a05a641f87e516110366a0485510bae06643918bc301b21da45d181690e36401a06cd25b06322e0a022c237017a011406c8043153206bc25d8afa835f108c2de874303be11242e2857f127a48840378a35212a1c0c41f83a5078e0c5c17980f302da1edc50b877f06ca0cc47dc8a831ba22a0206ccae3008b011405e8237008648fc06c81af08d6063c2de831706360adc7658605045a087450741afa47e))))) (q (q (q (ReplayFast.packedGroup 6 0xdb408740878b1242a461e40818b8e20f441f913d228244b4100844d195e32c459d883718690066043801702a6006404b80cd03ee29e404092210b7a15fc0b48a648103052c225809703ee29e400b81530032033407c83dd010e171c41e883f227a4504763820301de1c8caf58081080a378438195f714c9052e04b81f714f2005c0a98019019a5234043814b0b3616a42de8cb10bc213220a5c09703ee29e400b815300320334a46883d227a3b1c659409781f20064043814b012e44f40b58a79248e35aa0b5c14b010e006407c8097227a1ffcb14801702b205ac2de85bf08e105ae00b8019010e03e40a580972b9244f441e85c70906176a04bc0172b92112c22f83dd0b8e054c2eb912d02d6080c0af80ef03aa07441f78595012e12d453c876d0e46145c831414b810e192c0fb8a79029648820fbc01701f21b3c24f84c68297052c00c85c7002e20f441f913d228207dc53c8ec702d6297c043913704b905ae1ee816a84bb005c043843114fe1a54381926314cd07de0a58087226e07da12bc201048f113465941f78a4e005c2ca883f2282021c0a98a7f02ab458434a414b810e086c0a5859b010e086c2e3814b0bb6005c0a985892152312a0a5c019002e0f742e3883d227a052c53c815502d70cd422b82532052519c1cc95df004a057c15f958b03fd05567638c3a8297021c00c8341002e06840ac8c5d187620fc3db883d227a171c2268201040625ac594806102d60d9207cc019010e171c00b815301f203340a58155048e107c0fb8a79244216f45328171076603a2123c087003203e400b8153019a052c0fb8a79244216f4109c1851871055600b948d03ee29e4910857f0b7a05a4658414b802e054c00c80f9019a20f489e8155042644b4192814b14ed084e41e8155002e03e4a46808704ad07de0a5801682ab44f400b8153003203e4066814b14f23b1c51c414b87ba16540a540cd88760f74066801f145903e600b801907ba021c2e385d702aa07dc22f9367098e29e4109833508ae094c07c83990e2e057c89687c50afe4884416855e83ef055404385c703ed084e91085bd0b7e06145a041f78032005c2eb81f7081e4d9cae485db098e18320aac01700320f7404385c702a620f441f913d02aa112c896820302be07540778595042629e476382471875055641f9141010e0554119c1f70465091e8a0823514ca20dc531423596821554662415583ee3112043c711002e054c00c83dd06e6357c7cd84c1080a0ce419b8235010e01ac18740cd87ba10ec19a9029019a519c0aa802482f3076c0e8857b2c45052e512814b087642f40fc80d701ce05e41234257907e45041194247812e075a119ccdb0aaa3372118cb2302d22c72116cc150766084c662415988ae05620e7c44b083e171c2ed8a35055a42544248325064203bc1d2815f100e2c4cac994eb198906ce39c87508363112c21787430b8e077c2ed8a35212a20fc3db84a482b3094c52540af8b8e176c41f81df0e8610bc50b86128033005c00c81590e8a10f4057815324021c44b0c836f2bfe0dc40e78405066e153c9d9804700d502be19a83d1015d056600b815302b200640d9843107b6521420881b0843716f42df8b2682b33b2c0ac80192366086c0fb92470b8e176c41f91410682005c0d08a0b14da226c8a886130e06113422a83d114bd086e00b8153248e287c5008a1b08620f6ca428411037e20fc6a58142837f450422a8703037d07dea408016838346cc5c140af815e52120dfd1510d2a2bf20accecb02b2117c0d9c5d726ce005c0d8c4c70bc106be3818ff082b3491c0b985c702b2176c41f87b722820f1c5188a030bda288a0b9d1b31441050e2638a788033050c00b801907b6005c2eb9367098d0586b0280e8828700648d98a790afe005c1ed8a7907a20e940b9814302c205a452f416182c2067e76387c5105a342a0a1c143144d05ce1ed8a1282d311340b884c90b5242520b0c3211471050e2e282cd089642541568171028505662e3844b14860ab20a1c41f1795046698192dd0cae13f2057c33528ce03342b44019802e453c8d98017015e0064468815324021c440e8836f0656520a00cc01722aa02bc00c857b2366005c0a985950b42074453c86890232171415b85db107a20fc89e914106ce3b1c5fb8bf5179620dc58640af802e4a8422b80190bae02bc21893e0815f175c3b98f61208a0a345138a2f064a288a00cc57b236655840578143003221120a1c0170bae1db47b0904516d2050c0e8815f02b209ec1499035048e41f20acc2b7212a11345fc414382a6005a057d561002e4a8405740cd83ce13a2057c0170ae20cd422b857b2366175c3b68f61208a054c2ca85a1019a07441028b1520aa057c83184bf23b2176c41e913d015e09ec149903520fa0974aae868682334a1ca70807b033e4b7400892c0819b14fc17540af96da44b45fd407193a605ec0ba85f90212116c04e80a5028501a658683b3161d01965e68bcb08fa2c2a00bc0170682011403285d700d206c40df876d037e4d9c77d406980ca005c1a0804500d20ae421c942a80d301c403485d70ee6005c1a0804500ca017c15c80e322de0f9c82285390a5d01c600b9073023201a600b8341008a019421c82b92856005c0328341008a1024ab0845308720ae43a2827880cb005c1a080450bae) (ReplayFast.packedGroup 6 0x5c8aa8b2900cb02042258341002e00648aa81df034216fc210808700ca4a8412e80ff002e0064032825d2542021c0408321182d019604380f9010210842df844b003201941a0801722aa077c0d080b102b2033407fc74304c6073c10a81690af6184a066c017028e052c3ff89132c9902c621085bf0896077c1a0801703420334058874304c6085489e8613225a15ec23a40b1802e02942df80b10af6043c0af912d0f8644f43db883d222603148f8922119c102c62df85c70bb628d441f80ef0f6e3b8c889408781f2020400b801922aa021c95083d104ba02c2043c0f9010210842df844b0682005c8aa85c70342021c0ac80b101fe0e940d8962902c215ec3ff81690455056600b94810975021e07c8081084216fc225801900ca171c1a080170342029406688f701fe06c404381b281ff084c62740f98102108400c8341002e45540d08595144a234416980f901fe06bc0a5c5bf0896171c0a387ff100244f43db8203222603bc0628121013a02440618024828f0c8423e8bf681ff005c51285950b7e0294087815f030644b43e187b72226031409080ff056103e60328019002e165404085c722aa112c46880f9225a057c14a810f814a539207cc421227a1ffc0874081802e00648aa9481010203e419a92a107a2519c169840f02962c7c5a48b47085a488441f91410ea21d4c3818697028e16620a5c01722aa520407c92a1081e0b4c03285c70296056400b8019066a0f4422b883f294e35820a5c01729024a8466e40f98102006414a8064810f21c443c913d0f0e08c2040c01700324554a40815307ba029412e808116760554226859511a2075c207815f212a42a430a4081802e0064a40915507ba097404080650b8e16fc04380cd01f2052c0acc4870bb5052e215883f0f6e45040f787510ea6031438186970c023e6a07cccd1030a32c2066c25d014a0f743a2843d108a48046af86ed0de21a9c3918405041e0712043c5bf002e0064a4083dd014a09742e381530b2a149c46881d702be021c12382010aa61f0a043c5bf1962113484a90a909c902061a0801702a6068461a8b1f02d611342df88d11886021c0574065802e01941e8815922aa033404092a101f2052c0cfc32506422c4a0a5c341002e4554066808102b2019495083d101f258142e381a10b7e0c940a585db0af6067c0d7c169039d067e9108cee8297581441f88490f6e201c0e79629078e304a07cc0b1164a0c9c58540b18436581422585c70682005c0a981a10162176c2bd8ff10e0603e43a88169035e21c207cd221189d02c610d9605107a20fc424913d0f6e201c89681f72c520f1c5ea406582b202040668341002e45540d080b12c0a01940e887ff100244f43db914101f208d41928ec716a903e619281cf1986065c677406582b20d0400b9155016258142258081019a52042e381a1043603e40a58065033e44b42bd816903ee488459141f78896171c115828a83a30c941908b1308fa2fd20cfc5c700ca176c2df8b1d033e2c8a032c849100e01940e88327164907461e386fe82b3020400b91552902171c0ac92a1081e07442ed81f70c1a0a1c9108b4683a3005ca4081592542311441f914104650566040801722aa52042e3816b02aa16fc05881d10bb6121c0fb4155967606145a340b18bae056400b409784060804030812902761e941ad899b02e226ca040c0cd0682005c8aa94810b8e054c0d0859511a20b4c04b9605016205541928081115605a40e7858921522d3a0e7c5bd0896171c13181af845624320b4c01702a61edc3df880110f658a4afb83a5035d02062de87432c0a112c2e381df107a20fc4248081227a08543db880704061484b1483c716250556293859502d2200c40287850ffa05542df82b70a962d7c1e390a90cda1c0c234874082ab171c2ed83250b12106a058d6050896171c10d814b225a080c07c8155164a30dc4b18bd30a4245c405841558a4e0554400914122c257da0aac32700c903e662c832717a9025e00b801922aa5204468840f0a4e165406685c702a603e404b842d02aa21c443c87870ffa0d0400b9481081e171c2ed913d0342073c1238231840208ae89e874303be080c10a8520839f09ac30a4097881e149c2ca8cd91962025c5ff866d0bba0ed442090a90a961e14272822a81f330d458f8c4312ae021c0b740cd8682005c00c91552902171c0a985d707ba0294066815904ba095c225960501f2073c11888ab0af6075c0af829b225908c62e381690ffe44f4896825502be16fc53981d682d30c940b441cf907e212404087b72282201c0af832503ae05a42bd85bd2baa3af40e740f98896171c0d0821b029644b40af81d70af6176c424880701f206c4118425d87ba0cd4129902928ce577c01280ff057e287212bc40f0b8e05ac0e885db0af618340eb815f03ee095c438913d040211349108caa84af10b414041f7a44233420e8c83d107e020489e914103a215546578ec7199d07466688171196105ae61a8185187d0566a40927a819b005c00c80a507ba45542e381530b2a23440ac81d702be03342259605225a44f43ff814b064a0a2c0b4cb5f08fa330a0a5d13d0ffe5814087c28b01f32c9c23e8c38819b005c00c948122aa234404085270b2a171c0a9840f0bba176c0438097085a152c381875110e244f412b40978b2a)) (q (ReplayFast.packedGroup 6 0x5dc0ee4097821a002a01ac00b01de006409480350b8e112c101913d0ffe025c20f94f7077a281a094c00b006a171c077844b040644f43ff8019021a04a404bd2291635002e005809714dd034e1438a68812f034c04b800b02a6291400c8a5d064258cc51986cf061652cc53c854314cd054e0058a45064a29f2069c0f90016288204bca11001703e404b94b50016034c2e48c4502a60a1ca698cdc82a716fc30685db107e1edc85d80c52836045e66e8ccd022e334a069c097169502ee00c8c32812f002c04b80bb02a60554053848d0b4247c4a688cad09f2034c02d852902d5055607c807d02aa17242e3838702c215fc0ac4161803217aa0aac5c701f201f411b8c79077a099a0a9c097165204a618b8b34817703e412c809780160186af38125024602440e482948017018404b800b0bae02ec3b7959b19a602b666e8287015902ee3a284c70afe334a056c57d199901860058061012e336c2df85c70bb6311441f87b70b7e006485d80c523e214146ba8ccd0a3a0b3c808409b8b6216e404d409780162d2a030c0f9175a002e00580610af615fc678836d0afe17bc678406180c2002c192857b012e02ec0568c508177025c002831f0356307204bc57b0afa312c053848d09f247c425480d3025614ac0aa4095898e338a030c00b00c215fc2bd8cf10b120db4674406180c2002c2eb8095064a025c3b7959b0afe314204bc3250b7e112c00c8745053215fc61583bd0b1214f423f8c46812b018400c8095064a2c6c4a58b26812b1d1400582990afe2d62047c58916a5018600580f900c22c1404a8bc1050e00145d8857d011d02563a2857f011f131c5db4061864a03e45c1403581f22c22005c03500c200d404a800b0896171c2ed8849072a04a2005c00b00c316fc04b400b8b8e068451a808f0bb6018441f87b7064a002c0a9912f22260c7c09c8133017625240b1409581f2058401ac095006a05b42df8b6082db00d42df8325165105ae2d08155aab212a402e413b80322ce201ac44b0b8e176c4248807006a48a4094c019166e055461740358b8e176c4248807107e1edc225909502be28d40d083250016054c1cf8327225e444c09c80bb2a3a1e5400389530ace24d2005c06100320d7c4a7912f222600d4094813b0176002a04ac09501f22c245d980a7091a168414394d10a6a13e45e286a304fe00ec17e8546812b03e404a851d178502562ef8849100e12dc07c809502d30c945c1409581f200645ca8b7f073e0c845d08b73014a0f5c12994e7012a0c320b0c27309f505661de804e82ab171c2df844b212a057c0278325062e0c8411b8beb0ace0ecc64441538896171c20e9095055a057c1d383b9012e054c2b381ad1989054e0cf8b0a80ab01547b483fa8297124c2a7940f00a903e607c811f03c6006a0a3d1db0085045e3048964821f0a3c53f40f981f2047c8a68a6681ff2ac45a540f986ea154402c40f383363272066c449166902c62bf80b08193531c66940b1875a143a04bc4f70c210256328828481031da4a0940758186188408280698256518c01240198102025c1a08019008602540348369017a0144910883f062e02c403a8baa81630d0400c804300d22c241a0801707b610c400c80bd008602540348369244220fc8bf84911789025e1a08019008601a45c14095868200640218069002e4a8405e8551095501a61a08019017a15fc0344081a2aa005a034c01722aa02042df85bd00d22d8a040c01722aa0d0400c80bd0b8a176c41f87b700a2113c84a816d107a542c07980f1010201a400b81a1012a0c5c5a58ed10456045c85d89bd042d02562278341002e06845948ed1045607b40f78967042d02061a08019017a15fc1a08017291a01a400c80bd0aa202042de85bf279e0332040c341002e0f6c218801900a2113c0a9909502be0204104840508cd02061a08019017a0144227909502be005c218948d00d215440d0808124c6223c3cf88ee8103113c84a817114ca020444b861280d30d0400c80bd012a15fc03440958682005c8aa80b12542006402880bd0aa216fc0aa8317030a2c72034c341002e455405892a10032014422780bd0b8a15440d0950b0bb64254078883d107e05c489e87b700d20c5c59d80952176032404b4069802e45549508069163902c600b85d729460f6c6af84050965021e923844f212a05c45334081889e42540b88a0880d30d0400c80bd00a2113c2df909502e230ea032c57f015d006600c8017236645545848017010202c4169825d07a2019404385bf22aa01a400c91b301f20c845ba40f9837e20fc07c40b180d200648d980b1174616fc223847d0766201429e87fd018a488410291f106f2176a07cd221177502c629380170b2a021c03485bf003246cc5d1847d1002154c5e240878b9601a2040c01902e501a600c8017236652045d640658382006600b801901020194043806904ba005c8aa8321162d01a600b915500ca056407c80cd01620204043844b290201a42c4857f169a093c30b40f9802e45540408065010e05640588b632902054c034858921522d4a034c44b0b8e01bc19080688163005c00c915500ca056404080870162033420f844b0b8e0a2c89e912d02be043c2bd806f07662d0a066cb41030a2d5a058c41f0896005c8aa85c70b2a043c0af912d01d244f41458470810f) (q (ReplayFast.packedGroup 6 0x2d8a05ec2b9043d02ee08f8b08815b2d84056831f046d02b600580e326a9028e02b800a8133047c0c6408788ae5282040c43101d900c62ea803080ef112c051406b81b60832030c10705950036162800c80bf068402f40458682011202ec341017901461a0805080ab034415d4031a9ae068a008c4a10085002e005800d1489002e0068031189600c400284c7001a314402a8011001600344b2883f18b621ac3f28c5c80ab00c400284c7001a314400885bf00aa171c28e85dd107a44f4763800b20de1b5c018800d0bae1da421b866b20ce30eca2d868880ab03e40068b8280230034005948d1651003602a8077002216fc00685c7028a47c406290bb0f6e20fc2f085da80230034008805d085a16f414088790ffa0154910811680bb002ca468b63001a0044005876304490156006803180ba3b4a008c00b291a2844008874b0bae1da400685a10016029ca09848d034d0046005948d16c6004402a800a8023002c0068019086e05541ef8010801b003453a807700c2003400c80310b8e16fc52e85890f0645d2018c00d14fe04640358077001a16240058031086e0014005948d23023e5c52a8087028500c60058437001a0064a3b8a5d0d1201dc030842b0062052a035c00d14fd0186005800d00ab5234508400d80ee171c00580610b7e00341ef80a506220154af3400d80ee018421585bf0016171c006806b010202b43e1883f0bb615ec8ba870510ee21e485a87ef0f0e04c485d80c5024603bc0ff820302be0fc422681d5074a0f541a7822317dd0206030806b001a16fc0408019015a20fc91085c9192901ae006807700c216fc00580810b8e006403580990182176c05d901f04465902060c83f0f6e42ec16880bb8ec633aa04cc01928f501ae64b806b17cd003603b80610b7e02042e38019001a026411f80ad8856143204cc077085616fc00585c7003202642c480d70bb620fc42087b70f0a42ec5ee82d10ec61bc406c8671182d02662df85c70b12176c41f87b721760b443b18ca680d7559418a823680c3002c04080990016020405680bb01825234035948d00c205845958315162d018608680608183002ca468b628177002ca46813a815b002c435808080ab031407790bb0f6a1edc89e883f03fe176c0af90c68063088c3389014801b4a14a038d75047608f484f803100aa00342f991668103002c2eb80ad010202b400583df003210dc008d45b249a0042056c077015a02ec6038c150b8e071c60b40bb815a00642eb80bb1932088c3b4947b203d02ee05685d70d121da4338907c815b002c03b8019086e1a24a3b80ad085602ec0608c07029716fc2e3858901ae176c420878501b219ac60a40d9a02a0d141a540c184460c8c80a867119d102ee0568689086e32645f6842b0b7e171c0ef85890ce2176c718901520e220fc3fe85950f6e02ec85d83d508a20b24926928710aa08dc060844f01b102b6a468b17291a0c8c5b0407780ee02b208cc86b0015045e2e48a7880ef002c07c8159014e16847698127022e0f7c5bb801902b21684053800b1da6049c08b83df02960f5403b816b291a03e408c816282b303e45d9815902e61624005948d01f205ac1b4801902d905ce005809987be006418880dd2bce02940f58561021a026409482a92c6e0aca0b6cb99178a2ddc38288350ce20f04a064161825205820b5c00b10d6056605680f9178605ac00583df282600642eb8769096610dc2288453002300440ac414b84764a14a03814a82d703e41918b7682c72bfc1438b9682c316bc3104159814a0acc1548657238201ec04b922d0d01004621b922d0486004424e4155814e1684916848d2acd034e069924c82a706a40ed411984463d2c13b9008822f029c0d48d8c81a70ffc069407780ee046206bc5c705ba176a035d49310ee1fbc382806b162d035659c899504da3292069c10d282d02ee64e8185191501ae212822300d500d62e2803480970e94ac940358afe0ba2005c00b006a29ba005c0bb006a002c00c804b03c2174c2e38a79022e15fc455404b801607842e980bb089600d400c804b0ffe034a025d13d0176171c225820301de00d453c912d02be3b1c005814d0bae29fc5338dcd0252035c073963329ae110c307825b01aa1dc40259523261e0c4a06ac44328e21a8c06a41179092201c22580d3a452297205dc035015b03e4510406b875256f201ad4ab0017034c005803500d602b4ace85c9022e0a1c66e40ad81a601ac2df8035001603bc08681550b8e172405d80a30406542c3e180ad0fca3342069c03519b6054c035803502aa171c0ac8a3b14da071c069415982aa002c01a806b0b7e03bc086805d01460e5c666415581f200d45d6415380d6002c2df803501f22eb453780bb8e8a131c077810d00ba028c306950a8147113c639405d8202041c2d7805d091a16842958548812f16840ec406b969600d601a80bb0b8e002c077844b040644f43ff8097003248a451b40358176025c01a85bf0b8e002c077844b040644f43ff86ff074a1f0c3db912f026205e488980c50032098c19283170642054ca0d8a5b14620e7c0518a6514a604a4035415380324f545208a5901460e7c035812914c502ee07c8a21012f002c04b85c701de112c101913d0ffe04340a992290175054e2258317245208da04bc09701f2096203ac0750253) (ReplayFast.packedGroup 6 0x171c008804500ce04da078c5bf00220114078813b15f6329c6798427026a035c0a282388277171c00880450b6a04de64e8d6915dd03c62df801108d62be457d805701970c6455c40ad8ba6079420b85af03550196032800716c602b4057806716b102b65b08b630022011459c8a91015a2ca406585b516b1032e2c683c3089e171c0ef846b2b2a059c2d685ab0b521f0c3e2913d0ef604dcae687b1105a1e1441e8719068606f42ae83772a52177a032c00703c2019405782af052e33ca032c00728e60784008804500ca03c4065813b0ba6327209dc00701c2078427388050ffa040e2e98102822f03848f8410399e247c40d28ce281e33374a908cd2819703840088afb15de1d142c78dcc80cb0384008806501962b44652856b0a3a47c464c40cb8022233c18f8af880cb0384a3985c7002233745718dcd08d656540b38581026216a43e2913d0f6220b441e81b70aba177c8f884c51999017618b8bac800f001c510403d851e006a01ac237166a24ac5604007806a01740039247008a29fc4ff8a1114ba10a409a80d7050e00f202ec00b02a2001c02e8237051e294a02ec035000e113c0058151034229fc08b8a10806b001c0f08035003608dc1478c82806b078401a801a80a32beca498ad0806b1ef40058019000e043c081400794aa001c01a886b2c6500d6028800702a256cc839844f142229bc01a8a5c80a3110c00386ad2a464d34a4d40079442001c028844f00ba017c00c8341019629fc75f80651421032e92d8018817f0ebc53c400d83c2006a003ca5514ba29f40038a7f001a054418c8a44801b16f4456846b13fe002c8de8a1104da15f41438a74800f29f40038a7902a2002c4ff87450b8e0ebc6b48a10800f1d1422781df000e27fc2c09595142a233c3e1913d0b56491c537883d03c2110c14485df148a147407e95cd14ea114419894d123e2106435180be800f002c00391bd248d001e00586b9001a22b422782891422109ca6884832442542c84a80d7107e03c409c80070f6e1e5406581ee8207040c4fb40eb8b7a171420e83bb0b02140475780eb00de20fc09883f10fda45041a687530442570a08fc7bd001504661478150822f0a3c032c5bd00c9040e50c8a5b0b7a11aa042d59d010903f66e08a6680cf1d14a0d806100cd03e6086830a819b1b3c019810d0a21025604a804301be24ac05780cd04ca20143fe8d130a3a004ca688b5281bf02bc04a804312562d8206cc745013101f61a08ab1015e1544008807c815f02bc06c80df01f203f4a3985810b8a16f42ed883d227a017c649805f10ce2e6207ec0af01b216042e280f90b7a176c41f805f0fca2ce207cc0af01b2017c07c9473192602bc06c80df00be329c5cc8ff500ae136207cc0af01b2017c07c886b194d03e605780d900be324c05780d901be017c59c80e5831e2e6206fc0d9028d036e2c085c50bb6212440384e708e5036614780af12560364435947316c503661a080af0aa2175c06c80e1293a1db4008856508160af206cc0af12562d8c057892b0916015c594842516963fd458440af802202bca39886b0396036c00b8a8501b22b3a06dc28f002202bc4358afa815f004400b80af15a10366304922081a34e2c064c317157102be0088ae30022022435680c90022025454c844b015d032622188f11b9e151448d40af806a2a42051c109091d02560088cfb0439023e07186b1054242aa044c28f15f501f62eb8cfb0ee20f8c0c9925721e5013e092812701fa040c06d80890af10046005824b002100d621385bf0069004600585d701ca013c15c807d0016013c250801101ca023c6668bb308960254052856f11fe0ecc65c409599d20c9c603404f80220014005804f249232e45588bb3030a0252027c01101ca333463c831f19d10046072800b0bae004415c804f00fb10cc10f8ec8809f03942eb877100160044250808f0b7e00342c4804f0a3a19ac03e85df107e210442487b70f0a201c05180af08fa34d41bd89c50e0603240b78cdc819311043ad40af8b7e32cc2259113225e0c9c91480c502622fe42668c8a8147162404780e50022002c250804f0a3a01f42ef8849100e20fc8a087b70cd6175c3b88005034215bc137868901b23cbc06f8305192501f600584a1011e2eb42ef8849100e0c9c23e8b770ade2e8a027c5bf19b62f0c51a85c708964254077804f02be0ef41e3822d1949004600880e50bae028c3b494130d1241f433586711829004607c80e5011e002c0d08589002201f46398cdb19ba27141368bac80fb16fc03e80c9046e0344057831f19f1032603e83bd0182013c2e38bc48023175c3b8800b0022045c66e828f0191045e2c49079001600441de8d23208903e6072800b01db175c2cb40e5a9b2002a068cb9901a2171402e40df8b7e444c23e81b1018a331c26a8ca681b3002c250808f22ea33741f98bc481a32eb45e28b9900fa05f2060d22922ae524a056c05716c5023e00594d9001602b421980c116c202b40058433011e030626980df03f2039408e813d017701542b6408f8176028c00580ad2492023c5a080e30e0a524c4998877167a1e142c48377161a0294a28408f8176028c056800b0bae1da4a098b630e0a524c43b8b170f0a038c93c8933011d02ee05180ad0bae1da405b83db167102b600591bd169602b405d80a31296)))) (q (q (ReplayFast.packedGroup 6 0x24243af82050d2e1acc01581488087355c5d6403981322e8a01bc00b000600440038a9900fa066c57740358e8a003401a80068007171c007800b0022003400180370b7e109c06b85db026a20fc8a08050806f2a445a184db16c5000e2e38011000e0bc401b85bf084e035c2ed8135027204cc41f88e501421edca85909500060df201bc007017a171c0ef8011001a2a445a18b2906660eac9dc8905089a059421285ab0f8a1f1c1fc80e90fe60ad45a5838108a65182007c00f0b7e002c00380391f6e1edc41f85db015a00da01cc039001600f600880ad15dd00e6005800f0b7e352c41f87b706fa03149aa8006806f0444102400f801600340078b63027610a42de8011001a2a44057850116c220fc8a087530aaa1a5ca178b28801f002c00680070e8a00dc005800d001e2d2c4358b61086e001c05e8b290aa2004400685d728b60c8c49b400f801a001c3a2800f006f0a645ac400f802200345488007119e003a01ac0991611003e0888b08801700d4007800b003600e42df800715f6331c28f93b902be355c5e2400b806e16fc0098d4b107e1edc1be80c50016001c2eb803d233a0e24a1d403d806e004c6a58849100e0a3c66e839f198d00de009800d168602c45b1400f806a003c00d8037007355f44ff4037800e109c2df8afb125604d453c80d703222f12007c00f003600e401a810f002500d600d85bf084e00d401b89ff026a035c53c85fb144100d62df80070016004c6a5883f0f6e0df406280350d72467201ac0070b7e00d201cca6f006e29e4a6589ff031e288201bc92b13fd00d61be80c502ba03b200dc00d1421003e00389b10015003601a858d0036003c006803500be001c65385bd0f7a028c0079473006a017c006819d006e001c6198b990b8e112c51a909506420ab401c80ef02be012c5f64039806e003401a805f03422e6465383b70b8e01ba01bc00f28e6003401a805f1925006ea4e800f801a00d402f8a5c801b001c00d800f000e0034018c0e101f247c4066400d801a288200dd1db001f001c01a800f08be0eec00d85d7006e1dbc01c81e10ba600c201cc0e10186014cafa9499208a0924a2283e0806300dc01a800d001e2f1401880eb177500dea4e801a806305a45e1401b83c2174c53c801b14fa00d4007806514fd006e00680311441003601c8007003600d401c800d055e003c22588cf00be00dc6794039806a0034070800f083a0eeca7b88050ffa233c0f08102801b00d400788cf0019006e0f086cf0035003e01e803928e6003a01cc007007a010c007c1e1001e0a3c01c4043815e03e4669403d8072078402194730079010e01c8cdb008632cc53780e1008a14748f88ccc808b16f401a8007008a334c0cd88eb175901162e28bd70089010e0218a6e808b1ef46224043806a00e40298049175900e601c804328e60abc66e404394de21ac53f4039800e010c53f80390e8a46cc51080fd017d00e65378a7f000e07d45228a7d05da00e2021d47301c2465c66e4039864628ca01ac039006a004400b8ad128e600440038afb01122b8c577894b03362a6201cc4430bae00d4a3980e11b9e0abc3b885050a8a52b201ac11f13fd006e2e88e85022a006a009c00b00220542007c29714f1001e003801303c600e40078035008500e601c8a548087174c63d401b8a26127c1fb84af0b76039c29686288027004c0338007008601140f18ab10035004e03380070086011402e848b008a015c2de874b000e010c2ea810b048a004c0568515285e534432d8f91040e111403b8b5919fa334a03bc00700861714495861f01bd019e00381bb00ce001c01c938b2c65019e02b8045000e010c0f180390ba629bc53e8a7900cb03ac1928a4480af0114003805700ca2ac4003804303c6006e508892b0035015e02280070086078c032805d00ae019c27688010f6e3edc2e98b5880cf001c0f1813680af010c495805680bb491c02e4065800e00e453f8031000d0176508832f14dd015e04a8b4a808b015c022800700861d2c0f180890ba62bba02bc00700860114005801102310116003804303c6003c57d874513fe01f48ea8aee801f001c008800b001e05448a684ac800f01945c88065000e00440228b991532015c5e285bd015a2eec49580db28e62c2202bc00700ca00440228b991532015c5c180ad177624ac584947300b901960328237000e00445608067190616f42148077166a04d406b8287045101de0328237000e004456080671906171ca39807718e60eec037858b022e31e2033c00700ca00440338035015a31ea033c011158208dca3983a118e6233c63d406580ca001c03380af01a20354078c7e505f103560088aef050e00142e8861b03550346003806700ca113c008804501a202bc09d80378b7a0784a3980370ba61a5c64e817f19a503460088a91002251cc0688ae280cf01940038011008a019c2de80f108d607a4227813d01aa0a1c2c58c98827b10bc2de85c71f6e04d43da87bf01ae44f443d858b04060a0407780050356338a078c01115f2239413684ef050e2bbc57388130ba5019e03285bd089e001c008804500ce11ac078813b815a2d62078c5bd03c251cc01b869701e205fc09bc5d319a503c6649831f1949019e0088a9115f251cc18f8ae280cb01942e3800700220114078806704d22bea033c007015e) (q (ReplayFast.packedGroup 6 0xf2c17d401599c6005c6758039016600e446d8bb30b9e11648f4941f030e179407381f302ae14dc00a401799c600e4221803f1766005c02c8ae6802f005c01c40b3802e2b9a02cd5330b2501465d9803900b229d200bc051002d02be05783c5077e02fa057c0770776025203ac7230002338c38d8cb880cf0334abe80de80cb0134009405f82be2a72025c11900a501062fd804a806f466c0c44033a3ee16748d492cb006601cc6bb93ab0e1d00ce0869234800f00cc003810d0b9a4b2c8fb915d0a2900cea0480190066045401e917510f21e1c01b8075016100de19e803c80670a7ca048036801300241e183c10131002604a83cb0181001e003800900a6043402083d30e9600cc02f806502420e1406183d50b8210bc0918125018a037409580b30a5604bc09881f10f7e21ec140406583d20f4c1ea940908ae0e3c184869b061a0ffc13a94190dde481c09d405fa8120f541e9874b0ed2017c0f48065015e51ec80f80e92afa0c8c066405f8e9656d2019c033000f01041ea83d3021a001c8fb9235259604449cf40338066017c22b94a708d9017e02080330aae0f4c03380fb28762ca2019c74b00661b5c3b44033806651cc02f4033808200cc06182ab0079030e02083d5281251f4082812080670e3c019404181a602dc099813708ae3ab4a04924d07fa1004201843708660e6c1ce8253060e09d4061812d027212c409d8041015e03dc0668323194903de1df900b1f82088c08f40af81be0c8c057404184ea1bbc09281230082062c25180f6827701c403380952afa026209cc19506d615d408e412d824604ac096881a826f115ca23413386024d7a032c0710112026403380952ae60192090c4570745047e09a8b2882330024009411781820ee404c41158012014a088c07309d64eaa087c723002244aa085c4211fe902ee05d83270646026a081c10301360c7c06d41098ed2228a081c319064a018207fc31d0632022202cccfb197246a402c8ce28147028400480a281fb046c0a940fb8646017a015c32d08261004015869705ce35c207cc0b10792003a079c0090ee502ee03b8089064a019204ec7230eda00448034037801200da02ac6571e2a0492026c0550176092ca6c9451013a029407985f7048215d42988091067e013405285ff0bee1a1409492dd10aa01ba079c0e301e60fb428340f380aa51442ba80a5013a024405d80e3001217cc1208505028214ac07980fb0e2a152a079c3fd27ed01360e1804c81e3038c7c083828177038c091942f29b2043405d84cd071236b400140bb80aa053c09f857501760482001c003058d03b600181b481d7000c160400980060022074c00318a503960018a9681c3000cae740df80062aca06dc003183d03660018b8a81af000c29240d5800632fa068c00319d9033e0018adc819b000c61640c180062b2a05fc003191d02f60018ca08163000c57a40af80062bc2053c00315e5028e0018a3e8143000c62a409b8006310204cc003154902560018be88113000c5e8408780062dc203ec00317e501de0018bfc80e3000c607406f80063042033c003162101960018c0c80c3000c636405f80062d6a02ec0031779015e0018cf480a7000c67b4051a9520534094859f019e06042ba81d2802b173c9b58e63002900a63a387490051013e31685228097000c194404980062efa01dc03b001d01163288086807750cc01d80450092274c084807102ea05ec095811c8093000c16b40458006002400c8b5d0006573c8c28cf68087029c344403d80062d7201dc003007600f4a198cf6807b00f402185c1286601140018c57094231fc18d8c11014a084402780110af62232022c003077a45d443d88070dfe2efa021c00328662d7201ec0032866328a01dc0032866002201cc00319c900de0018460806b000c660401b8006315a00cc0031945005ea198013800629ea008c0032ad5003e0018cd6801b000c63f400b800607f2003c10d259609ac03086c28007000c00b8013000e006421c800d001e462c41f800b1a95003e00180170022006a006c0030032496c0018017002229fa001c0070006003c01a80af01e6001c007803501f2000c00680370072003c01a80af01e22e4a01cc00f006a02bc0088003000e03e45644037800e003c01a803710d602bc00180f9193500de0078035000e00dc057800301e500d601e8035001a003c0088003000e3294568803b033600e449c8c9c8077000c007803d000e00d4649803b00222b441d88111191500f60078007006a000c06c8ca6806b00dc006800f0022000c6528ad1173200d401c883f12f200ee0568c9c8073003400180070f6e4504469855525c203141268c32806b00d40068003000e003c65380bd186610ac21b801115a216fc2eb8c9d0b0225e40b393b901ae20fca5c8c8b02621edc07781ef245a03143a2916d0a0e47c404d86a30b4a00ec2a54037801a003c0088003192603945684035815a003e0018a5c801b003459c80038006003c2c6857f0079003e001858d001e004c4ff400f8afe000a005c57f0025000e0058007000616fc01b8fb70f6e20fc2ed85c3121202b410240038006002c0068b0901fe00d40068b63001e2d0c22380c0806b000c007800b000e1d1401a85bf006e3edc3dc87b70fde200441f85db0b8600e428f8189073e057c3818043086e) (ReplayFast.packedGroup 6 0x3c008801d009a002a00ec019002210cc007801302320424203845c8037005c00980a9014a0a9c035800f02321a043288769003a00cc006805b016e03e200cc0170032006c153801d801e04643b480b70021006e00e804d0075006600781190ed2006c00c8033802e003c009806b054e02a434080cb0089006600c800f0165007e0078013014a010a00dc04b0033003c323800a802f004c01f9473007e006400f801b0092019401e8033002600dc21785c100a6021c04c957d012a502403e801710e221e489e87870192234c0778ee2802f004c3a98697002e0102029c03f0032007c00d804907b200f401b809100ca009a01bc119006d012601e800d00a6012201bc0710066046402e83d307b20f7c06a80bd006e029a029c00f0632015a024c119011202841ec83df00cd00fe00d800f00ae040ca2880128037007c00c8013007e0124151801b1a82517a00dc00f00ae046400d80a300a60c9466e40538066046400d805d0092007c00989cd000e0f7c05e80d5014e00dc01e804d0aad006e00d8019007e003c02b86992106013600781190ed100fe0378627001e046401f88b50d761a44a4b8052807f003c08c803f2b6a004201fc2b90b46004a00fc013007e0124154801f0042013403482e305c208bc08e801107160cec45b4069801e0464a8c95510d22014e1bf8010809b008401f84e3001e04643b7801300a6003402d804d01f1016e87882f721a9014e010804b801e040c02b4049803201ba020c11900e2003c02b80130d3250fc044403f8026003c01080f30077003c02b90830dce41ba01ac00f002603cc06f4021801e0464a1e401d801e0464aa44019801e04643b4801c802f049c0718f24801f003c0088013002e51cc01e4017806601240078035002e1f0c763803a802f1f94025400f801e5024010803d0032046400980532afa005c00784510026001c1ea808308ce0ff401f8101025201a201fd5e70246065416d4021801e004c003800d007e0bb403783150035003e010800e807f00840079409007e023c009403f80ca008406780210232337405f957d01d600f2010c03f08be046400880212956004a01fc45f0022004c01f806f0082043422b805b0d9e46dc190801a80b700fc0764041807e01bc18d800c807700ec068403f8082012c00880b1007e0034019804908460464009803b01a232a405d8317004202e400d4041802200fc006831f00ad00fe009810d05b2044c02b832500350046008803b00810046008803b815a004a008c1190eda004c02681a100221c8c04e9125007e02947bf94ab011a44a401d867d0cee57ac02d8250807f004c14a803e813b004c08c876d009a015c0088723224a0274374806b22510276008872300ae046437086e7021e464c8404041806604640728199013900ce0198040819701ac34540c9889a3b52055c0ab012d02ee01383bb003101d603590b680031c8c03a8000816702ec02b408b8116412204dc5632651022e7aa80c120ad01de7a880c5208d01ae31586270a0501867a880d31eb1017e06d904c80a303347aa4015802a3d52018c03100a24134057905a80a3034c0619046807f022c030809b062a01da010c0210026006c18b8321001a0b640374021804200ce67d8012804300f407080210026013402985c1004e33f400c4021807a00cc02e801300a200fc071802101b100fe02e803d00a20c6c0434033807a004c071935500a6004c0718f81009a01ac2e980dc8063415c82480b320cd009e4ff8017802e2a648d98ac100662b8c0648017087e2a6200bc03315c602c400b8ab913fe536457c831f01ae2b0200bc03315c6005c1908aa8802f00cc00b8031004e02c2018c03101962b02018c03315c607ec0788aef00622b640cc80e90e4605c40cb83b32002471c5484031807e2a4401889fe807f005c57d803315c6112c1319185227a2b441e7803e802f032c56080b101ee2be402f801681ef00cc1928ae281e346a405840cb80660c5c571403380662b044ff80b10b9a17a42f2876715f249fc00280cb0b9a038c4278f81243d00ce058803313fd035e4ff80d70b9a146436980f081af04344ff408d85221ba404f808d272e035a00ad067002a4122075d40b002501ae3e1913d233e1ffc1384021866a10e47c082b900d64ad422b802105c903a692b8aee81bf03e482240dd81a2012400695950161035e25b80d6811b12dc046401589ae005206dc4d10029034e2678014819b132c00a40c5898a0052061c4c30029030625f8014816712f400a40af8972005204fc4dd002900b63358014802f00b400b404f8cae013a045c0eb01b60c6c0444037826a11340b280370b4e06e201bc3c3006e022c3968226812300f4abe8018804b027c0498024810b13cc15286888107024492540758c0629e202fc5cd28dd01660418014807302bc08b80ce802b00e48d4801480a30f3c16f4017a85a1ab46b887610eb21734042401599c6005c573801516a60164666810b00a1016600a8b5319c6005c57385870072016464c8135084e0f0c02f8bb302ce16b41058a9d07e21ebc67587ed06a24bea02fc01715ce016464c83c3002a2d4c09a8ce30b0e00e454a946900be33aa02cd40900e900fe76195971db9005ea198038802b01d400a8ccd1df24eec09881bb176610d46718ae714ea516c0038c0718f2))) (q (ReplayFast.packedGroup 5 0xd42dd401d8a660022007c009000e01040258124801b00c400e80050a6616ec70e8e2f0186388a001c00d0006126c00880170a2a01b4a4f8047001d003624d804d09360082001c49b0006003401040038052000c02880c1209101460068f550053000c00680c5015e3d42001c009000601ac33b8029003a126c90f8035806a00aa006c0090006024c006402b83ca031c095802a807b005c0018012805f00f40174015808a006400a4035820e00d2027c017003d0086010804e808b0114045404d804601d40174021809a031404f905a802b00540108060809f415c0289066801f003c027405380e60104027d3f50a09012619a8d77162a50da001c0490036002c02780028043005404f805e8007002c00d8049016a000c7a880210d123d6406980148043006c0058049016a000c6838f510036001c0058f55008a034c7ac82190042026c03f400380160014299801b009202d40278d070005013e0138059146501367ac80c31ea5012600e80490a2a002c002804b8b5e00fe0f2803e8093002c002801b009216bc0f2803a80930494091807305e9011603b80af01b63d4a021c073274a4eaa020c0730019007600e8022807f14ac00140198caa006201ec651003100ee295928c80734c8c0f94011802e0042001c81b000500de2ad8002805f00bc0014035a46a000a019d46b0005008e613800280434e7c001401fa4fe000a00ec5e30005006e2cf8002802f173400140138bca000a008c95f00050036001800523ee0034282800f02364eac9cf400f8006141408d9234801b000c2e6800d246a03d490f400d800617340398063243d002e2ce8002801347dc00140078b22000e001800f00ae04643b489188007001c0058003053a0082003c00b00060a7400880348007003c08c87690016195c0078fad009e000c26f800b0cae0044001800f009e475c7d6800900ae03fc003808108625064a08400780260f94003800c8013003c02b8023001243bc37390ec8007004400780130006005c01c80f32089005e001800b0cae003c34183570165000e0018017001e002c32b804f1f5a3aa40594003801e000a00bc3e90023002c32b800f0022006400b825302b500660358680802f007c008800b0cae005c1ea80191ffa025a00cc0110026005c1ea960b1266168407e4017801e015c03281028023002c177800f0cae0044035868100260a7400b92cb2381005e03d80aa8023004c00582ef00a9002e00b800b0022006c00786890042021427a846f2722153a008c00f0036002c316801100324834add80028017006c005800f02321dbc2d9806e8017002c00c800f0232114421982fe8017) (q (ReplayFast.packedGroup 3 0x487a001c00700060042006c001005e0032009c02d1c5d004600080148007006c0294001802e003c0018013000e0002001c0170006004401e8037003a004c007802714de288446d800714f1000e00b81e308b2507c8f481870026000c0e6840301ce00e2001c017001e532c0088027007a00dc53783c908b20074508957d003e297400183cf009240e200ec00f006629fa007c04f007a0074002800f007e0092007c01d000a0024007801703ce04040218518803b003c0928079024e0014015803b0255003e00e802f001e00c200ec00f0062003c01186f10a16008c00e800f0089007608d90c0801f005c002800f003a) (ReplayFast.packedGroup 0 0x4800b0002005c007800514fa003400c80030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37185 : (runProg 6 (evenMask 217) (s37185,get4 s37185 0) p37185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h63 h64 h80 h88 h102 h103 h104 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s37185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z7351,(R u1 Z3 1)⟩,⟨(R Z747 u16 16),(R Z4751 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5372 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),Z6284,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z141,(R Z3980 u8 8),(R (R Z7481 u16 16) u80 80),Z141⟩,⟨(R u24 Z1000 24),Z4905,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1712,(R (R Z5583 u63 63) u127 127),Z1712,Z1712⟩,⟨(R Z2675 u124 124),Z6422,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z4150,(R Z7745 u104 104),(R u103 Z330 103)⟩,⟨Z1187,Z5062,Z1187,Z1187⟩,⟨(R u102 Z1969 102),Z5962,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2942,(R Z6604 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z546,(R (R Z4418 u63 63) u127 127),Z546,Z546⟩,⟨Z1381,Z5220,Z1381,Z1381⟩,⟨Z2249,Z6116,Z2249,Z2249⟩,⟨Z3328,Z6918,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3656,(R (R Z7412 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z883,(R (R (R Z4783 u8 8) u63 63) u127 127),Z883,Z883⟩,⟨(R u29 Z1503 29),Z5427,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2530 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z180,(R Z4030 u8 8),Z7515,Z180⟩,⟨Z1029,Z4942,Z1029,Z1029⟩,⟨Z1789,Z5645,Z1789,Z1789⟩,⟨Z2764,(R Z6502 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4213,(R Z7806 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1212 24),Z5092,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R (R Z2054 u8 8) u38 38) u39 39),(R Z6000 u104 104),(R (R (R Z2054 u8 8) u38 38) u39 39),(R (R (R Z2054 u8 8) u38 38) u39 39)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6648,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z565,Z4474,Z565,Z565⟩,⟨Z1411,Z5254,Z1411,Z1411⟩,⟨(R u106 Z2283 106),Z6158,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3388,(R (R Z7075 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R (R Z7439 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z933,(R Z4809 u8 8),Z933,Z933⟩,⟨(R u93 Z1535 93),Z5459,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2577 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4066,Z7546,(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),(R (R Z4978 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1823,(R (R Z5701 u63 63) u127 127),Z1823,Z1823⟩,⟨(R Z2809 u63 63),Z6536,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4294,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1307,Z5136,Z1307,Z1307⟩,⟨(R u106 Z2177 106),Z6038,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6708 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z594,Z4547,Z594,Z594⟩,⟨(R u60 Z1428 60),Z5308,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2339 45),Z6196,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3460,(R (R Z7191 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R (R Z7459 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z983,(R Z4839 u8 8),Z983,Z983⟩,⟨(R (R Z1629 u16 16) u64 64),Z5521,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2616 113),Z6384,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4108,(R Z7689 u104 104),(R u102 Z288 102)⟩,⟨Z1139,Z5010,Z1139,Z1139⟩,⟨Z1844,Z5777,Z1844,Z1844⟩,⟨(R u24 Z2850 24),(R Z6570 u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z513,Z4352,Z513,Z513⟩,⟨Z1348,(R (R Z5189 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2217,Z6076,Z2217,Z2217⟩,⟨Z3304,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3304,Z3304⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4708 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1460,Z5336,Z1460,Z1460⟩,⟨(R (R Z2461 u16 16) u64 64),Z6242,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3506,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R (R Z7398 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z772 u80 80),(R Z4756 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1491 93),Z5404,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2517 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z164 u8 8),(R Z3988 u8 8),(R (R Z7486 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z1004,Z4910,Z1004,Z1004⟩,⟨(R Z1736 u42 42),Z5594,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2679 u124 124),Z6432,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z334,Z4176,Z7750,Z334⟩,⟨(R Z1195 u88 88),(R (R Z5072 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R Z5972 u16 16) u80 80),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2979,(R Z6614 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z551,Z4428,Z551,Z551⟩,⟨Z1390,Z5229,Z1390,Z1390⟩,⟨(R u60 Z2259 60),Z6132,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3339,(R (R Z6941 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R (R Z7416 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z906,(R Z4789 u8 8),Z906,Z906⟩,⟨(R u29 Z1507 29),Z5433,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2550 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z186,(R Z4042 u8 8),Z7522,Z186⟩,⟨(R Z1036 u88 88),(R (R Z4951 u63 63) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z1798 103),Z5653,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u102 Z2772 102),Z6510,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u1 Z408 1),Z4238,(R Z7842 u64 64),(R u1 Z408 1)⟩,⟨(R u24 Z1223 24),(R (R Z5101 u63 63) u127 127),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6012,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R Z3051 u127 127),Z6662,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z573,Z4498,Z573,Z573⟩,⟨Z1415,Z5264,Z1415,Z1415⟩,⟨(R u45 Z2298 45),(R Z6166 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3417,Z7082,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z66 65)⟩,⟨Z957,(R Z4814 u8 8),Z957,Z957⟩,⟨(R u29 Z1555 29),Z5469,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2588 49),Z6350,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z264,Z4073,Z7552,Z264⟩,⟨Z1101,Z4985,Z1101,Z1101⟩,⟨Z1827,Z5711,Z1827,Z1827⟩,⟨Z2817,Z6544,Z2817,Z2817⟩⟩,⟨⟨Z496,Z4313,Z496,Z496⟩,⟨Z1323,Z5146,Z1323,Z1323⟩,⟨(R (R u106 Z2184 106) u110 110),Z6048,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6770,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z605,(R (R Z4551 u63 63) u127 127),Z605,Z605⟩,⟨(R u60 Z1432 60),Z5314,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2395 45),Z6208,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3467,(R (R Z7197 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z103 1)⟩,⟨Z988,(R Z4849 u8 8),Z988,Z988⟩,⟨(R Z1654 u88 88),Z5532,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u60 Z2633 60),Z6392,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4119 u63 63) u127 127),(R Z7706 u104 104),(R u102 Z292 102)⟩,⟨(R Z1144 u88 88),Z5042,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1852,(R (R Z5785 u63 63) u127 127),Z1852,Z1852⟩,⟨(R u24 Z2859 24),Z6578,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z522,Z4362,Z522,Z522⟩,⟨Z1354,Z5196,Z1354,Z1354⟩,⟨Z2225,Z6086,Z2225,Z2225⟩,⟨(R (R Z3311 u124 124) u127 127),Z6809,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z671,(R (R Z4719 u63 63) u127 127),Z671,Z671⟩,⟨(R Z1465 u124 124),Z5347,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),Z6254,(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,⟨Z3547,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4767 u8 8) u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),(R (R Z5411 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,(R (R Z6307 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z172,(R Z3994 u8 8),Z7491,Z172⟩,⟨(R u24 Z1008 24),(R (R Z4920 u63 63) u127 127),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u106 Z1752 106),Z5606,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2714 113),Z6440,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4187 u63 63) u127 127),(R (R Z7775 u64 64) u104 104),(R u103 Z342 103)⟩,⟨(R Z1199 u88 88),Z5083,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2023 103),Z5980,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u106 Z2991 106),(R Z6624 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z557,Z4454,Z557,Z557⟩,⟨Z1395,(R (R Z5234 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u106 Z2269 106),(R Z6140 u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3357,Z6952,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R (R Z7420 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z922,(R Z4797 u8 8),Z922,Z922⟩,⟨(R u93 Z1527 93),Z5441,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2554 113),(R (R Z6327 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z190,(R (R (R Z4047 u8 8) u63 63) u127 127),Z7529,Z190⟩,⟨(R Z1040 u88 88),Z4956,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z1809 103),Z5661,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u102 Z2776 102),Z6520,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z459,(R (R Z4251 u63 63) u127 127),Z459,Z459⟩,⟨Z1254,Z5111,Z1254,Z1254⟩,⟨(R u109 Z2128 109),Z6020,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3061 60),Z6676,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z580,(R (R Z4512 u63 63) u127 127),Z580,Z580⟩,⟨Z1419,Z5273,Z1419,Z1419⟩,⟨(R u109 Z2318 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3434,Z7088,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R (R Z7449 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z962,(R Z4822 u8 8),Z962,Z962⟩,⟨(R u93 Z1580 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2602 113),Z6362,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,Z4080,Z7582,Z276⟩,⟨(R u24 Z1108 24),(R (R Z4990 u63 63) u127 127),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1831,Z5741,Z1831,Z1831⟩,⟨(R u103 Z2829 103),Z6554,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u106 Z500 106),Z4318,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1330,Z5155,Z1330,Z1330⟩,⟨Z2189,Z6060,Z2189,Z2189⟩,⟨(R Z3181 u64 64),(R (R Z6783 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4587 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1442,Z5322,Z1442,Z1442⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6218,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3493,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R (R Z7468 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z992,(R Z4862 u8 8),Z992,Z992⟩,⟨(R (R Z1658 u80 80) u88 88),Z5540,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u60 Z2648 60),Z6406,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z314,Z4126,(R Z7729 u64 64),Z314⟩,⟨Z1148,Z5047,Z1148,Z1148⟩,⟨Z1859,(R (R Z5859 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2877,Z6588,Z2877,Z2877⟩⟩,⟨⟨Z531,(R (R Z4368 u63 63) u127 127),Z531,Z531⟩,⟨Z1358,Z5203,Z1358,Z1358⟩,⟨Z2237,Z6094,Z2237,Z2237⟩,⟨(R (R Z3315 u124 124) u127 127),Z6839,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z696,(R Z4733 u8 8),Z696,Z696⟩,⟨(R u29 Z1473 29),Z5357,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2497 49),(R Z6262 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3572,Z7311,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R (R Z7407 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4771 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1499 93),Z5420,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),(R (R Z6311 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z176,(R Z4002 u8 8),Z7498,Z176⟩,⟨Z1019,(R (R Z4936 u63 63) u127 127),Z1019,Z1019⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5616 u63 63) u127 127),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2749,(R Z6448 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z347,Z4198,(R Z7798 u104 104),Z347⟩,⟨(R u24 Z1205 24),Z5088,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5992,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u60 Z3007 60),Z6636,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z561,(R (R Z4467 u63 63) u127 127),Z561,Z561⟩,⟨Z1407,(R (R Z5246 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2275,Z6148,Z2275,Z2275⟩,⟨Z3375,(R (R Z7053 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R (R Z7435 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z927,(R Z4801 u8 8),Z927,Z927⟩,⟨(R u93 Z1531 93),Z5452,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2558 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z4054,Z7534,Z194⟩,⟨(R u93 Z1070 93),(R (R Z4965 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,(R (R Z5671 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u102 Z2780 102),Z6528,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z476,Z4256,Z476,Z476⟩,⟨(R u93 Z1287 93),(R (R Z5126 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2170 106),(R Z6028 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3068 60),Z6694,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4538,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1424,Z5301,Z1424,Z1424⟩,⟨(R u109 Z2324 109),Z6184,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,Z7093,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R (R Z7454 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z970,(R Z4834 u8 8),Z970,Z970⟩,⟨(R u93 Z1591 93),Z5504,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2612 113),Z6374,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z284,Z4099,(R Z7605 u104 104),Z284⟩,⟨Z1127,(R (R Z5001 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1835,Z5748,Z1835,Z1835⟩,⟨Z2841,Z6562,Z2841,Z2841⟩⟩,⟨⟨(R u106 Z504 106),Z4326,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1344,(R (R Z5182 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2209,Z6068,Z2209,Z2209⟩,⟨(R Z3205 u110 110),(R (R Z6787 u16 16) u80 80),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4691 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1450,Z5328,Z1450,Z1450⟩,⟨Z2446,(R (R Z6234 u16 16) u80 80),Z2446,Z2446⟩,⟨Z3500,(R (R Z7293 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨(R u24 Z996 24),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5550 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,Z6414,Z2664,Z2664⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4138,Z7735,(R (R Z323 u8 8) u39 39)⟩,⟨(R u24 Z1158 24),(R (R Z5053 u63 63) u127 127),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1866 u104 104),(R (R Z5871 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6596,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z542,Z4382,Z542,Z542⟩,⟨Z1369,Z5208,Z1369,Z1369⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨Z3319,Z6849,Z3319,Z3319⟩⟩,⟨⟨(R Z722 u110 110),(R Z4741 u8 8),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1483 29),(R (R Z5362 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2509 113),Z6272,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3593,Z7318,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z7356,(R u1 Z4 1)⟩,⟨(R Z748 u16 16),(R Z4752 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1488 93),Z5376,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),Z6288,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z161,(R Z3982 u8 8),(R (R (R Z7482 u16 16) u64 64) u80 80),Z161⟩,⟨(R u24 Z1001 24),Z4906,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5586 u63 63) u127 127),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R Z2676 u124 124),Z6424,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z331,Z4168,(R (R Z7747 u64 64) u104 104),Z331⟩,⟨Z1191,Z5067,Z1191,Z1191⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z5964,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨Z2946,(R Z6606 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z547,(R (R Z4419 u63 63) u127 127),Z547,Z547⟩,⟨Z1383,(R (R Z5221 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u60 Z2250 60),Z6118,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3331,(R (R Z6932 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R (R Z7413 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z894,(R Z4784 u8 8),Z894,Z894⟩,⟨(R u29 Z1504 29),Z5429,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z181,(R Z4033 u8 8),Z7516,Z181⟩,⟨Z1030,Z4946,Z1030,Z1030⟩,⟨(R Z1791 u39 39),(R (R Z5646 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u102 Z2768 102),(R Z6504 u104 104),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4214,(R (R Z7807 u64 64) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1214 24),Z5096,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6004,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6656,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z567,Z4476,Z567,Z567⟩,⟨Z1412,(R (R Z5257 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2286,Z6160,Z2286,Z2286⟩,⟨Z3390,(R (R Z7077 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R (R Z7442 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z934,(R Z4811 u8 8),Z934,Z934⟩,⟨(R u93 Z1536 93),Z5462,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2578 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z244 u101 101),Z4070,Z7548,(R Z244 u101 101)⟩,⟨Z1091,Z4979,Z1091,Z1091⟩,⟨Z1824,Z5703,Z1824,Z1824⟩,⟨(R Z2810 u39 39),(R Z6538 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z491,Z4298,Z491,Z491⟩,⟨Z1317,(R (R Z5137 u63 63) u127 127),Z1317,Z1317⟩,⟨(R u106 Z2178 106),(R (R Z6042 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6712 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z599,Z4548,Z599,Z599⟩,⟨(R u60 Z1429 60),(R (R Z5309 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2382,Z6200,Z2382,Z2382⟩,⟨Z3462,(R (R Z7192 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨Z984,(R Z4845 u8 8),Z984,Z984⟩,⟨Z1639,Z5522,Z1639,Z1639⟩,⟨(R u113 Z2617 113),Z6386,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4114,Z7690,(R u102 Z289 102)⟩,⟨Z1140,(R (R Z5011 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1846,(R (R Z5778 u63 63) u127 127),Z1846,Z1846⟩,⟨Z2852,(R Z6572 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z516,Z4353,Z516,Z516⟩,⟨Z1349,(R (R Z5192 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2220,Z6078,Z2220,Z2220⟩,⟨Z3305,Z6799,Z3305,Z3305⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4714,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1462 u124 124),(R (R Z5339 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2467,Z6244,Z2467,Z2467⟩,⟨Z3531,(R (R Z7300 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R (R Z7400 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z773 u80 80),(R Z4757 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5407 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2518 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z165,(R Z3990 u8 8),(R (R (R Z7487 u16 16) u64 64) u80 80),Z165⟩,⟨Z1005,Z4915,Z1005,Z1005⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5597 u63 63) u127 127),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2680 u124 124),Z6434,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u103 Z335 103),Z4182,(R Z7753 u64 64),(R u103 Z335 103)⟩,⟨(R Z1196 u88 88),Z5073,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5974,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u106 Z2982 106),(R Z6616 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z554,Z4430,Z554,Z554⟩,⟨Z1391,Z5230,Z1391,Z1391⟩,⟨Z2260,Z6134,Z2260,Z2260⟩,⟨Z3351,(R (R Z6943 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3718,(R (R Z7417 u16 16) u80 80),Z35⟩,⟨Z907,(R Z4793 u8 8),Z907,Z907⟩,⟨(R u29 Z1508 29),Z5437,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2551 113),(R (R Z6323 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z187,(R Z4044 u8 8),Z7524,Z187⟩,⟨(R Z1037 u88 88),Z4952,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1799,Z5657,Z1799,Z1799⟩,⟨Z2773,Z6512,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z434 65),Z4246,(R Z7851 u64 64),(R u65 Z434 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5103,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6014,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3054 60),Z6664,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z574,Z4506,Z574,Z574⟩,⟨Z1416,Z5266,Z1416,Z1416⟩,⟨(R u45 Z2300 45),Z6170,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3422,Z7084,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R (R Z7446 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z958,(R Z4815 u8 8),Z958,Z958⟩,⟨(R u29 Z1556 29),(R (R Z5472 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2589 49),Z6352,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4074,Z7554,(R (R Z270 u8 8) u38 38)⟩,⟨Z1105,Z4986,Z1105,Z1105⟩,⟨Z1828,Z5715,Z1828,Z1828⟩,⟨(R u103 Z2819 103),Z6546,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z497,Z4314,Z497,Z497⟩,⟨Z1327,(R (R Z5147 u63 63) u127 127),Z1327,Z1327⟩,⟨(R (R u106 Z2185 106) u110 110),Z6050,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3158,(R (R Z6779 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z606,Z4567,Z606,Z606⟩,⟨(R u60 Z1433 60),Z5315,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2409 109),Z6210,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3488,(R (R Z7198 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z104 1)⟩,⟨Z989,(R Z4855 u8 8),Z989,Z989⟩,⟨(R Z1655 u80 80),Z5536,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u60 Z2645 60),Z6394,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4120 u63 63) u127 127),(R Z7710 u104 104),(R u102 Z293 102)⟩,⟨(R Z1145 u88 88),Z5043,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1853,(R (R Z5788 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2867,Z6580,Z2867,Z2867⟩⟩,⟨⟨Z524,(R (R Z4365 u63 63) u127 127),Z524,Z524⟩,⟨Z1355,Z5197,Z1355,Z1355⟩,⟨Z2234,Z6088,Z2234,Z2234⟩,⟨(R (R Z3312 u124 124) u127 127),Z6811,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4730 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1468 29),Z5348,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),Z6256,(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,⟨Z3563,Z7307,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R (R Z7404 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4768 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),Z5413,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z173,(R Z3996 u8 8),Z7492,Z173⟩,⟨Z1009,Z4926,Z1009,Z1009⟩,⟨(R u106 Z1753 106),(R (R Z5607 u63 63) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2720 113),Z6442,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4188 u63 63) u127 127),Z7776,(R u103 Z344 103)⟩,⟨Z1200,Z5084,Z1200,Z1200⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z5986,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R u106 Z2992 106),(R (R Z6628 u64 64) u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z558,Z4462,Z558,Z558⟩,⟨Z1396,Z5241,Z1396,Z1396⟩,⟨(R u106 Z2270 106),Z6142,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3359,Z6953,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R (R Z7421 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z923,(R (R (R Z4798 u8 8) u63 63) u127 127),Z923,Z923⟩,⟨(R u93 Z1528 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2555 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z191,(R (R (R Z4048 u8 8) u63 63) u127 127),(R Z7530 u64 64),Z191⟩,⟨(R Z1041 u88 88),Z4961,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z1810 103),(R (R Z5662 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u102 Z2777 102),Z6522,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z465,(R (R Z4252 u63 63) u127 127),Z465,Z465⟩,⟨(R u29 Z1255 29),Z5113,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2164 106),Z6022,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3062 60),Z6680,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z581,Z4529,Z581,Z581⟩,⟨(R u60 Z1420 60),(R (R Z5276 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2320 109),Z6178,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3439,Z7089,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R (R Z7451 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z967,(R Z4824 u8 8),Z967,Z967⟩,⟨(R u93 Z1581 93),Z5499,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2603 113),Z6364,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4082,Z7586,(R u102 Z277 102)⟩,⟨(R u24 Z1111 24),Z4991,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1832,(R (R Z5742 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u103 Z2832 103),Z6556,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u106 Z501 106),Z4321,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1335,(R (R Z5156 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2197,Z6062,Z2197,Z2197⟩,⟨(R Z3182 u64 64),(R (R Z6784 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4588 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1444,Z5323,Z1444,Z1444⟩,⟨(R u109 Z2421 109),Z6220,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3495,Z7206,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R (R Z7469 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z993,(R Z4864 u8 8),Z993,Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5541 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2651,Z6408,Z2651,Z2651⟩⟩,⟨⟨Z317,Z4130,(R Z7732 u64 64),Z317⟩,⟨(R u24 Z1151 24),Z5049,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1860,(R (R Z5862 u63 63) u127 127),Z1860,Z1860⟩,⟨(R (R Z2889 u88 88) u104 104),Z6590,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z536,Z4370,Z536,Z536⟩,⟨Z1359,Z5204,Z1359,Z1359⟩,⟨Z2238,Z6096,Z2238,Z2238⟩,⟨(R Z3316 u124 124),(R Z6840 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z4735 u8 8),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1475 29),Z5358,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2506 113),Z6266,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,Z7313,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R (R Z7408 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4773 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,Z5421,Z1500,Z1500⟩,⟨(R u49 Z2527 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z177,(R Z4005 u8 8),Z7499,Z177⟩,⟨Z1023,Z4937,Z1023,Z1023⟩,⟨Z1765,Z5641,Z1765,Z1765⟩,⟨(R Z2757 u38 38),Z6494,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z380,Z4206,(R Z7799 u104 104),Z380⟩,⟨(R u24 Z1206 24),Z5089,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5994,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u60 Z3009 60),Z6638,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z562,Z4469,Z562,Z562⟩,⟨Z1408,Z5247,Z1408,Z1408⟩,⟨Z2277,Z6152,Z2277,Z2277⟩,⟨Z3382,Z7054,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u1 Z43 1)⟩,⟨Z930,(R Z4802 u8 8),Z930,Z930⟩,⟨(R u93 Z1532 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2574,(R (R Z6336 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z195 1),Z4055,Z7536,(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z4967,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1820,Z5693,Z1820,Z1820⟩,⟨Z2782,(R Z6530 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R Z483 u42 42),Z4258,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1292 93),Z5127,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2171 106),Z6030,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3072 60),Z6696,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z589,Z4540,Z589,Z589⟩,⟨Z1425,(R (R Z5302 u63 63) u127 127),Z1425,Z1425⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),Z6190,(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩,⟨Z3455,Z7182,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3821,(R (R Z7455 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z979,(R Z4836 u8 8),Z979,Z979⟩,⟨(R u93 Z1593 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2613 113),Z6376,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,Z4100,Z7612,Z285⟩,⟨Z1128,Z5002,Z1128,Z1128⟩,⟨Z1836,(R (R Z5749 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u24 Z2844 24),Z6564,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u106 Z505 106),Z4330,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1345,Z5183,Z1345,Z1345⟩,⟨Z2210,(R Z6070 u104 104),Z2210,Z2210⟩,⟨(R Z3207 u110 110),(R (R Z6789 u16 16) u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4692 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1451,Z5329,Z1451,Z1451⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6235 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3501,(R (R Z7294 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R (R Z7477 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z997,(R (R (R Z4897 u8 8) u63 63) u127 127),Z997,Z997⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5576 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2666,Z6416,Z2666,Z2666⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4143,(R Z7740 u64 64),(R (R Z325 u8 8) u39 39)⟩,⟨Z1160,(R (R Z5056 u63 63) u127 127),Z1160,Z1160⟩,⟨(R Z1867 u104 104),Z5954,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2921 113),(R Z6598 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z543,Z4402,Z543,Z543⟩,⟨Z1370,Z5211,Z1370,Z1370⟩,⟨Z2242,(R (R Z6110 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3320,(R Z6856 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z724,(R Z4745 u8 8),Z724,Z724⟩,⟨(R u93 Z1484 93),Z5363,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z6276,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3595,Z7321,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,Z7383,(R u1 Z8 1)⟩,⟨Z750,(R Z4754 u8 8),Z750,Z750⟩,⟨(R u93 Z1489 93),Z5378,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),(R Z6292 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z162 u8 8),(R Z3983 u8 8),(R (R Z7484 u16 16) u80 80),(R Z162 u8 8)⟩,⟨(R u24 Z1002 24),Z4908,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5587,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2677,Z6426,Z2677,Z2677⟩⟩,⟨⟨Z332,Z4170,Z7748,Z332⟩,⟨Z1192,Z5069,Z1192,Z1192⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z5968,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨(R u60 Z2959 60),(R Z6608 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z548,Z4422,Z548,Z548⟩,⟨Z1388,Z5223,Z1388,Z1388⟩,⟨Z2251,Z6128,Z2251,Z2251⟩,⟨Z3333,(R (R Z6933 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R (R Z7414 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z904,(R Z4785 u8 8),Z904,Z904⟩,⟨(R u29 Z1505 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z184,(R Z4034 u8 8),Z7519,Z184⟩,⟨Z1031,Z4947,Z1031,Z1031⟩,⟨(R u103 Z1796 103),(R (R Z5649 u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u102 Z2770 102),Z6506,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4215,(R (R Z7817 u64 64) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1216 24),Z5098,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R Z2056 u8 8) u38 38),Z6006,(R (R Z2056 u8 8) u38 38),(R (R Z2056 u8 8) u38 38)⟩,⟨(R Z3049 u124 124),Z6658,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z568,Z4491,Z568,Z568⟩,⟨Z1413,Z5258,Z1413,Z1413⟩,⟨(R Z2293 u124 124),Z6162,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3412,(R (R Z7080 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z936,(R (R (R Z4812 u8 8) u63 63) u127 127),Z936,Z936⟩,⟨Z1553,(R (R Z5463 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u49 Z2579 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z4071,Z7549,Z247⟩,⟨Z1095,Z4980,Z1095,Z1095⟩,⟨Z1825,(R (R Z5704 u63 63) u127 127),Z1825,Z1825⟩,⟨(R (R Z2812 u39 39) u63 63),(R Z6540 u104 104),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4306,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1321,Z5138,Z1321,Z1321⟩,⟨(R u106 Z2182 106),(R (R Z6044 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6749 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z600,(R (R Z4549 u63 63) u127 127),Z600,Z600⟩,⟨Z1430,(R (R Z5312 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u45 Z2383 45),(R Z6202 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z101 1)⟩,⟨Z985,(R Z4847 u8 8),Z985,Z985⟩,⟨Z1645,Z5526,Z1645,Z1645⟩,⟨Z2626,Z6388,Z2626,Z2626⟩⟩,⟨⟨Z290,(R (R Z4117 u63 63) u127 127),(R Z7697 u104 104),Z290⟩,⟨(R Z1142 u88 88),Z5015,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1847,(R (R Z5782 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u24 Z2853 24),Z6574,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z518,Z4354,Z518,Z518⟩,⟨Z1352,Z5193,Z1352,Z1352⟩,⟨Z2223,Z6080,Z2223,Z2223⟩,⟨Z3306,Z6803,Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4716,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1463 u124 124),Z5341,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),Z6251,(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,⟨Z3545,(R (R Z7301 u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R (R Z7401 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R Z4764 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1493 93),Z5408,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2519 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z166 u8 8),(R Z3991 u8 8),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z166 u8 8)⟩,⟨(R u24 Z1006 24),Z4917,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5598,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u49 Z2682 49),Z6436,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4184,(R Z7769 u104 104),(R u103 Z336 103)⟩,⟨(R Z1197 u88 88),Z5076,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2021 103),Z5976,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u106 Z2989 106),(R Z6618 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z555,Z4447,Z555,Z555⟩,⟨Z1393,Z5231,Z1393,Z1393⟩,⟨(R u60 Z2261 60),Z6136,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3352,(R (R Z6944 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R (R Z7418 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z920,(R Z4794 u8 8),Z920,Z920⟩,⟨(R u29 Z1509 29),Z5438,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2552 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z188,(R (R (R Z4045 u8 8) u63 63) u127 127),Z7526,Z188⟩,⟨(R Z1038 u88 88),Z4953,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1800,Z5658,Z1800,Z1800⟩,⟨(R u102 Z2774 102),Z6516,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u65 Z447 65),Z4247,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5104,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3055 60),Z6668,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z575,(R (R Z4510 u63 63) u127 127),Z575,Z575⟩,⟨(R u60 Z1417 60),(R (R Z5267 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2304 45),Z6172,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3427,Z7085,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R (R Z7447 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z959,(R Z4816 u8 8),Z959,Z959⟩,⟨(R u29 Z1565 29),Z5495,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2590 49),Z6358,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z272 u38 38),Z4077,(R Z7565 u64 64),(R Z272 u38 38)⟩,⟨(R u24 Z1106 24),Z4987,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1829,(R (R Z5716 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2820,Z6548,Z2820,Z2820⟩⟩,⟨⟨(R u106 Z498 106),Z4316,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1328,Z5151,Z1328,Z1328⟩,⟨(R (R u106 Z2187 106) u110 110),Z6052,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3179 u64 64),(R (R Z6780 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z607,Z4574,Z607,Z607⟩,⟨Z1440,Z5316,Z1440,Z1440⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6212,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3489,(R (R Z7199 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z115 65)⟩,⟨(R u24 Z990 24),(R Z4857 u8 8),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5537,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u60 Z2646 60),Z6396,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z294,Z4123,(R (R Z7711 u64 64) u104 104),Z294⟩,⟨Z1146,Z5045,Z1146,Z1146⟩,⟨Z1854,(R (R Z5856 u63 63) u127 127),Z1854,Z1854⟩,⟨Z2868,Z6584,Z2868,Z2868⟩⟩,⟨⟨Z525,(R (R Z4366 u63 63) u127 127),Z525,Z525⟩,⟨Z1356,Z5198,Z1356,Z1356⟩,⟨Z2235,Z6090,Z2235,Z2235⟩,⟨(R (R Z3313 u124 124) u127 127),Z6812,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4731 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1471 29),(R (R Z5351 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2490 49),Z6258,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3564,Z7309,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R (R Z7405 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4769 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1497 93),(R (R Z5414 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z174,(R Z3998 u8 8),Z7494,Z174⟩,⟨Z1017,Z4927,Z1017,Z1017⟩,⟨Z1754,Z5611,Z1754,Z1754⟩,⟨(R Z2731 u101 101),Z6444,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u103 Z345 103),Z4190,(R Z7781 u64 64),(R u103 Z345 103)⟩,⟨(R u24 Z1202 24),Z5086,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5988,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R Z2994 u124 124),Z6630,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z559,(R (R Z4465 u63 63) u127 127),Z559,Z559⟩,⟨Z1400,Z5243,Z1400,Z1400⟩,⟨(R u106 Z2272 106),Z6144,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3372,Z6956,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨Z924,(R Z4799 u8 8),Z924,Z924⟩,⟨(R u93 Z1529 93),Z5443,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2556 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z192,Z4050,Z7532,Z192⟩,⟨Z1042,Z4962,Z1042,Z1042⟩,⟨Z1815,Z5666,Z1815,Z1815⟩,⟨Z2778,Z6524,Z2778,Z2778⟩⟩,⟨⟨Z471,Z4253,Z471,Z471⟩,⟨(R u93 Z1281 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2165 106),Z6024,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z3066 60),Z6690,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z585,Z4530,Z585,Z585⟩,⟨(R u60 Z1422 60),Z5298,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2321 109),Z6180,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3451,Z7091,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z87,Z3813,(R (R (R Z7452 u16 16) u64 64) u80 80),Z87⟩,⟨Z968,(R (R (R Z4825 u8 8) u63 63) u127 127),Z968,Z968⟩,⟨(R u93 Z1582 93),Z5501,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2604 113),Z6366,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,Z4083,(R Z7587 u64 64),Z281⟩,⟨Z1114,Z4997,Z1114,Z1114⟩,⟨Z1833,Z5743,Z1833,Z1833⟩,⟨(R Z2835 u127 127),Z6558,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z502,Z4322,Z502,Z502⟩,⟨Z1336,Z5179,Z1336,Z1336⟩,⟨Z2198,Z6064,Z2198,Z2198⟩,⟨Z3183,(R (R (R Z6785 u16 16) u80 80) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R Z614 u80 80),Z4674,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1445,Z5325,Z1445,Z1445⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6224,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3496,Z7208,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R (R Z7470 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u24 Z994 24),(R (R (R Z4867 u8 8) u63 63) u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5545,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2660,Z6410,Z2660,Z2660⟩⟩,⟨⟨(R Z321 u8 8),Z4132,(R Z7733 u104 104),(R Z321 u8 8)⟩,⟨(R u24 Z1154 24),(R (R Z5050 u63 63) u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1864,(R (R Z5865 u63 63) u127 127),Z1864,Z1864⟩,⟨(R (R Z2890 u88 88) u104 104),Z6592,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z539,Z4374,Z539,Z539⟩,⟨Z1360,Z5206,Z1360,Z1360⟩,⟨Z2239,(R Z6098 u64 64),Z2239,Z2239⟩,⟨Z3317,Z6841,Z3317,Z3317⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z4737 u8 8),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1476 29),Z5359,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2507 113),Z6268,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,Z7314,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R (R Z7409 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4774 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),Z5425,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2528 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z178,(R Z4006 u8 8),(R Z7500 u64 64),Z178⟩,⟨Z1024,Z4939,Z1024,Z1024⟩,⟨(R Z1787 u39 39),(R (R Z5642 u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2762,Z6496,Z2762,Z2762⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4210,(R Z7801 u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1208 24),Z5090,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2047,Z5996,Z2047,Z2047⟩,⟨Z3041,Z6640,Z3041,Z3041⟩⟩,⟨⟨Z563,Z4470,Z563,Z563⟩,⟨Z1409,Z5248,Z1409,Z1409⟩,⟨(R u106 Z2279 106),Z6154,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3384,(R (R Z7068 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R (R Z7437 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z931,(R Z4803 u8 8),Z931,Z931⟩,⟨(R u93 Z1533 93),Z5454,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2575,(R (R Z6338 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z4058,Z7537,(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z4968,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,(R (R Z5697 u63 63) u127 127),Z1821,Z1821⟩,⟨Z2787,(R Z6532 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z486,Z4262,Z486,Z486⟩,⟨(R u93 Z1293 93),Z5128,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2172 106),Z6034,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6698 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4545,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1426 60),Z5305,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2332 45),Z6192,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3456,(R (R Z7188 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R (R Z7456 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z980,(R (R (R Z4837 u8 8) u63 63) u127 127),Z980,Z980⟩,⟨(R Z1604 u127 127),(R (R Z5508 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2614 113),Z6378,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4102,Z7616,(R u102 Z286 102)⟩,⟨Z1131,Z5007,Z1131,Z1131⟩,⟨Z1837,(R (R Z5752 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2846,(R Z6566 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z506,Z4345,Z506,Z506⟩,⟨Z1346,(R (R Z5186 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2211,(R Z6072 u104 104),Z2211,Z2211⟩,⟨(R Z3208 u110 110),(R (R Z6790 u16 16) u80 80),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4702,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1453,Z5330,Z1453,Z1453⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6236 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3503,(R (R Z7296 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z998,(R (R (R Z4900 u8 8) u63 63) u127 127),Z998,Z998⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5577,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2667,(R Z6418 u104 104),Z2667,Z2667⟩⟩,⟨⟨Z328,Z4146,(R Z7741 u104 104),Z328⟩,⟨Z1167,Z5058,Z1167,Z1167⟩,⟨(R Z1869 u104 104),Z5956,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2927 113),(R Z6600 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z544,Z4406,Z544,Z544⟩,⟨Z1375,Z5216,Z1375,Z1375⟩,⟨Z2247,(R (R Z6112 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3321,Z6863,Z3321,Z3321⟩⟩,⟨⟨(R Z745 u16 16),(R Z4747 u8 8),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),Z5368,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),Z6278,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,Z7323,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R Z7397 u64 64),(R u1 Z9 1)⟩,⟨(R Z771 u80 80),(R Z4755 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5381 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z163 u8 8),(R Z3986 u8 8),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z163 u8 8)⟩,⟨Z1003,Z4909,Z1003,Z1003⟩,⟨(R Z1735 u38 38),Z5588,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2678 u124 124),Z6428,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u103 Z333 103),Z4174,Z7749,(R u103 Z333 103)⟩,⟨Z1193,Z5071,Z1193,Z1193⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R Z5970 u16 16) u80 80),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨(R u106 Z2978 106),(R Z6612 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z550,Z4426,Z550,Z550⟩,⟨Z1389,Z5224,Z1389,Z1389⟩,⟨(R u60 Z2252 60),Z6130,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3337,(R (R Z6939 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z32 65)⟩,⟨Z905,(R Z4788 u8 8),Z905,Z905⟩,⟨(R u29 Z1506 29),Z5432,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2549 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z185,(R Z4036 u8 8),Z7520,Z185⟩,⟨Z1035,Z4948,Z1035,Z1035⟩,⟨(R u103 Z1797 103),(R (R Z5652 u63 63) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2771,Z6508,Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4234,(R Z7822 u64 64),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1219 24),Z5100,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6008,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6660,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z569,Z4494,Z569,Z569⟩,⟨Z1414,Z5262,Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z6164,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3413,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R (R Z7444 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z941,(R Z4813 u8 8),Z941,Z941⟩,⟨(R u29 Z1554 29),Z5467,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2587 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z255,Z4072,Z7550,Z255⟩,⟨(R u24 Z1096 24),Z4981,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1826,(R (R Z5707 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u103 Z2816 103),Z6542,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4310 u63 63) u127 127),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1322,Z5142,Z1322,Z1322⟩,⟨(R (R u106 Z2183 106) u110 110),Z6046,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6766,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z601,(R (R Z4550 u63 63) u127 127),Z601,Z601⟩,⟨(R u60 Z1431 60),Z5313,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2386 45),Z6206,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3465,(R (R Z7196 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3860,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z102 1)⟩,⟨Z986,(R (R (R Z4848 u8 8) u63 63) u127 127),Z986,Z986⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5531 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2628,Z6390,Z2628,Z2628⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4118 u63 63) u127 127),(R Z7705 u104 104),(R u102 Z291 102)⟩,⟨(R Z1143 u88 88),(R (R Z5020 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1848,Z5784,Z1848,Z1848⟩,⟨(R u24 Z2856 24),Z6576,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z519,Z4361,Z519,Z519⟩,⟨Z1353,Z5194,Z1353,Z1353⟩,⟨Z2224,Z6084,Z2224,Z2224⟩,⟨Z3310,(R Z6805 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4718 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1464 u124 124),Z5342,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6252,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3546,(R (R Z7305 u16 16) u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R (R Z7402 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z776,(R Z4766 u8 8),Z776,Z776⟩,⟨(R u93 Z1494 93),Z5410,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z167 u8 8),(R Z3992 u8 8),Z7490,(R Z167 u8 8)⟩,⟨(R u24 Z1007 24),Z4919,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u102 Z1751 102),Z5603,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2708 113),Z6438,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4186 u63 63) u127 127),(R Z7773 u104 104),(R u103 Z341 103)⟩,⟨(R Z1198 u88 88),Z5077,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2022 103),Z5978,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2990,(R Z6620 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z556,Z4450,Z556,Z556⟩,⟨Z1394,Z5233,Z1394,Z1394⟩,⟨(R u60 Z2262 60),(R Z6138 u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3353,(R Z6951 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R (R Z7419 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z921,(R Z4795 u8 8),Z921,Z921⟩,⟨(R u29 Z1510 29),Z5439,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2553 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z189,(R (R (R Z4046 u8 8) u63 63) u127 127),Z7528,Z189⟩,⟨Z1039,Z4955,Z1039,Z1039⟩,⟨(R u103 Z1808 103),Z5659,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2775,Z6518,Z2775,Z2775⟩⟩,⟨⟨Z455,(R (R Z4250 u63 63) u127 127),Z455,Z455⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5109,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u109 Z2122 109),Z6018,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3060 60),(R Z6670 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z579,(R (R Z4511 u63 63) u127 127),Z579,Z579⟩,⟨Z1418,Z5271,Z1418,Z1418⟩,⟨(R u45 Z2312 45),(R (R Z6173 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3433,Z7086,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R (R Z7448 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z960,(R Z4820 u8 8),Z960,Z960⟩,⟨(R u29 Z1567 29),Z5497,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2591 49),Z6360,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z275,Z4078,Z7581,Z275⟩,⟨(R u24 Z1107 24),Z4989,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1830,Z5739,Z1830,Z1830⟩,⟨(R u103 Z2823 103),Z6552,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z499,Z4317,Z499,Z499⟩,⟨Z1329,Z5153,Z1329,Z1329⟩,⟨(R (R u106 Z2188 106) u110 110),Z6058,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R Z3180 u64 64),(R (R Z6782 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z611,(R (R Z4586 u63 63) u127 127),Z611,Z611⟩,⟨Z1441,Z5317,Z1441,Z1441⟩,⟨(R u109 Z2412 109),Z6216,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3491,(R (R Z7200 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z116 65)⟩,⟨Z991,(R (R (R Z4858 u8 8) u63 63) u127 127),Z991,Z991⟩,⟨(R (R Z1657 u80 80) u88 88),Z5538,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2647,(R Z6398 u64 64),Z2647,Z2647⟩⟩,⟨⟨Z300,Z4124,(R Z7726 u64 64),Z300⟩,⟨(R Z1147 u88 88),(R (R Z5046 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1858,Z5858,Z1858,Z1858⟩,⟨Z2871,Z6586,Z2871,Z2871⟩⟩,⟨⟨Z529,(R (R Z4367 u63 63) u127 127),Z529,Z529⟩,⟨Z1357,Z5202,Z1357,Z1357⟩,⟨Z2236,Z6092,Z2236,Z2236⟩,⟨(R Z3314 u127 127),Z6815,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4732 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1472 29),Z5353,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2491 49),Z6260,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3566,Z7310,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R (R Z7406 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4770 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1498 93),(R (R Z5417 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2525 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z175,(R Z4001 u8 8),Z7495,Z175⟩,⟨Z1018,Z4932,Z1018,Z1018⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5615,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2734,(R Z6446 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z346 103),Z4194,(R Z7797 u104 104),(R u103 Z346 103)⟩,⟨(R u24 Z1203 24),(R (R Z5087 u63 63) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z5990,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨Z2999,Z6632,Z2999,Z2999⟩⟩,⟨⟨Z560,(R (R Z4466 u63 63) u127 127),Z560,Z560⟩,⟨Z1406,Z5245,Z1406,Z1406⟩,⟨Z2273,Z6146,Z2273,Z2273⟩,⟨Z3373,Z7039,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R (R Z7434 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z926,(R Z4800 u8 8),Z926,Z926⟩,⟨(R u93 Z1530 93),Z5450,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2557 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z193,Z4052,Z7533,Z193⟩,⟨(R u29 Z1044 29),Z4964,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z5668,Z1818,Z1818⟩,⟨(R u102 Z2779 102),Z6527,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z473,Z4254,Z473,Z473⟩,⟨(R u93 Z1286 93),Z5123,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2166 106),(R Z6026 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3067 60),Z6692,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4531,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1423 60),Z5299,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2323 109),Z6182,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,Z7092,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3816,(R (R (R Z7453 u16 16) u80 80) u104 104),Z88⟩,⟨Z969,(R Z4828 u8 8),Z969,Z969⟩,⟨(R u93 Z1590 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),Z6368,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4084,Z7590,(R u102 Z282 102)⟩,⟨Z1120,Z5000,Z1120,Z1120⟩,⟨Z1834,(R (R Z5746 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2840,Z6560,Z2840,Z2840⟩⟩,⟨⟨(R u106 Z503 106),Z4325,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1337,Z5181,Z1337,Z1337⟩,⟨Z2199,Z6066,Z2199,Z2199⟩,⟨Z3195,(R (R Z6786 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z615,(R (R Z4690 u63 63) u127 127),Z615,Z615⟩,⟨Z1447,(R (R Z5326 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2435,Z6228,Z2435,Z2435⟩,⟨Z3498,(R Z7291 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R (R Z7472 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u24 Z995 24),(R Z4890 u8 8),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5547,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2661,Z6412,Z2661,Z2661⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4134,Z7734,(R (R Z322 u8 8) u39 39)⟩,⟨(R u24 Z1155 24),Z5052,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1865 u104 104),(R (R Z5868 u63 63) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6594,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z541,Z4378,Z541,Z541⟩,⟨Z1368,(R (R Z5207 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2240,Z6106,Z2240,Z2240⟩,⟨Z3318,(R Z6848 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z4738 u8 8),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1479 29),Z5361,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u113 Z2508 113),Z6270,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,Z7316,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4782 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),Z5426,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2529 49),(R (R Z6315 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z179,(R Z4027 u8 8),Z7513,Z179⟩,⟨Z1025,Z4941,Z1025,Z1025⟩,⟨(R Z1788 u39 39),Z5643,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u102 Z2763 102),Z6500,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4211,(R (R Z7802 u64 64) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u24 Z1210 24),Z5091,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),(R Z5998 u104 104),(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6644,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z564,Z4471,Z564,Z564⟩,⟨Z1410,Z5253,Z1410,Z1410⟩,⟨(R u106 Z2281 106),Z6156,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3385,(R (R Z7071 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R (R Z7438 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z932,(R Z4808 u8 8),Z932,Z932⟩,⟨(R u93 Z1534 93),Z5458,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2576 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4062,(R Z7538 u64 64),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),Z4975,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,Z5700,Z1822,Z1822⟩,⟨(R (R Z2808 u39 39) u63 63),Z6534,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z488,Z4274,Z488,Z488⟩,⟨(R u93 Z1299 93),Z5132,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2176 106),Z6036,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6704,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z593,Z4546,Z593,Z593⟩,⟨Z1427,(R (R Z5306 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u45 Z2333 45),Z6194,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3458,(R (R Z7189 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R (R Z7457 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z981,(R Z4838 u8 8),Z981,Z981⟩,⟨Z1606,(R (R Z5520 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2615 113),Z6380,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z287,Z4106,(R Z7631 u64 64),Z287⟩,⟨Z1138,Z5008,Z1138,Z1138⟩,⟨Z1838,Z5775,Z1838,Z1838⟩,⟨(R u24 Z2847 24),(R Z6568 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨Z1347,Z5188,Z1347,Z1347⟩,⟨Z2212,Z6074,Z2212,Z2212⟩,⟨(R Z3209 u110 110),(R (R Z6791 u16 16) u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4707 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1456,Z5335,Z1456,Z1456⟩,⟨(R (R Z2460 u16 16) u64 64),Z6238,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3505,(R (R Z7298 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3974 u8 8),(R (R Z7480 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z999,(R (R (R Z4903 u8 8) u63 63) u127 127),Z999,Z999⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5580 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2673,(R Z6420 u104 104),Z2673,Z2673⟩⟩,⟨⟨Z329,Z4148,(R Z7742 u104 104),Z329⟩,⟨Z1186,Z5060,Z1186,Z1186⟩,⟨(R Z1870 u104 104),Z5958,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2933 113),(R Z6602 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z545,Z4414,Z545,Z545⟩,⟨Z1380,Z5218,Z1380,Z1380⟩,⟨(R u60 Z2248 60),Z6114,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3323,(R Z6883 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4750 u8 8) u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),Z5371,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),Z6280,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,Z7347,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37185 ok37185)
