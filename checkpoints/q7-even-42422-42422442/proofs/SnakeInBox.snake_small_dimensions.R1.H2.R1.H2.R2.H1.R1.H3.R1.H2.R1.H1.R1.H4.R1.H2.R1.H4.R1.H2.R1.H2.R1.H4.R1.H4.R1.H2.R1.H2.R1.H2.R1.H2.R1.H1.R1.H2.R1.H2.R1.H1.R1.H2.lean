import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s20524 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8264961079325340647440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384971407) (lf 8265105220901695832128) (lf 131403384971407) (lf 131403384971407)) (lf 14430134419) (lf 3195139)) (node (node (lf 1679505) (lf 864774696976515096) (lf 1679505) (lf 1679505)) (node (lf 7010591510958326464662) (lf 12349259798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 140752589619408) (lf 3408193)) (node (node (lf 118208171532435) (lf 1008893184392724510) (lf 118208171532435) (lf 118208171532435)) (node (lf 141300197695665) (lf 134156391448686) (lf 141300197695665) (lf 141300197695665)) (lf 1080992019110232232) (lf 3375481)) (node (node (lf 127005875364007) (lf 864786791604420654) (lf 127005875364007) (lf 127005875364007)) (lf 1679563) (lf 9445818464106941382832) (lf 105564055699520))) (node (node (node (lf 2617319431) (lf 1008885487811330064) (lf 2617319431) (lf 2617319431)) (node (lf 132503030833297) (lf 1080981565829988436) (lf 132503030833297) (lf 132503030833297)) (lf 119311441748119) (lf 3457297)) (node (node (lf 96217938911371) (lf 7084306415907579953182) (lf 96217938911371) (lf 96217938911371)) (node (lf 864792845495992488) (lf 127554489745446) (lf 864792845495992488) (lf 864792845495992488)) (lf 1990819) (lf 3391821)) (node (node (lf 14563877015) (lf 8265060171711282511912) (lf 14563877015) (lf 14563877015)) (node (lf 125907840344261) (lf 130854233178222) (lf 125907840344261) (lf 125907840344261)) (lf 13429734148749317144620) (lf 918823943845543952)) (node (node (lf 6789194545579406164104) (lf 7527091336166825705524) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14027432133) (lf 13724904574675183108148) (lf 131948912214083))) (node (node (node (lf 13356032135) (lf 8855148807692109463576) (lf 13356032135) (lf 13356032135)) (node (lf 16308936883) (lf 11812274184) (lf 16308936883) (lf 16308936883)) (lf 123159866687688) (lf 3522847)) (node (node (lf 14027202705) (lf 7379481342685233922078) (lf 14027202705) (lf 14027202705)) (node (lf 1564851) (lf 13289062470) (lf 1564851) (lf 1564851)) (lf 9003074085041038983332) (lf 3539287)) (node (node (lf 12751986830) (lf 7379517379178834346028) (lf 12751986830) (lf 12751986830)) (node (lf 1646665) (lf 140753059119208) (lf 1646665) (lf 1646665)) (lf 1648378493627318318) (lf 864777994168983582)) (node (node (lf 15771984011) (lf 8265105214304626065460) (lf 15771984011) (lf 15771984011)) (lf 1712209) (lf 1112522164304265398) (lf 6641539514444890226704))) (node (node (node (lf 756688309946753158) (lf 7895990173451506008088) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1499191) (lf 7674737322161552801800) (lf 1499191) (lf 1499191)) (lf 1728715) (lf 3457327)) (node (node (lf 30238650343447) (lf 8855256897381701435422) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953575583) (lf 127556637229126) (lf 12953575583) (lf 12953575583)) (lf 16577781959) (lf 3342697)) (node (node (lf 99517413531813) (lf 1008900880974118956) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125705) (lf 1071975472529522768) (lf 119310502125705) (lf 119310502125705)) (lf 1657386792662171752) (lf 819750800632234030)) (node (node (lf 1433647) (lf 1080963973643927606) (lf 1433647) (lf 1433647)) (lf 15101206729) (lf 17248936127) (lf 8264916043329066860560)))) (node (node (node (node (lf 1597575) (lf 864770298930003984) (lf 1597575) (lf 1597575)) (node (lf 8781442908838841073806) (lf 8265060189303468556360) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1531287651155091538) (lf 3350935)) (node (node (lf 17043571204103) (lf 7527172385566955733016) (lf 17043571204103) (lf 17043571204103)) (node (lf 9076653869361651826838) (lf 140749837615126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 942181) (lf 3522881)) (node (node (lf 118209782210711) (lf 8855446048566051340318) (lf 118209782210711) (lf 118209782210711)) (node (lf 581699) (lf 828753601907441700) (lf 581699) (lf 581699)) (lf 109412288176133265261412394) (lf 3539321)) (node (node (lf 8486322024707295297670) (lf 8265042160611307880494) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1663115) (lf 16577896691) (lf 1008911880586788928))) (node (node (node (lf 4764852231) (lf 8855446040869469945872) (lf 4764852231) (lf 4764852231)) (node (lf 8855234388183685070992) (lf 101165137092630) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 118211661586583) (lf 3211543)) (node (node (lf 10671480967) (lf 6420241643651337650206) (lf 10671480967) (lf 10671480967)) (node (lf 516157) (lf 1507504) (lf 516157) (lf 516157)) (lf 7315693637) (lf 3539277)) (node (node (lf 119309428007049) (lf 7084333445201925619756) (lf 119309428007049) (lf 119309428007049)) (node (lf 125358017388738) (lf 140751448440912) (lf 125358017388738) (lf 125358017388738)) (lf 15906726061) (lf 1008885487811190800)) (node (node (lf 8560118009301034123400) (lf 7527136372163099492404) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14027415751) (lf 2023543) (lf 1080987068958376032))) (node (node (node (lf 22541666230281) (lf 6641602569237720039448) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 14496628744) (lf 1482805) (lf 1482805)) (lf 123159866572952) (lf 3309861)) (node (node (lf 1237139) (lf 8264925058224903012382) (lf 1237139) (lf 1237139)) (node (lf 4362575925) (lf 15839199340) (lf 4362575925) (lf 4362575925)) (lf 7047274535) (lf 3318163)) (node (node (lf 417827) (lf 7379562415175108132908) (lf 417827) (lf 417827)) (node (lf 57729796874311) (lf 972891881875308612) (lf 57729796874311) (lf 57729796874311)) (lf 1974511) (lf 918821190502998046)) (node (node (lf 59927477723173) (lf 7527136373262611120182) (lf 59927477723173) (lf 59927477723173)) (lf 62128917192781) (lf 25233899636) (lf 711647911599128592))) (node (node (node (lf 1138699) (lf 7084360455804573614104) (lf 1138699) (lf 1138699)) (node (lf 11437260579116744491030) (lf 8560226073697495678984) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241820749) (lf 3473717)) (node (node (lf 47830836371475) (lf 7896071241543333707806) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564855) (lf 127557308317776) (lf 1564855) (lf 1564855)) (lf 7584161895) (lf 3244397)) (node (node (lf 1026915284316102818) (lf 8855446056262632734764) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 128107668971721) (lf 132507192107241) (lf 1008901984982138926)) (node (node (lf 11142112669538808283150) (lf 7527172407557188288576) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 15101206673) (lf 17181884606) (lf 7379481334988652527632)))) (node (node (node (node (lf 1335443) (lf 7527172381168909221904) (lf 1335443) (lf 1335443)) (node (lf 97318524526761) (lf 8855446071655795523656) (lf 97318524526761) (lf 97318524526761)) (lf 65426780905495) (lf 3547567)) (node (node (lf 9961448974183116652550) (lf 7896125281440327368728) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101717107974297) (lf 12349374500) (lf 101717107974297) (lf 101717107974297)) (lf 1925349) (lf 3260741)) (node (node (lf 7896026205551489900690) (lf 8855256902879259574312) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1630403) (lf 1044931881579905060) (lf 1630403) (lf 1630403)) (lf 16040943787) (lf 3383707)) (node (node (lf 57727112241161) (lf 8265060175009817395246) (lf 57727112241161) (lf 57727112241161)) (lf 12249124497688531386436) (lf 16577880243) (lf 1080969471201927232))) (node (node (node (lf 10134560903) (lf 6641539518842936737816) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 1507451) (lf 1466419) (lf 1466419)) (lf 972895731106496662) (lf 3424537)) (node (node (lf 1187857) (lf 7379472335485979164702) (lf 1187857) (lf 1187857)) (node (lf 1007677) (lf 1769648) (lf 1007677) (lf 1007677)) (lf 15906709733) (lf 3424597)) (node (node (lf 1302559) (lf 7084360466799689891884) (lf 1302559) (lf 1302559)) (node (lf 14430052551) (lf 140753059053672) (lf 14430052551) (lf 14430052551)) (lf 15906676941) (lf 864774695835664408)) (node (node (lf 3020251147) (lf 8855301945472603127860) (lf 3020251147) (lf 3020251147)) (lf 16040730767) (lf 7986798647) (lf 6641512492847125954576))) (node (node (node (lf 84122371432583) (lf 7895981166252251250712) (lf 84122371432583) (lf 84122371432583)) (node (lf 1387172460931489842) (lf 828752500516749320) (lf 1387172460931489842) (lf 1387172460931489842)) (lf 1007709) (lf 3375405)) (node (node (lf 14161207443) (lf 7527082316872943042590) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 108864805060676) (lf 4362592311) (lf 4362592311)) (lf 6912794663) (lf 3473761)) (node (node (lf 1466531) (lf 8265006130714777223212) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 140751985475652) (lf 44535120437257) (lf 44535120437257)) (lf 16040943791) (lf 1008893184392585246)) (node (node (lf 1351139265865949226) (lf 8855301946572114755638) (lf 1351139265865949226) (lf 1351139265865949226)) (lf 53331750363153) (lf 17248985325) (lf 7084306408210998558736))) (node (node (node (lf 11476787339) (lf 8264952076524132401176) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544503480342) (lf 1153049057083326472) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1843297) (lf 3424567)) (node (node (lf 100615582834835) (lf 900806792530427934) (lf 100615582834835) (lf 100615582834835)) (node (lf 1581121) (lf 15839461484) (lf 1581121) (lf 1581121)) (lf 7047028777) (lf 3342703)) (node (node (lf 56628540203047) (lf 8264952088618760306734) (lf 56628540203047) (lf 56628540203047)) (lf 7969930299079227113608) (lf 132507057856689) (lf 1008905283517022260)) (node (node (lf 97318524510351) (lf 8855337980866691924032) (lf 97318524510351) (lf 97318524510351)) (lf 123709085524113) (lf 2105569) (lf 8855220860888101011472)))) (node (node (node (node (lf 4630814725) (lf 918813494458548240) (lf 4630814725) (lf 4630814725)) (node (lf 106114751783057) (lf 8265105227498765598796) (lf 106114751783057) (lf 106114751783057)) (lf 12618104419007622332438) (lf 3293449)) (node (node (lf 9731956871) (lf 1080947480969510936) (lf 9731956871) (lf 9731956871)) (node (lf 106115288703145) (lf 17181212708) (lf 106115288703145) (lf 106115288703145)) (lf 1990887) (lf 3211591)) (node (node (lf 153933305790472) (lf 7896071247040891846696) (lf 153933305790472) (lf 153933305790472)) (node (lf 55531042086981) (lf 1044936279760633894) (lf 55531042086981) (lf 55531042086981)) (lf 62129722662989) (lf 819744752043212816)) (node (node (lf 128105521160359) (lf 8265105211006091182126) (lf 128105521160359) (lf 128105521160359)) (lf 130306155323595) (lf 7852679253) (lf 1008918479804039244))) (node (node (node (lf 11208351879) (lf 7526983234382605828120) (lf 11208351879) (lf 11208351879)) (node (lf 3691405331) (lf 12349472891) (lf 3691405331) (lf 3691405331)) (lf 123709622509769) (lf 3408159)) (node (node (lf 9731956873) (lf 8264916051025648255006) (lf 9731956873) (lf 9731956873)) (node (lf 1007679) (lf 16376004724) (lf 1007679) (lf 1007679)) (lf 15906676933) (lf 3359063)) (node (node (lf 10551960982613777399822) (lf 7896017206044386557996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 118210990497927) (lf 1044949475108126800) (lf 118210990497927) (lf 118210990497927)) (lf 1957999) (lf 774708756708950046)) (node (node (lf 11611234443) (lf 7896125296833490157620) (lf 11611234443) (lf 11611234443)) (lf 114362766901390) (lf 16577880247) (lf 8264825971336519286800))) (node (node (node (lf 92919001391241) (lf 6715398552731947221016) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416622757) (lf 1044936277747367944) (lf 12416622757) (lf 12416622757)) (lf 778267) (lf 3506477)) (node (node (lf 1482905) (lf 7084369466302363254814) (lf 1482905) (lf 1482905)) (node (lf 4228309023) (lf 130855037943876) (lf 4228309023) (lf 4228309023)) (lf 15638257831) (lf 3162467)) (node (node (lf 88255274414894044227608610) (lf 918828887621337132) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128106595147973) (lf 140751985492038) (lf 128106595147973) (lf 128106595147973)) (lf 1974385) (lf 1008898686447255592)) (node (node (lf 130304007577765) (lf 7896125297933001785398) (lf 130304007577765) (lf 130304007577765)) (lf 14027432137) (lf 2097388) (lf 7084324422609508073488))) (node (node (node (lf 13758505099) (lf 8264961083723387158552) (lf 13758505099) (lf 13758505099)) (node (lf 135801968418983) (lf 130851414065166) (lf 135801968418983) (lf 135801968418983)) (lf 1585320401457348688) (lf 3359035)) (node (node (lf 100615582834823) (lf 7896125284738862252062) (lf 100615582834823) (lf 100615582834823)) (node (lf 175926223028284) (lf 130857453863016) (lf 175926223028284) (lf 175926223028284)) (lf 132506789159081) (lf 3178869)) (node (node (lf 100616656707719) (lf 8264961095818015064110) (lf 100616656707719) (lf 100616656707719)) (lf 8560262142083443753096) (lf 141303419314353) (lf 1008906383028650038)) (node (node (lf 105015240155279) (lf 8855355995265201438784) (lf 105015240155279) (lf 105015240155279)) (lf 1728595) (lf 17248821441) (lf 8855247882485865283600))))) (node (node (node (node (node (lf 1138823) (lf 8855256889685120040976) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 8855401031261475225664) (lf 131403384938639) (lf 131403384938639)) (lf 1089988771729391762) (lf 3219847)) (node (node (lf 1679533) (lf 7896071238244798824472) (lf 1679533) (lf 1679533)) (node (lf 9076653869361651925158) (lf 14496743446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101264080) (lf 3440961)) (node (node (lf 118209782145171) (lf 1080950779504394270) (lf 118209782145171) (lf 118209782145171)) (node (lf 140750441922744) (lf 135255903092846) (lf 140750441922744) (lf 140750441922744)) (lf 1080992018976014504) (lf 3424633)) (node (node (lf 127005875298439) (lf 7896071250339426730030) (lf 127005875298439) (lf 127005875298439)) (lf 15772262603) (lf 9445818463007429755056) (lf 105558753960000))) (node (node (node (lf 4764803079) (lf 1080943082922999824) (lf 4764803079) (lf 4764803079)) (node (lf 132503030800529) (lf 1080987063388209236) (lf 132503030800529) (lf 132503030800529)) (lf 135804250415303) (lf 3490065)) (node (node (lf 10671480971) (lf 7527028273677414498334) (lf 10671480971) (lf 10671480971)) (node (lf 864792845495992472) (lf 130853024677926) (lf 864792845495992472) (lf 864792845495992472)) (lf 8929278100447367282850) (lf 3440973)) (node (node (lf 12416393353) (lf 8265105207707556298792) (lf 12416393353) (lf 12416393353)) (node (lf 1026932878649893058) (lf 134152768061556) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 13429720636300764741676) (lf 918813493921603600)) (node (node (lf 8560118009301034123428) (lf 8264961099116549947444) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15906513101) (lf 16443662517) (lf 1008923970718318627))) (node (node (node (lf 7305658333200028598407) (lf 7084306412609045069848) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282388627) (lf 12349145096) (lf 12282388627) (lf 12282388627)) (lf 1008925627905540248) (lf 3178789)) (node (node (lf 114910844559497) (lf 7527055295275178770462) (lf 114910844559497) (lf 114910844559497)) (node (lf 1564843) (lf 13960151120) (lf 1564843) (lf 1564843)) (lf 7449944167) (lf 3359067)) (node (node (lf 303139) (lf 7527091331768779194412) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 7674737355146901635140) (lf 44535120453701) (lf 44535120453701)) (lf 16175194347) (lf 864780749256523806)) (node (node (lf 8633859947400709554314) (lf 8855401024664405458996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 53331750395977) (lf 7986913385) (lf 7084261372214724771856))) (node (node (node (lf 900803498022609030) (lf 8264925054926368129048) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 30239992635415) (lf 972886380290555912) (lf 30239992635415) (lf 30239992635415)) (lf 1720522) (lf 3375413)) (node (node (lf 47830836387863) (lf 7379562407478526738462) (lf 47830836387863) (lf 47830836387863)) (node (lf 1581247) (lf 130855172161606) (lf 1581247) (lf 1581247)) (lf 16577781927) (lf 3359083)) (node (node (lf 125905692598437) (lf 1080958476085788716) (lf 125905692598437) (lf 125905692598437)) (node (lf 119311039013061) (lf 1153049061915164752) (lf 119311039013061) (lf 119311039013061)) (lf 1657386792662171728) (lf 864786796906020910)) (node (node (lf 25841409253391) (lf 8265105215404137693238) (lf 25841409253391) (lf 25841409253391)) (lf 16174948553) (lf 16577847487) (lf 8855211853688846254096)))) (node (node (node (node (lf 1204363) (lf 7896071233846752313360) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715651726) (lf 8855355999663247949896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1531287650685304900) (lf 3449251)) (node (node (lf 25840603766799) (lf 8265042148516679974936) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653868811560468630) (lf 140751985098774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 942187) (lf 3547567)) (node (node (lf 118209782145159) (lf 8264925063722461151272) (lf 118209782145159) (lf 118209782145159)) (node (lf 614467) (lf 972868789983297572) (lf 614467) (lf 614467)) (lf 16040960235) (lf 3187075)) (node (node (lf 1384489) (lf 8855337970971087274030) (lf 1384489) (lf 1384489)) (lf 1679437) (lf 16443662547) (lf 1008911876090257472))) (node (node (node (lf 2617434119) (lf 6198817661073102192664) (lf 2617434119) (lf 2617434119)) (node (lf 8855301943827497320592) (lf 1441819) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 135804116164759) (lf 3326231)) (node (node (lf 11745222791) (lf 6641602572536254922782) (lf 11745222791) (lf 11745222791)) (node (lf 499763) (lf 13154779204) (lf 499763) (lf 499763)) (lf 7315693605) (lf 3244369)) (node (node (lf 972878684850667656) (lf 7379481350381815316524) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1630279) (lf 127557845778536) (lf 1630279) (lf 1630279)) (lf 16175177957) (lf 1080953530431176720)) (node (node (lf 8560118009301034107016) (lf 864790090139303988) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 16040730827) (lf 7986896983) (lf 5829855753602429288464))) (node (node (node (lf 40133852274697) (lf 6715389545532692463640) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412517) (lf 127552476479496) (lf 64324987412517) (lf 64324987412517)) (lf 778333) (lf 3326245)) (node (node (lf 1466515) (lf 8855220868584682405918) (lf 1466515) (lf 1466515)) (node (lf 4362575917) (lf 15973417070) (lf 4362575917) (lf 4362575917)) (lf 7986864231) (lf 3375457)) (node (node (lf 1351843) (lf 7527136367765052981292) (lf 1351843) (lf 1351843)) (node (lf 44535120453641) (lf 8560226106682844512324) (lf 44535120453641) (lf 44535120453641)) (lf 16175194287) (lf 86867056287774)) (node (node (lf 1351112876580225060) (lf 864791189650931766) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 53331750395921) (lf 25233899624) (lf 7895918111459421437968))) (node (node (node (lf 1171595) (lf 7527082313574408159256) (lf 1171595) (lf 1171595)) (node (lf 11437512784544503578662) (lf 1153035862943596552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6510338135) (lf 3522869)) (node (node (lf 47832447049751) (lf 8265006123018195828766) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 130855843250256) (lf 12819226783) (lf 12819226783)) (lf 7584161893) (lf 3162479)) (node (node (lf 1026919682362613922) (lf 7084360467899201519662) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 119311039013001) (lf 141303419363561) (lf 1008901980485607470)) (node (node (lf 11142328850567594852390) (lf 900825484228100160) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 16174948497) (lf 17181819070) (lf 783705505637187600)))) (node (node (node (node (lf 873787397950750854) (lf 900799095949033488) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 97318524526737) (lf 963882476215369804) (lf 97318524526737) (lf 97318524526737)) (lf 12618104422856248672326) (lf 3383707)) (node (node (lf 96216999387275) (lf 8265060162915189489688) (lf 96216999387275) (lf 96216999387275)) (node (lf 106115288719529) (lf 14496858148) (lf 106115288719529) (lf 106115288719529)) (lf 1990885) (lf 3293509)) (node (node (lf 7896026205551489900678) (lf 7379562412976084877352) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1663171) (lf 1044936279626416164) (lf 1663171) (lf 1663171)) (lf 1071986469458493610) (lf 734170311808974864)) (node (node (lf 57727112224777) (lf 8855355985369596788782) (lf 57727112224777) (lf 57727112224777)) (lf 12249124504285802504266) (lf 16309182643) (lf 112155823800387))) (node (node (node (lf 11208302727) (lf 6715326495137909162008) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 13154345028) (lf 3691421747) (lf 3691421747)) (lf 1108004270019068054) (lf 3490073)) (node (node (lf 44531361898505) (lf 7527046288075924013086) (lf 44531361898505) (lf 44531361898505)) (node (lf 516147) (lf 15570698344) (lf 516147) (lf 516147)) (lf 16443580645) (lf 3473749)) (node (node (lf 10551816850382935736334) (lf 7379508371979579588652) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 15503794375) (lf 1044942878038360132) (lf 15503794375) (lf 15503794375)) (lf 15906676909) (lf 83568521404440)) (node (node (lf 7181017131) (lf 8265042163909842763828) (lf 7181017131) (lf 7181017131)) (lf 16040681671) (lf 7986667575) (lf 7084234350616960499728))) (node (node (node (lf 110510650499207) (lf 8264916047727113371672) (lf 110510650499207) (lf 110510650499207)) (node (lf 1387172460931489828) (lf 972867688592605192) (lf 1387172460931489828) (lf 1387172460931489828)) (lf 778323) (lf 3391789)) (node (node (lf 14161436819) (lf 7896017198347805163550) (lf 14161436819) (lf 14161436819)) (node (lf 4362592303) (lf 114362363281476) (lf 4362592303) (lf 4362592303)) (lf 16040927463) (lf 3490145)) (node (node (lf 29140078370853) (lf 8855301941074556616748) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 1153049061109858372) (lf 57729259970569) (lf 57729259970569)) (lf 1958119) (lf 1080953531370700830)) (node (node (lf 1351139265865949220) (lf 8265042165009354391606) (lf 1351139265865949220) (lf 1351139265865949220)) (lf 62127843385361) (lf 17181868268) (lf 8264898028930557345808))) (node (node (node (lf 13624500363) (lf 8855247886883911794712) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 91268994875406) (lf 135802102669491) (lf 135802102669491)) (lf 1585320401457348688) (lf 3473719)) (node (node (lf 118207768879251) (lf 8265042151815214858270) (lf 118207768879251) (lf 118207768879251)) (node (lf 175926223028284) (lf 15973679214) (lf 175926223028284) (lf 175926223028284)) (lf 108807456308923179341512744) (lf 3408241)) (node (node (lf 88859811084653856798556166) (lf 8855247898978539700270) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8560226109437932765320) (lf 141303419347121) (lf 1008905279020490804)) (node (node (lf 131403519221931) (lf 918839882737614912) (lf 131403519221931) (lf 131403519221931)) (lf 132505178546321) (lf 2105537) (lf 7084360451406527102992)))) (node (node (node (node (lf 1105927) (lf 7896125277042280857616) (lf 1105927) (lf 1105927)) (node (lf 132504104607919) (lf 8855401037858544992332) (lf 132504104607919) (lf 132504104607919)) (lf 12618104422856248573974) (lf 3326217)) (node (node (lf 96217938927759) (lf 8265105198911463276568) (lf 96217938927759) (lf 96217938927759)) (node (lf 106115288703129) (lf 11812519974) (lf 106115288703129) (lf 106115288703129)) (lf 1892515) (lf 3227975)) (node (node (lf 18790686728) (lf 8265006128515753967656) (lf 18790686728) (lf 18790686728)) (node (lf 46734412128261) (lf 1044953871946678310) (lf 46734412128261) (lf 46734412128261)) (lf 62129722662957) (lf 864770297587589136)) (node (node (lf 101716705222793) (lf 8855401021365870575662) (lf 101716705222793) (lf 101716705222793)) (lf 14027432139) (lf 7852679221) (lf 1080976071694614604))) (node (node (node (lf 13355835527) (lf 711652309645639704) (lf 13355835527) (lf 13355835527)) (node (lf 7717969971) (lf 118760409694235) (lf 7717969971) (lf 7717969971)) (lf 123709622509721) (lf 3440927)) (node (node (lf 11879456911) (lf 8855211861385427648542) (lf 11879456911) (lf 11879456911)) (node (lf 417835) (lf 16510222454) (lf 417835) (lf 417835)) (lf 15906676901) (lf 3408215)) (node (node (lf 104464276177038) (lf 8264952087519248678956) (lf 104464276177038) (lf 104464276177038)) (node (lf 15503909063) (lf 140751448506448) (lf 15503909063) (lf 15503909063)) (lf 62129856929839) (lf 783715955963707422)) (node (node (lf 15772000427) (lf 8265060178308352278580) (lf 15772000427) (lf 15772000427)) (lf 130855844003982) (lf 16577781975) (lf 8855121781696298680336))) (node (node (node (lf 110511187435657) (lf 7084333434206809341976) (lf 110511187435657) (lf 110511187435657)) (node (lf 16443187381) (lf 7674728314962298044424) (lf 16443187381) (lf 16443187381)) (lf 680011) (lf 3522861)) (node (node (lf 12080840850) (lf 7527091324072197799966) (lf 12080840850) (lf 12080840850)) (node (lf 4228243487) (lf 17181474884) (lf 4228243487) (lf 4228243487)) (lf 16577847527) (lf 3195235)) (node (node (lf 88255274378863047984037892) (lf 7896125292435443646508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 1153049061244076102) (lf 110514274869385) (lf 110514274869385)) (lf 62129856946281) (lf 783720904101576748)) (node (node (lf 15906250925) (lf 8265060179407863906358) (lf 15906250925) (lf 15906250925)) (lf 15101206733) (lf 1999084) (lf 7527046280379342618640))) (node (node (node (lf 1417355) (lf 8855256894083166552088) (lf 1417355) (lf 1417355)) (node (lf 135801968418967) (lf 135249460641806) (lf 135801968418967) (lf 135801968418967)) (lf 193520556818512) (lf 3391803)) (node (node (lf 118207768879239) (lf 8265060166213724373022) (lf 118207768879239) (lf 118207768879239)) (node (lf 21475369022) (lf 17181769832) (lf 21475369022) (lf 21475369022)) (lf 1080992019110461640) (lf 3277173)) (node (node (lf 127005875314855) (lf 8855256906177794457646) (lf 127005875314855) (lf 127005875314855)) (lf 1663051) (lf 132506789224625) (lf 1008906378532118582)) (node (node (lf 131404458762415) (lf 963875879145603136) (lf 131404458762415) (lf 131404458762415)) (lf 5839167571) (lf 17248952545) (lf 7084369458605781860368))))) (node (node (node (node (node (lf 1204359) (lf 7379562399781945344016) (lf 1204359) (lf 1204359)) (node (lf 7010555477762724118670) (lf 8855446067257749012544) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12544308438262509879364) (lf 3293443)) (node (node (lf 112161729937546) (lf 8265006119719660945432) (lf 112161729937546) (lf 112161729937546)) (node (lf 9076653869361651925142) (lf 118759068188694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17181712600) (lf 3473729)) (node (node (lf 100615985488007) (lf 8265105202209998159902) (lf 100615985488007) (lf 100615985488007)) (node (lf 140750441922736) (lf 17181818990) (lf 140750441922736) (lf 140750441922736)) (lf 1925227) (lf 3449251)) (node (node (lf 8486285992611741450374) (lf 8265006131814288850990) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13758980235) (lf 1990771) (lf 963875879145463872))) (node (node (node (lf 1543626759) (lf 8265105194513416765456) (lf 1543626759) (lf 1543626759)) (node (lf 7084346957107568115856) (lf 8855446079352376918102) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 135804250415255) (lf 3522833)) (node (node (lf 11745222795) (lf 8264898036627138740254) (lf 11745222795) (lf 11745222795)) (node (lf 864792845495894168) (lf 135251071254566) (lf 864792845495894168) (lf 864792845495894168)) (lf 1876069) (lf 3457357)) (node (node (lf 14563877001) (lf 8855446054063609479208) (lf 14563877001) (lf 14563877001)) (node (lf 112163609419970) (lf 17181376688) (lf 112163609419970) (lf 112163609419970)) (lf 16175177963) (lf 79170474893328)) (node (node (lf 8560081976655523119240) (lf 8855256909476329340980) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15906480325) (lf 16443547829) (lf 1008923970718318659))) (node (node (node (lf 1122313) (lf 8264898033328603856920) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 108860778528776) (lf 16308953267) (lf 16308953267)) (lf 123159866687640) (lf 3195173)) (node (node (lf 936845489248256136) (lf 783713202218582046) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1466539) (lf 1769656) (lf 1466539) (lf 1466539)) (lf 7986815079) (lf 3391835)) (node (node (lf 319523) (lf 8264961094718503436332) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 972886384317087812) (lf 57729259987013) (lf 57729259987013)) (lf 16175194343) (lf 864777994370547742)) (node (node (lf 1417261) (lf 8855446060660679245876) (lf 1417261) (lf 1417261)) (lf 62127843418185) (lf 206716105818216) (lf 7379409277394614468624))) (node (node (node (lf 900812294115631238) (lf 8855220865286147522584) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 65424633258023) (lf 1153030365385375752) (lf 65424633258023) (lf 65424633258023)) (lf 6510321749) (lf 3391797)) (node (node (lf 47830433718279) (lf 7527136360068471586846) (lf 47830433718279) (lf 47830433718279)) (node (lf 12819292335) (lf 17181491270) (lf 12819292335) (lf 12819292335)) (lf 9076870068535266164902) (lf 3178861)) (node (node (lf 125906229469349) (lf 8265105209906579554348) (lf 125906229469349) (lf 125906229469349)) (node (lf 119310502109321) (lf 140753059381352) (lf 119310502109321) (lf 119310502109321)) (lf 1657386792662138960) (lf 864786790463569966)) (node (node (lf 61026049810471) (lf 8855401025763917086774) (lf 61026049810471) (lf 61026049810471)) (lf 14027399313) (lf 17181884654) (lf 6641611572038928285712)))) (node (node (node (node (lf 1335435) (lf 8265006115321614434320) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715618958) (lf 1008916274136907848) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1531287651155091524) (lf 3482023)) (node (node (lf 25840603750411) (lf 8855337958876459368472) (lf 25840603750411) (lf 25840603750411)) (node (lf 106115288719541) (lf 91270471270436) (lf 106115288719541) (lf 106115288719541)) (lf 106994141370981130044981282) (lf 3195205)) (node (node (lf 6715326495144419672198) (lf 8855220874082240544808) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 680003) (lf 101166882258980) (lf 680003) (lf 680003)) (lf 15906726091) (lf 3219847)) (node (node (lf 22542605918217) (lf 918829987132964910) (lf 22542605918217) (lf 22542605918217)) (lf 59928820162629) (lf 16443662515) (lf 1008913531800387648))) (node (node (node (lf 4765048839) (lf 6346391613663047041048) (lf 4765048839) (lf 4765048839)) (node (lf 8855301943827497287824) (lf 1441915) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 135804116066455) (lf 3375385)) (node (node (lf 11745353871) (lf 6715389548831227346974) (lf 11745353871) (lf 11745353871)) (node (lf 499755) (lf 13288996934) (lf 499755) (lf 499755)) (lf 7852564517) (lf 3375445)) (node (node (lf 253979) (lf 7895990184446622285868) (lf 253979) (lf 253979)) (node (lf 12027736550504451858498) (lf 129756869034092) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16175177933) (lf 810731499300347928)) (node (node (lf 1400875) (lf 7896071253637961613364) (lf 1400875) (lf 1400875)) (lf 14027415695) (lf 7986896951) (lf 6346364587667236257808))) (node (node (node (lf 79791760605864921497911300) (lf 7084324427007554584600) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1387141674136125476) (lf 130851011411976) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 761939) (lf 3211559)) (node (node (lf 1728659) (lf 7084360459103108497438) (lf 1728659) (lf 1728659)) (node (lf 4094074925) (lf 16510287990) (lf 4094074925) (lf 4094074925)) (lf 7449927719) (lf 3408225)) (node (node (lf 1368227) (lf 864785692092792876) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 1153035866970128452) (lf 57729259986953) (lf 57729259986953)) (lf 1958123) (lf 963857187447791646)) (node (node (lf 11068532865973856059428) (lf 7896071254737473241142) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 62127843418129) (lf 25233883240) (lf 8264852992934283558928))) (node (node (node (lf 1400971) (lf 810731501447970840) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578646) (lf 1044953869933412360) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6510338079) (lf 3359031)) (node (node (lf 84023517546404981246148614) (lf 8855301933377975222302) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564847) (lf 17181573200) (lf 1564847) (lf 1564847)) (lf 7584161865) (lf 3211631)) (node (node (lf 1026919682631049378) (lf 7527082325669036064814) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 128107132035209) (lf 141303419363505) (lf 1080959579020197934)) (node (node (lf 11142328850567594852366) (lf 7896107289032050409536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 132506252353741) (lf 16510730430) (lf 7895990169053459496976)))) (node (node (node (node (lf 2483101701) (lf 8265042144118633463824) (lf 2483101701) (lf 2483101701)) (node (lf 106114751783081) (lf 1008918473160163404) (lf 106114751783081) (lf 106114751783081)) (lf 12617996332616565440534) (lf 3178761)) (node (node (lf 9731956875) (lf 8855355973274968883224) (lf 9731956875) (lf 9731956875)) (node (lf 106115288719513) (lf 127554355527716) (lf 106115288719513) (lf 106115288719513)) (lf 1876131) (lf 3342661)) (node (node (lf 1253401) (lf 7527136365566029725736) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 1044953871812460580) (lf 1728707) (lf 1728707)) (lf 1941613) (lf 734173610343907344)) (node (node (lf 97318121824421) (lf 1008901980485746734) (lf 97318121824421) (lf 97318121824421)) (lf 12249124504285601153092) (lf 1108019665060905138) (lf 1008918477656555596))) (node (node (node (lf 13355786375) (lf 7084261376612771282968) (lf 13355786375) (lf 13355786375)) (node (lf 3557187603) (lf 13288562758) (lf 3557187603) (lf 3557187603)) (lf 1108004270018969750) (lf 3522841)) (node (node (lf 149538950225934) (lf 774706002963824670) (lf 149538950225934) (lf 149538950225934)) (node (lf 516139) (lf 15839133804) (lf 516139) (lf 516139)) (lf 15638241477) (lf 3490133)) (node (node (lf 10551960965571011592206) (lf 7527082324569524437036) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13490512007) (lf 140750643200068) (lf 13490512007) (lf 13490512007)) (lf 15906480301) (lf 1008889885857701912)) (node (node (lf 7181033515) (lf 8855337974269622157364) (lf 7181033515) (lf 7181033515)) (lf 16040648847) (lf 13798700558169410289718) (lf 7526956208386795044880))) (node (node (node (lf 92919001325703) (lf 8855211858086892765208) (lf 92919001325703) (lf 92919001325703)) (node (lf 12416622771) (lf 828753600028393480) (lf 12416622771) (lf 12416622771)) (lf 778315) (lf 3440941)) (node (node (lf 1253523) (lf 8264952079822667284510) (lf 1253523) (lf 1253523)) (node (lf 4362592287) (lf 14497120324) (lf 4362592287) (lf 4362592287)) (lf 16577798375) (lf 3514795)) (node (node (lf 29140078338053) (lf 8265042159511796252716) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874249) (lf 8560226107782356140102) (lf 57729796874249) (lf 57729796874249)) (lf 16040911023) (lf 1080950779504255006)) (node (node (lf 11879686315) (lf 8855337975369133785142) (lf 11879686315) (lf 11879686315)) (lf 62128917192721) (lf 17181868268) (lf 6641602564839673528336))) (node (node (node (lf 1187979) (lf 7084369463003828371480) (lf 1187979) (lf 1187979)) (node (lf 135802102669479) (lf 11812323342) (lf 135802102669479) (lf 135802102669479)) (lf 1585320401457348688) (lf 3506487)) (node (node (lf 87421443301511) (lf 8855337962174994251806) (lf 87421443301511) (lf 87421443301511)) (node (lf 175926223028284) (lf 16510550134) (lf 175926223028284) (lf 175926223028284)) (lf 128108608430249) (lf 3457393)) (node (node (lf 100617059377319) (lf 7084369475098456277038) (lf 100617059377319) (lf 100617059377319)) (lf 8560262138234951729288) (lf 132507057660081) (lf 864791194952532022)) (node (node (lf 105015240155303) (lf 7896125303430559924288) (lf 105015240155303) (lf 105015240155303)) (lf 132506252353681) (lf 17248952545) (lf 810727103401459728)))) (node (node (node (node (lf 1006706695) (lf 8855355968876922372112) (lf 1006706695) (lf 1006706695)) (node (lf 132503030849681) (lf 8855446073854818779212) (lf 132503030849681) (lf 132503030849681)) (lf 119311441748167) (lf 3244303)) (node (node (lf 10671497359) (lf 8855401009271242670104) (lf 10671497359) (lf 10671497359)) (node (lf 101716973658265) (lf 12349390886) (lf 101716973658265) (lf 101716973658265)) (lf 1990891) (lf 3260743)) (node (node (lf 10268893321) (lf 8265042157312772997160) (lf 10268893321) (lf 10268893321)) (node (lf 97926681079912863791333380) (lf 127555698294888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129722466349) (lf 864780748316999696)) (node (node (lf 128105521225897) (lf 8855446057362144362542) (lf 128105521225897) (lf 128105521225897)) (lf 15906480331) (lf 7852564533) (lf 117653516222531))) (node (node (node (lf 11208417415) (lf 7895918115857467949080) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 90169080578056) (lf 12282405043) (lf 12282405043)) (lf 119311441666201) (lf 3473695)) (node (node (lf 14026940559) (lf 6641611579735509680158) (lf 14026940559) (lf 14026940559)) (node (lf 1007659) (lf 2097328) (lf 1007659) (lf 1007659)) (lf 16443547845) (lf 3424599)) (node (node (lf 10671538318) (lf 8855247897879028072492) (lf 10671538318) (lf 10671538318)) (node (lf 14430036103) (lf 127557845844072) (lf 14430036103) (lf 14430036103)) (lf 62129856897071) (lf 810737553727979550)) (node (node (lf 11745452171) (lf 8855355988668131672116) (lf 11745452171) (lf 11745452171)) (lf 130855843971214) (lf 16577781943) (lf 6346391609265000529936))) (node (node (node (lf 110512261177481) (lf 7527055291976643887128) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443154597) (lf 972885280778911752) (lf 16443154597) (lf 16443154597)) (lf 1007699) (lf 3359023)) (node (node (lf 1237015) (lf 819741999237611550) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 114362497499206) (lf 12953575607) (lf 12953575607)) (lf 16040911047) (lf 3309923)) (node (node (lf 88255274414891845003001860) (lf 8265060173910305767468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119311039013063) (lf 1044953874765250640) (lf 119311039013063) (lf 119311039013063)) (lf 62129856946257) (lf 1008900885470511148)) (node (node (lf 15906218149) (lf 8855355989767643299894) (lf 15906218149) (lf 15906218149)) (lf 16174948557) (lf 17249001711) (lf 774698306382430224))) (node (node (node (lf 1679499) (lf 7379562404179991855128) (lf 1679499) (lf 1679499)) (node (lf 135802505322663) (lf 17181032462) (lf 135802505322663) (lf 135802505322663)) (lf 193520556802128) (lf 3350935)) (node (node (lf 118209782161559) (lf 8855355976573503766558) (lf 118209782161559) (lf 118209782161559)) (node (lf 21475369020) (lf 130857722298476) (lf 21475369020) (lf 21475369020)) (lf 1080992019110461608) (lf 3252619)) (node (node (lf 127004935774343) (lf 7379562416274619760686) (lf 127004935774343) (lf 127004935774343)) (lf 7181279307) (lf 9445818464107210014928) (lf 1080963977066709046)) (node (node (lf 131403519221903) (lf 1008911876090396736) (lf 131403519221903) (lf 131403519221903)) (lf 5704933395) (lf 17248952513) (lf 7527091316375616405520))))) (node (node (node (node (node (lf 1335431) (lf 7527136352371890192400) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651750) (lf 918844280784126024) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1531274456545771588) (lf 3326211)) (node (node (lf 1171471) (lf 8855301930079440338968) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 140749300744214) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17181712592) (lf 3506497)) (node (node (lf 118208171532423) (lf 8855401012569777553438) (lf 118208171532423) (lf 118208171532423)) (node (lf 565315) (lf 17181868148) (lf 565315) (lf 565315)) (lf 7449976939) (lf 3506553)) (node (node (lf 8486322021408760414342) (lf 8855301942174068244526) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1925323) (lf 7986913395) (lf 1008911876090232867))) (node (node (node (lf 2617368583) (lf 8855401004873196158992) (lf 2617368583) (lf 2617368583)) (node (lf 8855301943827497320616) (lf 9530466318) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 135804116164807) (lf 3391763)) (node (node (lf 96217938911367) (lf 8855193846986918133790) (lf 96217938911367) (lf 96217938911367)) (node (lf 864792845361676440) (lf 17181229094) (lf 864792845361676440) (lf 864792845361676440)) (lf 7315726437) (lf 3490125)) (node (node (lf 14564139161) (lf 6641611587432091074604) (lf 14564139161) (lf 14564139161)) (node (lf 125357748953282) (lf 140750777352262) (lf 125357748953282) (lf 125357748953282)) (lf 15906726093) (lf 1008895936393117712)) (node (node (lf 8560118005452542083208) (lf 7379562419573154644020) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1062963875027697860) (lf 134706416615604) (lf 1080987066810892384))) (node (node (node (lf 13745036271623) (lf 6420241640352802766872) (lf 13745036271623) (lf 13745036271623)) (node (lf 8929043885775664726162) (lf 114358336749576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 119311374549144) (lf 3227941)) (node (node (lf 10109185075051814371347) (lf 7895990176750040891422) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12752142506) (lf 15570763880) (lf 12752142506) (lf 12752142506)) (lf 7047274567) (lf 3440987)) (node (node (lf 352291) (lf 8855256905078282829868) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 1153030369411907652) (lf 40136939708425) (lf 40136939708425)) (lf 16175194343) (lf 900806791725080606)) (node (node (lf 59926403964965) (lf 7379562420672666271798) (lf 59926403964965) (lf 59926403964965)) (lf 44535388905489) (lf 206716105818216) (lf 7526983229984559317008))) (node (node (node (lf 900812294652559497) (lf 6715425574329711493144) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 65424633159703) (lf 972891877848776712) (lf 65424633159703) (lf 65424633159703)) (lf 6510321741) (lf 3424565)) (node (node (lf 47832447000599) (lf 864777995511398430) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 14497218640) (lf 12819292319) (lf 12819292319)) (lf 1908841) (lf 3195245)) (node (node (lf 125906229502117) (lf 8855401020266358947884) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595131529) (lf 140753998905462) (lf 128106595131529) (lf 128106595131529)) (lf 1657386792527921232) (lf 918829992434565166)) (node (node (lf 61026049777679) (lf 8855446061760190873654) (lf 61026049777679) (lf 61026049777679)) (lf 16175079633) (lf 140753999085758) (lf 7084333429808762830864)))) (node (node (node (node (lf 1597579) (lf 8855301925681393827856) (lf 1597579) (lf 1597579)) (node (lf 8781505959233624260750) (lf 8265105225299742343240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1761367) (lf 3514795)) (node (node (lf 25840603750407) (lf 918817892505059352) (lf 25840603750407) (lf 25840603750407)) (node (lf 101717107974313) (lf 11812503588) (lf 101717107974313) (lf 101717107974313)) (lf 1892581) (lf 3227973)) (node (node (lf 7895918115861830975622) (lf 7084360464600666636328) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1614019) (lf 118759068303396) (lf 1614019) (lf 1614019)) (lf 15906726059) (lf 3416479)) (node (node (lf 57727112241189) (lf 7896125293534955274286) (lf 57727112241189) (lf 57727112241189)) (lf 12249052440094493458500) (lf 16577880275) (lf 1080969474624847936))) (node (node (node (lf 9597689991) (lf 6420178589958019465240) (lf 9597689991) (lf 9597689991)) (node (lf 8855301943827363070096) (lf 1507355) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1108004270019068102) (lf 3408153)) (node (node (lf 6420178585566483398790) (lf 7084324430306089467934) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 499739) (lf 13960085584) (lf 499739) (lf 499739)) (lf 6778560549) (lf 3391829)) (node (node (lf 221203) (lf 8264925065921484406828) (lf 221203) (lf 221203)) (node (lf 12027736542807803314182) (lf 130856380661870) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175177901) (lf 864780748853870616)) (node (node (lf 3154485291) (lf 8265006135112823734324) (lf 3154485291) (lf 3154485291)) (lf 16040730823) (lf 7986798679) (lf 6420151563962208682000))) (node (node (node (lf 79791760605869319544422404) (lf 7527046284777389129752) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11363716799950764785700) (lf 17180983304) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 761931) (lf 3260711)) (node (node (lf 12013723795) (lf 7379508364282998194206) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 2097336) (lf 1564735) (lf 1564735)) (lf 7986798663) (lf 3440993)) (node (node (lf 1400995) (lf 7896071249239915102252) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 1044953873959944260) (lf 57729796874309) (lf 57729796874309)) (lf 16040943791) (lf 1008895937332641822)) (node (node (lf 1351139264859291684) (lf 8265006136212335362102) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 62128917192777) (lf 1007723) (lf 8855148803294062952464))) (node (node (node (lf 1663115) (lf 7896017195049270280216) (lf 1663115) (lf 1663115)) (node (lf 11437512780695877238806) (lf 140751984984072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6376054815) (lf 3408183)) (node (node (lf 87421443301523) (lf 7527172388865490616350) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564831) (lf 15571026024) (lf 1564831) (lf 1564831)) (lf 7584161833) (lf 3285391)) (node (node (lf 1368103) (lf 810743596075876398) (lf 1368103) (lf 1368103)) (lf 128107668906121) (lf 141303419347177) (lf 864790088998453300)) (node (node (lf 97318524510375) (lf 8265042170506912530496) (lf 97318524510375) (lf 97318524510375)) (lf 123709085556881) (lf 2105585) (lf 8264925050528321617936)))) (node (node (node (node (lf 4630585349) (lf 8855337954478412857360) (lf 4630585349) (lf 4630585349)) (node (lf 97318524493969) (lf 1080976068271833164) (lf 97318524493969) (lf 97318524493969)) (lf 12618104422856248672278) (lf 3211529)) (node (node (lf 96216999387271) (lf 963853888913047576) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107875993) (lf 130852890460196) (lf 101717107875993) (lf 101717107875993)) (lf 1925351) (lf 3162439)) (node (node (lf 18790686742) (lf 864783493069537320) (lf 18790686742) (lf 18790686742)) (node (lf 46734412161093) (lf 118759068319782) (lf 46734412161093) (lf 46734412161093)) (lf 62129722712141) (lf 783715955024183312)) (node (node (lf 128104984289447) (lf 1080959575597416494) (lf 128104984289447) (lf 128104984289447)) (lf 12249124504285802504260) (lf 2007157) (lf 1008918473160097859))) (node (node (node (lf 10134610055) (lf 7379409281792660979736) (lf 10134610055) (lf 10134610055)) (node (lf 7717953587) (lf 1769595) (lf 7717953587) (lf 7717953587)) (lf 1108003719927611542) (lf 3359007)) (node (node (lf 149538950225928) (lf 7895981169550786134046) (lf 149538950225928) (lf 149538950225928)) (node (lf 516123) (lf 15973351534) (lf 516123) (lf 516123)) (lf 16443613413) (lf 3539285)) (node (node (lf 10551960982613777399830) (lf 810742496564248620) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 127008023060679) (lf 140750777417798) (lf 127008023060679) (lf 127008023060679)) (lf 8855504637150434525356) (lf 756694358199435294)) (node (node (lf 11745468587) (lf 918833285667848244) (lf 11745468587) (lf 11745468587)) (lf 130855844004038) (lf 16577880279) (lf 684626313834856464))) (node (node (node (lf 110511187370119) (lf 6641611576436974796824) (lf 110511187370119) (lf 110511187370119)) (node (lf 16443154611) (lf 972868788104249352) (lf 16443154611) (lf 16443154611)) (lf 1007711) (lf 3457325)) (node (node (lf 1482899) (lf 8855247890182446678046) (lf 1482899) (lf 1482899)) (node (lf 4228309039) (lf 127556503011396) (lf 4228309039) (lf 4228309039)) (lf 15638257863) (lf 3539297)) (node (node (lf 55528894341157) (lf 8855337969871575646252) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125765) (lf 1044953874094161990) (lf 119310502125765) (lf 119310502125765)) (lf 1958063) (lf 783718705078321192)) (node (node (lf 15906218155) (lf 918834385179476022) (lf 15906218155) (lf 15906218155)) (lf 12396716465226405969936) (lf 2097396) (lf 6715389541134645952528))) (node (node (node (lf 11611021451) (lf 7527091320773662916632) (lf 11611021451) (lf 11611021451)) (node (lf 100617327796375) (lf 12349194254) (lf 100617327796375) (lf 100617327796375)) (lf 193520556818524) (lf 3522871)) (node (node (lf 118208171548823) (lf 918821191039942686) (lf 118208171548823) (lf 118208171548823)) (node (lf 175926223028284) (lf 2097368) (lf 175926223028284) (lf 175926223028284)) (lf 128108474212521) (lf 3482023)) (node (node (lf 96218610196615) (lf 7379517380278345973806) (lf 96218610196615) (lf 96218610196615)) (lf 8560262142083443769480) (lf 141303419314385) (lf 864791188510081078)) (node (node (lf 131403519221927) (lf 8265060184905422045248) (lf 131403519221927) (lf 131403519221927)) (lf 8855446076609772716176) (lf 17248952513) (lf 8264952072126085890064)))) (node (node (node (node (lf 1543577607) (lf 963849490866536464) (lf 1543577607) (lf 1543577607)) (node (lf 106114751766697) (lf 1008923970718318676) (lf 106114751766697) (lf 106114751766697)) (lf 135804250415315) (lf 3408145)) (node (node (lf 11745239183) (lf 8855446045267516456984) (lf 11745239183) (lf 11745239183)) (node (lf 106115288604825) (lf 14496874534) (lf 106115288604825) (lf 106115288604825)) (lf 1925283) (lf 3342663)) (node (node (lf 12416393367) (lf 918826688598081576) (lf 12416393367) (lf 12416393367)) (node (lf 97926681115941660810297348) (lf 129754721550444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13429734148749317144652) (lf 864770297789153296)) (node (node (lf 128105521160329) (lf 7084369478396991160372) (lf 128105521160329) (lf 128105521160329)) (lf 130306155323589) (lf 7852433461) (lf 123151745450051))) (node (node (node (lf 13355901063) (lf 8264852997332330070040) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 91268592222216) (lf 12148170899) (lf 12148170899)) (lf 123709622395033) (lf 3490079)) (node (node (lf 11879456905) (lf 7084333437505344225310) (lf 11879456905) (lf 11879456905)) (node (lf 94905178124558540946620442) (lf 13154844740) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16443547813) (lf 3490135)) (node (node (lf 12751986838) (lf 7084369473998944649260) (lf 12751986838) (lf 12751986838)) (node (lf 8486466154191170060422) (lf 1062977067757174888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1648379043718709350) (lf 819744752982736926)) (node (node (lf 15772016811) (lf 1008905279020630068) (lf 15772016811) (lf 15772016811)) (lf 130855441318030) (lf 16577650871) (lf 6420178585559972954128))) (node (node (node (lf 110512261243017) (lf 783709903683698712) (lf 110512261243017) (lf 110512261243017)) (node (lf 1098979476296319140) (lf 1153029265873731592) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 104576584825608356753915930) (lf 3408175)) (node (node (lf 47830433718291) (lf 8264961087021922041886) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953575599) (lf 14497136710) (lf 12953575599) (lf 12953575599)) (lf 16040911015) (lf 3342691)) (node (node (lf 88255274414894044026257412) (lf 8855355984270085161004) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107668906183) (lf 1062968273274765392) (lf 128107668906183) (lf 128107668906183)) (lf 62129722695761) (lf 1080958479508570156)) (node (node (lf 1062946280693907620) (lf 1008906378532257846) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14027432081) (lf 17249001663) (lf 7895981161854204739600))) (node (node (node (lf 1417361) (lf 7527136356769936703512) (lf 1417361) (lf 1417361)) (node (lf 135801968320663) (lf 11812388886) (lf 135801968320663) (lf 135801968320663)) (lf 141302345441489) (lf 3375425)) (node (node (lf 100615985488019) (lf 963857187447930910) (lf 100615985488019) (lf 100615985488019)) (node (lf 141300197744817) (lf 17181802604) (lf 141300197744817) (lf 141300197744817)) (lf 1049465172316979368) (lf 3277175)) (node (node (lf 100617059360903) (lf 7527136368864564609070) (lf 100617059360903) (lf 100617059360903)) (lf 5167996939) (lf 9445818464107209818288) (lf 918839888039215168)) (node (node (lf 131403384971431) (lf 1080969471202066496) (lf 131403384971431) (lf 131403384971431)) (lf 16309215443) (lf 3187075) (lf 819734302656217104))))))
set_option maxRecDepth 524288 in
private def p20524 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f3e0458139179e188431e4b75806e2dd2268c4d1028930ce06582469863144416342038072080a617c6790cc60942616c49d0b4d194633c865103a11afe35f84168d8712bc361458d8b1a091a1abc357061d144628881c29857005c0274491893a12442d34be58752107620e8462978712cc27d4baf895e0c725d6c3830a252e5611e82848e2312fc0b5468f89a61a3a387c3a1061d1b0e00c8bad02b9080e10186c28d2319ec3484705858e1bfe0eb850f8a1e1b8a201c47708061b3237ec1bf09451bde23083ba8ddf1444371c06d0385189e170830487af189c1eb46df85d20b1a347c56b09f5189e313868e8d9300d436446dd896a0c9a36ac2e702751b4e1728b948d930cfc24783268d8f11841dc456d8ada089a362c07500251b0e26f81848d6b0bbc0a0468b89ae0cfa1cbc14d175d05ce1cb8bc2826704b40994139825a04e20acc14302b1057e0a1815e82bb050c0ae4137825a04da09ac12d026905160a281728cef1a2c33b46418d16190231ac68b0c69189634586248d571b5436946a78daa1ad233ec6d50d4d18ce36a863286df19f41b740018d920002352c6f70d49188637b86208ccf1c1433344038e1e100a15fc70f057d031e38780c68d431c3c35045098e221422302c7110c0919b6388866c8cf71bbc37f46278dfa1aaa284c6e30a11123636f848c8c0f1b74246445f8d8e117a302c6c308bd100e362845e857f19ec15f40c78c4e031a000c60500010dbe3038000825304a41b7428986220a22192c02d17c9070e0a781c2830b05340c2416d829605b20b5c14b02d505a60a58168861f0c3c1924329861e0ca219fc311067d091e0a88246862b0c54201427f807a09fa01fc4e1007d2f361748bcc98530b14161828286c30d8418884230511309e1168b7d045d2dfe1728b7e975b092406d4b698a162da213fc14d04fe2eb2612c461086d308e1c083b69843101460fc6cd0d5f1c3c3574c1d819a118a18fc307063d306e263832e814b029400946e18b1212f4608461b8dc2186a386c557176d10b630b804e807f0c4401f842d067d1b9e38686e697b70e0423146798e2219e415f435989ae0d6234dc5f7060918ae33e862a8ad312c428585690a6d1876259856b17b50c9e187832681230cbc048861d0d353066230842e982f09541634c1587020eea1acc4b506b11c2e21384628dd71c2c3754c138b1a0b1a13ec27904fa0b1a36dc70d0db612320c3c14d030d304612d85a6981f142c29b435986b213ea606c307002e0c7a34bc4d10d2d1a360df82c68c2f185c3464c0b8252066c0334c0983aa0b1a603c42108c53016224833108892dde1878b768c331b2430c428989c200d419f4287850e0b0414440b981722faa30ec6fd0c390dbe0cf836f00cd300e198842e98030f9c2434bff8a9217925cec2ed17390186030811380060212088c113000a04425fec2d508da2f1a5fdc38107712fe6242836b090d2fde2fd84868caf1bdc32b465b8d16196a5fac1af03d9028e051801297e70b941404bf196c22d742ad8b5e8dc319f43704bef8192036a5f6c06b015d2fae035808497132e242314189829a138c0c446718e0a19c25f4c30f097a0ca25cfc2eb173d1a5e011869697cf001c2514be589a20cbe184832e86470c3c19146fb8dde1bea5f1c23d058d2f860a684df09452f4e0178bd28c2f1c3430b469786120cbc02686970e171c2c30a46b18e0a1ac25efc30f06ca0c9a5eec4a30b1e118a5edc4d309f92f6616982f48e071724305c60b0e050c76183831c865b0c241964bd78e161a5a5eaca8f1566063c54d415b8286056a018c03100c5162e2c5846297a706dc03880ae97a30bbc2f54bcf879602d25e3cbc708ed2f362df85e8979704b416c80e1026d2f2623c8bc785f2113e36986d50d0d0e5e17185f90bd2136c2ec850b0c050e461c8844f072d2f162328472978717e45e0c2e30bd52efe20b8bbd8d7a18ea5ddc3870a9a17ac16185128c07175c2ec8589096e128a300c6170002180c3004bb980de0e6c04246318e0a18c25dbc2ed0bd92ed617485e6976709141634bb1847a0a0a5d2c70b0dd5191638686448c97032c16346098c12192a0f7c1f503de0b1a308c64108f2184436b4637974a18da5d7c18909be138c2f64bad89c6061a5d5c14d03112ea6064810c974f06dc108820a97430e045d04ba58e221b2a5d1c1b704150ed61d883b515b92e861ec83ba973f02b40a04b9d8aae17aa5cdc5f10bde2872374c6fd0dd119ae308866a8d731c4435c46538e1e194a35ec60b0d791afe35f86d50ce91a4e34986c90c912e66277815316211bd60db82068a07135427d45018a02123c281460d8c1a1bd25cbc2ab04d92e561458b93858a083a5c8c14f02a20b1a5c7c5350bb52e36277856497170b445bd46238c1a188405a460f8d0e02d430786229713034409f4b878d021996387866486270c4c18a8462970b08cc1284b8387f610225c0c3fb082d2dfe11e8b7d836e0b1a309c6130d72105a5bdc23304d92de614b812a96ef12f419346d9811629d2344c6110d1117fe2ff86d90919198637b86608cbb1c4432e4b758192004a5b9c12d05aa0be409c8b718cfe2dbe38886368c7f1b5431f4b6d893a12442ed82fd81b2169a17dc2fd05520bea23ec12d08da0b5409b447b88fa112c23d4b6b85a20bea5b4c387076d) (ReplayFast.packedGroup 6 0x5ec1414c5d820a31722a7c2ed0a9d355608482849aa7038413646e58a7207b2290c6e50a413546025811a9a970ba42df8d4a9a9f1b1c2184d4d8b7e17b26a5c5490bd9352633f82fa9a1315545db454f8aaa153c6844d4781de028a6a2c51503a11bc61e68a188c1313a42a0815d0c121bc21c2c3850861350e2d485ec82fb154c0be85ed09aa069a32bccdb0cae324a6a0c33106e134fe1178aa88c070c4c3014d3d89de1c342d485ca9a7716a43864d3984562aa269bc1b50a7607b269ac08b16e534ce2f78b9c9a6314b42ec4cf78bde2b3a372ccf70dc934be2d48cee9a5b152401d4d2b86620ef2694c0fb067210d2693c317072134961e38a1084ff155c13f4d2383760b1a131c12d16de197413186789a43028c0a040a9827a028e05480a29a3f0b6c09c40a581560292053c23f16f9028605380a09a3b022c16d8ce69a370e0468283b69a332dc40994d1785aa1a4c66a4d1596e204e2689c2d305aa2322688c0e7022d2a260738a888dfb0b1437e4d0f913603ac41f4d0d858a097a050c0a10025342e43c89e301c6237a3d4c2410b2905a60b4825e8c6718cc34347a78f4e1ea4251427f85da33bc0db80ad19b22e9c13f820e8a270e1c2894d0996fa2e4412084a284c707a4131813299d716f46754d0781ae004a1c2c461076d0e0e1c18385038534165db846309c2163c21385c09a070bb42de85b90dfb2e4437e82c69a030b5416888de99ff05bc1374ba385da2e8a67ec241058d33ee249848f0b810e5e01e839699f31a4c5e54cf7974a14fa67ac3a315d933965ce8ce499e708ac55e4cf180e2070a677c2ef0bd933b62aa84a299d716e42514ce98d120bda673c46f027133961168abc99c7153c5d64ce181d611bc09b4cbb8d120bea5e7c53903d50c8619084c08a8f0cd41de45438a86151c25144f385b62f3a264c4c909e5323e2328408990311ac5c0432f80460cba5d7c2e91901173e02a8c8e8a1311bc65d412f8b9e1422063c12f018d134600c8bae805b00b4268416d897605b22c6c2570b19337e2ed85310a4e118c1ff84a2849f119c1e484788397093c0e54cdd82ea2fca66dc2cb05e5336617580ad02750cfe2708427067d335e36584768dab042436a4bbf977e04da66ac46f01c604da5cbcb9705e5334e0438138999b02740a04c3585ca30d2663c2ef0bd1310e2a48bd09883081c105806b1881179e17185e713de0bb44be82ef11c6201404582cf188627b423781390c7a18846668cc7090d333617782e311c60b3c176897d100a022c62189ed08de04e431e86210bce27bc2fa85e11999310e17185e713de17c46214ccd92fa238c402808b199a02d44f483c1070200ea621c2e30bce27bc176897d05de238c402808b05d2271c1678c4310fa03840998cd18c76333e3188116999b20144f88ccb879a02d2664c6230271331e1e080b48c47188c31e403b80760eea2f3c2ef08e2179a5f6c5350bb12f8630881388bcf0b8c47182cf05da25f4402808b13de11b409c863d0c42179c171880505da0f041ea83cb13e227a42a48b4b070200ee5f6803b076d179e17180b510090ace176854b0bcd077616882f282db07740b64271896e2f82137c271056609ba2c6c0cb0b191b0e32286c2998b0064257831e97cf0f645fd415b803212bc0ad400980122f9a25cc4b9074a0ca21cfc4b1073d0c8e25e8322865f0d1c19744f3894e0644279469396e20bda32bc6570d090c76349831c873f15bc27e432386c60c8a048c4b9073d00a6014809097c3142c5f04cc389720d8c1cfc39f0645330618e8617009932fe2368c9c997b0b5417b4cbb81c604d265cc175052e06a265bc2f7196b19c43414cb38202041c0094cb1889210d212ec25d192132be0de820a995b14ac29284a29957168c2d284a2995316b42cc85c8994f012405b4ca585ce042409f44998932123c2d340f781ee04fa651c63708f5328623d80b50c4b189436b4c9f88c210ca64ec13903a718dc23b41cf83a60ab40e74b55984a0efa5a5c3dd182929a65a58a69068e2d5264dc351069e29c25a6cb4d14be0d545a94c9982f20a1a64bc41d0771325620f846299270b2c6374c91897e05b2647c29702f20682646c33d077d08362ab8209841a0b0c1044c8b82ea0a1a640c5bf1901322607d812a990f139c2e24c858be2121a641c3a30bb1320607e828498ff13bc2e64c6798ce173263ec2e30be60c0a591cb1f0ba22c8a63dc2cd02a6094a616c5d70bb212dc616853698f3033463bc58f062931d62c88c3287db0fb45fb4c7387261154239424f8576093a638c4ef165531be0d781d098db167c635c2cb18d21a0417a82b505660744333c2510cce1952634c6530cca074415d8250981f12dc6074c018bf63002633c66b0e11314e2f882e90bb217a42f5852918a531961748c638a9217aa630c1b70426027c2ab82ed041501de03b801298bf12e41934c5d82f20a0262dc4ef0b9531662f8848498af01ec06a801284d705bc1354c558ce218ea629c4db0c051c1e353870698a31a243844c3f8bf630fa627c4ef0acd313617185f3060a312e0ed85d89893058412f4c478b3e1722622c3e9090d310e21d8484988300e40094c3f8a5e176261cc2eb187130f62c585a68bf30b8c2fc83048433086416f83049877039c1364c398136050261bc0dd0b520a1261ac1750409)) (q (ReplayFast.packedGroup 6 0x312c0588ce49a1703e40bf828684f309e40f74c4b85c62e442f48bc109b7153426d4215842a2af2287c50f1a15085610a80b118962e7411542158bae17641718215060500266c380090945331e0178062819f033c163450f8a1e343a618c00b048630c2388c2ef1722331a13dc2a3159d033e13d80ce84bb0b4412e416b8e2205ac25d85d4801f10f46b740098012003c05740cf819e091e2c88246828b0b640a240ab8156082210fc21f0451080607882008c4f312c3134d97924a054c4b44d95859209420d8c1b103a1364e0438d1a9b230b24165893a9b1f02c46b441db83b608aa07ac0a301ea004a5eec4e117b936361fd83170809362e2348d7a87530ea42c54d89835e0b3415f4d538466354a019c48f097600ca6b4cc4b0455348e22b8bca9a37346c1dd42938016036a10fc5d90bae0b846b48305042b0a4c2c68215043e348a0e6c653057e092c0e64bcf97222e261c08b89179d361e0068007015d361629e84e90ac935ae2d985c89a9b167c5c14d03894633ac2a985ec99c3164c2008246848b09141414cdd842205d417286f48347052c0a681a2850b090c1424cb78b7e1c3262ac0e3022d183e30782fa971714542cb85da8b3b0ba46a6448d8b3616742464acb87f6101a563c5ef18851b4e0ba86d2955719fc66d4a3f947e30d254ec2d519b528fe1628cdc8403090c66e4071840201c2135c5a904d509de13b82048d37090c163425d996e2e2a12ac2d919c10516075846f04da315409b40618006070a013c71103bd006e058801b04aa051411e82e5058e06f4042802704b6176c298864d0e19009e12a814505ca08f401381750506018412f81650c990186172823d02ea1a6c14140278162006c12a814505ca08f416381bd010a03640b4825d18fa2aa4548822f00c215e40f780271ad62b1a34dc23d0b4a19361898d02899b301c558414584aa3614266825b028913366c28aab04aa0bb400d869b03162aa40138145947e176a013c38b03c2092412b825d0ba207bc1638a9115922a740f881f3095629dc56580270a0e13340a2864d0dce191428f815d0aba006456183a1157d361612a801b016202145f5806f04b3155c12c4a438e1a16a42e4469b8d36036400d80b1054a34fc55485ef00c302c42ec8d310aea01845f58ac3148602cc53b469b84aa0b7e2f98b9c84370b7c10d869a9b0317bc6984d1b877e0cc41fb4ced85960742543c0e1150d05a60b485da95572e7412a4a3f874619de2ab8d1a807f02b466c83810aae1c341dd8d5f07b200fa2a8c3311a9d143e07380e11209132e24e84970b810c7633b87088533138c2e04207829e053410341058aa233b207fc10501fe004a12ccd05077d095600d84cb04aa08f412d85db0a1e1b7a12ac01b099602c414c8a3f0456036412482a50316144412d825904aa176c55c8a8f0a1e0b1c2f085df1576170c5598ab1033e11246028a4106d20ef45f580150716176c55c83a5074612b45558aaf06a20c740ae4a3f899617bc28842998996006c05882990be60b8c6c08304947b292c51f818f1479360e1c480849b03318c114451184b6175a038c0710a2106960d284e70acd331e2ec8cc70a162f4261dc5b3187534862008462979f0c4c69044cb81622f3c00d84cb0bde34e25e7c5f309951e660b78bce8f2b1e543cc8012818f08e406344cb81622cbc00d84cb1a7134b61c083a30075132e2ec8525099634c42ec801b016202140378aa90aea34b26abc4451505355635086af071e116c2024c5d85ce31720b4c25f097605a2019c1a3035600cc5d54d238a1e0b1a67bc52d0bb52e96024811a89530b8c2544acd847a3552560c38d09a11e361e980b68d8713b42b346018b660fec07584168bef1804027457d896e12cc2be44a98bee318a0afc0dd022d006e00d85db0bae33dc254829d0a662e3c0b081c5049235c455c8a8f04aa0ca40eb8aab058e00642ef8abb0b862ac45598449180a06640af44a9803635b4554401b8106096c254801a8c87312c55e44a999ee0ba45c883130d85006e00d85d10951132e1778b91198d12a66258aa88037006c2ec82fb0d0a188467b8161031607141248be9157e2aa45488ac904ae0c1c254814302b23024321864705de177c2f08ba50dd22b3456584cb0a0e17fc2a08523071a02d404585ad11bd1b0e11e8d5705d2348a00dcc4d13ee35fc50283cd01b227f43c4878d19ee05840c580b117d22afc5618a91158a035c03d831707ee1b0c1ae836900261a645608ac70036306a6aec4d31ab935fe2978d7d8bde17626bdc39308b61022381c7030d05355e174823d0b4a32ac6758d569af316cc6bbc3fb177f11bc5df4d75836e08440ef4d658a9a35926b9c4e7034d35c612d8d6c99ef036467b8c4d1ae209540eb82c705d20a926b8ccf7027b096c2ed40f581ea04f26b7c331086133de5548cf705da2df412b8d6d83b6176a67bc0b1189a2aa467b822c9ad7063c54e4cc7998e2f4426dc4db0c05057e1a0815e9ad30b841814d678bd617a42a68cea9acb154c6554d6386660ef2530c557041d0c961a28a6082bf2a6c5478aab155a0c9425786990c8a057a6b0ca9b14ea079c55b4d5f87020efa6aec4d50bd9356e19883b686db0db42804d438a72350a6acc31508c506ee0dd85129a8f04fc6a38140965f0b8c1814b2d965e2cac2ad8b2c9aaf) (q (ReplayFast.packedGroup 6 0xa6c43d880301162c6c31e86210cc202d401d83cb1be2251a43dc16b13a2074c4f3807f128e02044ee85f988ce0e8e1658bfc853725ec14d83a3100602044ee816b13a2251c16a85f90c4f1b5c3448cda8bf3074c4f3846708da11da1d1c94702d6274416581d313ce11b416a83a313ba0be433f8b6f0272021c2ab83811a0a357a1d1c94702d6274416581d313ce0b861e584671b7d0a6e4bd816b13a2074c4f3807f010606dc40189dd0796119c17682c71b4e16340438d6d1745074e62c877d03a6238410fc2ef063d074e4f0816b13a232141d185f1078221ec2ec8cf5087e330c4ee89d5062e2b6a0b5c5f302d5064e0718d5682d72cbc0e9887b05360a7c4f089a51222167c58384990bb205ac25b8123153213f4527819315f5074e59781d313ce31144018485090e0f844ea804b149e302c2fc41d3822a11c40e9821f10062bb41f2844915ed087e10f88e108da074c23d86cb16de2c6c5ce897a83a7087c47081d310062e74170897a83a70f0410f88e108da02044ee8467078627540e9821f11c208644bd82db08da1df409c8cd5026e021c4f280dd06620ef436384db086d0b8616d808b197e11944f0426987b6121a10fc2690be62e7c05882e1060a189c10f4df988d6359a6fbc46b0d9a359a134c269100537d62cf840894eb16ec2db84a2889f113c23b403b835e0b6c0f685390262071405881e113a208ac6fa813908da279c53a8beb07020f6c01d4df596de2aaa6f9c46d163537c604189dc9b170fec23a8c1f08112f461d88bd087470e8c31786391a3e279421c89d5190a046c02583e910050e8e35086af0be232142eb85d907820e8c2cb85151b1627725d1c557174518ce08d863305ed37be16a8ded99a204da6f5c5f10bad17ae2f484db0bd535de0718d769bd3154c2a684a299830854393461780ae004a257c01706a20084660431f828204fc189c06b0625007e257801f0c2e0c7a6b3c46508ed2dd61fd846b08290fbe1f78486961311b458445c1870e15341dd40bd817a2faa25cca550b810ca625c8329097a176a189c31316e9090618982409a0f0c4c68340ff862603fa07ac31301e9340e1898d0281530c4c0544105862604126b2c3131ac9150e18985429a8f0c4c6a34ceb8626359a052c3130149028e18980a281430c4c050454f8626153a37ec3130df9337e1898cea840f0c4c1034271862609c262bc31318ad32ce1898cde995b0c4c6594cab862632b2629c313195501de18980768c2b0c4c6294173862605ca251c3130945004e1898012865f0cbc30a401f802a007c0274de79b121a02061c19b018537961ea8bc89bc7054c0e74079862601e400946c586261b12351c6b10d4537861ea8d589bbf0f5423d4b0385d217aa552c0871ac129ee5528b0303ce29ea63ec0e117b90a361468c7c985730ac54c4ddb8d56338a532ca5f1bb629926eec3db1909376e1a28a709bb317cc2ec4dd78be62fb26ddcdbb08f5326e64d8b4c903b11345df4811903a0f244084a5b869a296a6eac6a50da1374e2f78c6298cb17bc6324dd1888a2bda6e4c08100fe37222b9c5d70ae6176a6e7c5d91a62373629780849b9717cc10a4c4b8be6312a6e4c5370bb103de17780f69b8f08cc6e2c5b3028904d604381349857293c0c68aa6981b037423e4bdd88da0b645844bd785d60502192c3530649125e24784970a6d2a3600e80b306aa0132492ca8d124a13b448e4a8d89de13c4508431f80320c7a061c0c300cd0cbe5eb832e86230c445ee442d885a303237dc3531855193e37d864e8adb0c042b64191947a064c0c88a8c9b870b54164823305e6078c33f4277858a09da6e0c2f9055a07b26dfc2d508da2f226cbcd971389282e0a98b0c903b282c40b83c31039282e1e883cb141520461e783d5102136f607082d914b1120e1f084829b77158c6dcc60d0da136de17b8db5889e11ea6d9c5fd1a6136c62a983b6975b149c5d64daf85920bda6d6c5f31799338e23584768c0311bc3004201852e0802620c1bf19c5081e1038c4083970b340e54c69859a31a2536cc0506e6112252eca5d069e29b26a4cd4908f936960458da49a3f0b5466a4b1b8116347a2b5c5770ad60ef2584cb0908f1247e2338465123d13060b384c094c72c6c52e8a6314d936ae1c483b89ab311ec68ac44f05f5002e0058084968b052c5a24a4194822acc0c88a9a86670ccc2724b5786a62d2258dcb1b169e0d1c5ab4b45829e077a531c34514c52c6e1a6835316892c66233846513e52636233846513192c563e28c9d10092066233846510311a9e3538686848332ac2ed423f847e09046ac4b1382962c4a140c23d05d20a02589c14d03412c2e16d897e848b0ba42dc8244961318dc09b4a5988da074c09b4a5785aa345252ac23d0dbd294652b8a51031e064c52a4a5194a206445844a5796262c640c68a5894a72c54529818f0326295a529ca5303222c2a58acb1514da063458d4d4996de3522381c70305f536a65b78bca9b4f11b416a8be09b4b0b6c65f4c9d88da0b5464e4da388c20efa6d0c46b178d367e235841283c70b6c09681e29b3b0f143614d9b85ce333204ec09d0d6936662a6855305c617a45c88602852b0a5463e40cf819e04ea607c5d7181e1762687c0e319a23352134c2e11999078e5b7866d0cf204cc0f1826899cb099c0f54215842a) (ReplayFast.packedGroup 6 0x1c13340a5800e0292051c0070145028600380a0893f001c66f449b800e32ca24ac007195908760038caa840b001c62941db800e18520e5c00718ad05ce0038172834b001c3014191800e128a009c0070025054660985d6801b054c0e5400782a200340038b9082a317bc0068abc829f15e42b885d8829b2f2c5b88b6a8297119c5ee410d8592076a008cb4d19362d8c1a98a6a801b00340a881a4801b00441c0800d07be02ec5c885e1077500465138b91093600340a8821d0bb612540a78227032202c40a6814b17d2004406081a717860d040a5810d15922a4455f82051585053e04f814e892b01fc006421d801a127c24a807f0a6d064605f800c82a300340a6814b02a2064405f8c2a8323003405f8579032205462f7800d044608742a4875702a22c120a7c14d029e0bb453045fb96d6038468c44838a922d2a0bbc46d1a6902be21f8482801b003405785ef1b9d058e0b18d74815705dc055449d8016036a216c49d0a6d0f5e6c4866f16f508161c68ac10aba0f5a00bc017085901de17281b7040a05fc34d80768bd7021c06e8d4e89e70b6460544c98592345a192c34f064909de1608276895f11b427944ad8bde2cba18fcb91063d128617689e0874b0b0c37e41cd859a0732131c2d704c50d66169865684bb0b2412e42ff85d2340a019c4b100650bf616c8d5284cf0ba46754265976e0a6c53a41f987020f7c1dd41e799ea17620f2c70d0aae0a6c66f41a38be217aa0c6c2e3058d05460a68aa703ce2af405d8a7c821b04342f081a4821b02bc003810d017e2932086cb0502962a5c0f280af000e01fc0868151093e126c24a818d0346001c05780bb14f1068e0608aeb034614dc57e85db17d22b641c684ae834703045758015031a07941c581a3095e176c57e8ad903f22be46bc8355151a186c26441f997860d641a0869715c5079625584ad15fa174458041a3871602fc1d28a4d15b20634257410d829a2a9c2f08aa28023176c24a84a105f9001e1778abd144e02bc00385f1029a2a6c16785e105da2adc3b181e701020bfa003cabd000e053454d82ed05d2177c2f8873b0ec22aec3b482671a91001e0a68a9b157a07e416780af05d2177c2f885e115762a9455b81e5000e17ec39b4007945628b40a68a9b000e00440d182fb0cfe17ec39f826504ce19e453f82c9021a0a7439e45fb85f619fc5b78a57026611b4133877885ff1e3c3a187890efe11b409c8637049d0bf609e85a683f3052c0a6818b147a2f520d1c49b092a068c589805d09f5076e16a869304a90696057849f092a3722057cb9105c605440d28bb517220bb46c38d690bc202bc38b41a582a22ed438a8b91000e00442f88deb05da0ba42ec82fd03b61c640868a870e2505465c882e9034a2a8451381510eea17ec3c480d90e5e1e042328bb51b7a1d0a0d2c0b1001a176c0d28cf71b9906962fd8a2702a21e245c8878f07aa0bbc1768af482a32e4416785fb03f2006c3b882c905f21a043328151034a15cc2cb81fb05d21de20fdc2331b2906962f78abc82a32e4416785fb03f2006c3b882c905f21a1430686210d02127c24d849509421e9c5da874f025a07ec516815101061e540d280b682a3006c3b882cf02a21d743bc82331b120bb43b441fb8bf62ed40588cc11722289c17f82ed04550696022814d02962a3c54d8b45031a14540d2875883f307e4058800d03f635fc04241fb9b0207e65c885fb01622ed40fc864305fe07ec176814d1b0e1cec2f08d6083f72e4417681f901061d9c058872a83f32ed45c881f90e721d7c1ea8df105da1d6a0fccb91144e02c43908abd1b1e35a40fc81fb0ed91c865c882cf19b619fc5b782ed02a22ed45c88a270bf602c40a68d87045617842ef8a9b1ac22aec390876104ce11f26b4cd69157937f617682c69b1f127c24a85d90c8633d429b442f88c20ecc2174af58ec637c43a14795800e00440068767079a1e5253dc2cb1a691e6e21c84828bf717c405885fb17220bb43cd8a271b1d29ce12d82a2944f0b8c5c8479b8bae004417e80db0a222c9217ec49509420bf23a9c4ed175917ee2fd8af48e4f021c05a42ff80fe178417f80ae8e3b0b2417040af829a001c00682ed0bbe0ba4057872101061c743c487690ef21c9c53d808b0036289c539877104ce370a38ec46d0e3a1db43a98df10ec51db61e08c150ecd1d4e041872a8e431d0c3a987151bc21d3a38ec7210e391d9e1e583d50f351cae23687211be21db46fd87668e431cac3908dfb9a2a093a6f8cdf30c47022c3114db58116295a6bccafd15d6157c57c4c4389de2eb24eac28f13a92fde2fa8c4287eb0fd45fb4d579a2a338a0c8c14d02960642682c3cf1b6931462368d66981703ac6bc4be781c2045a5dac2ef17212eb617b8c510b952a8624a84a10b4d28f624d849509f906460c88a3d1542063454a4ba388de038c6f74af5801a30fc698808495072bd42088a828e2f08ac0a68d610e2d2e261f084808dbf0b2c5ec444f889e0bea0a8c14f02a21b7a52bca5705f52cbe29285d8960f337c5da49e58b7617924f0c54b0bd927560ba8bb092f7006c40a494786622f9a488c0eb0b660b645bd487b8d2604da3bec38f08b6101a14dc1bf1759087e2368d151acd074e0718a5881370bac04d813a807700ec470877d043d05ae1778b888077074c4f3816b08da)))) (q (q (ReplayFast.packedGroup 6 0x1bc61ea86f08e631cc409985a90c7a2dbc2f286610cfe14e46e0473185aa0384099863b16de19c433f8b968bf70b542fd47298a3a0d62392c0870e3117de00283148147028c2fb448d814612321b7c0a306dd181e05186068db7028c36d45ff814617fa000c0a300011c8e025878c8e3f17d4631471795b611fc56a46bd819e33ba25cccfd09710b9e1ea83cb143505066dc8c4e827f111455840ff9be60f5465140ef89de319c63d40a197ae04fc07780a080d70b9c07f806b0281174e2e987cb0e7a174c3e58c4b10162094563882705de35641e48bcf103519061698bc88ba71904412846d0c82209435e85f31016174c6bf8827010637ec40d46418c82174a35ec5d317da206c6bf8827049e1b5c3448c4b05f6202a2e9c7df1896202c2e9846d0d79174e625880b0fbe174c35ec8250be20c7c2ec87ed0d6714541ac45d39896202c16a85d30fbd1a9e2f88abc8ba7336c2e986868d4719fc5b78cd30905174e35585d28c8317c432145d39ace207a2e1c5ef0bad15ae1ff87a88a4b069423184b18a1a1762250c38708c5117e2df84a088970cc41c083d9076d105607a8a568827080402a801288172e1c0fd42198be60862201c4d5061613f21d0c3a106510ece07d8382872b015c1c1438f8702118c200833d070701f400943578bba136a186c61b06ea0c2e25984b10bb5088e4a3803700d6004a0f3cb7718be176a09bc2230b9d028e0518717026e1e940f3845e860f0a5c5d741e78e2e312c3c582d5060e079c225879f06ae0c2c3b980d90e6a37bc07080dd056e1dea185c2c90b3e102c17b41e78e2e312c3c5830b03cd0af62df82bd0b390c2e65d86b6855f17bc2ec85250a561d3a09bc13708ca312c3c182af0b850ade2ce82e90b7e295411e8b950516096c26f81ff171e0e0c24d42af9b021e846f080810e4904de62582b7055e0c2c38f81370ede0c1c1c7846d0e8a2b1c3c883d5061a11ea1c7c76f060e11dc186c6cd0d5e0e3a185c307061a0c2c1098745025a11b4201808108250e3e39d8782857b0ecc21b4137842603643a2873108da04dc6de8477057a0ae43bb86cb14b216fc1748a55047a167432e80dd051614e40b781ff03d61d92157c2af08da084c17d8307061a1a0435784070e950ade0518c4b0f0a084c3a6846d055e11943ce416b85de16fc5664137861a0c2c096846d080503d60438946814704dc0b580f506ae1c5c183838f01aa0ca4051812d14761d4409080a88147035438b82b708de1d4405186b4871f1ab40f3c717060e0c34203879e81eb04dc0b580f503cd0c262f78bfe83cf11ac183830d061203541ab83290f26101c35686b9082a0374183830d061602a43a4812d03cd03d60b580f5072a11ac183830b0796119c1c743958e46119c183830d0e4a101c3578df6856303c407c861481eb04dc0b582b106520d5c22f86bd0dba0144183830d0616101c35986a501ea1d242e9839507820f241e185150eaa1d1c04c85d9066a15ac1b940f580ea03d21abc7170b861e7c2348796856f0c3418582b70c090ac60b582b106ae170e23284670f250d5e0b582b108de335c237812d061a0c2c1ab860488270ca45194357860e0c245198a3506ae28da15bc30714650ac6237812d0e2e0c1c186830b0f3e1e5c1948469080e1ab40f3ca330c0905ae040816b1b660ac42358307061a19046d987250f420f542f981e685631c5c6e5872882d71c5c158878b0e2e1ca415b816b0ea10ade38b830d061211bc00d877305920bec69a867f0ed61ae4209870c85630ac438f878308ca11ac183830d061236043c883d508e61b2c36686d10d721abc3068d9f080a165c2ed85150b86159a158c2b71b020ac43d042b78562378439242b188d611941574137826e1c5c39a846b0e2e1cd43518732855f0c341858477056e1b2c15882af0c090ade186830b178e0adc15c8402871f11cc6ea838e826f04dc35386bd84261d2a353c74318961e0a09bc137060e0c3422f846b0c83119432046a388ca0c1c18686419ace1b34357840688bf1c5c1098750826f1c5c186830b025a1d0c23780e30e6e1b0435e8641026e0ae422f846508d21e2c3cb85f31b02020410a87288ba70c1c186830b08d20c8e1c786a3080d024604883230ba5102e353840a8e77167c20547178e760c1c64285f10e2e2b6a209c5a908251d5e2fa8deb0bb212dc292874f8c362ffa01ac03500c51d0e2378737177a347a39fc5f118891cf639e86b481eb035407a473d8be22f44642431f85da068a148c23d05222eba109c2ef063d001e1098006896b350425a83768e770f84642473985d2068a39bc30d0612038c20a440b88161134206472f8b2e1732395c47b0c4a329a390c72116a60d1c5ad472186a60d345a346238c462c6a36ec0d50c290d9e1b386dc8e33084461a40ff81fe04fa38bc0910bb11c563108ca68e270f6c5fd46fd92f626ca362c08307ed1a5e1608b928cdf01fc04084970bb101de1ed8c22800f001c03b4265800e09920f2c00703c90c4e00383128caf001c5834617800e185a31bc0071bd1186e0038a7482d7001c0b544db800e136a0d1c0070345185600386c480f3001c03c4241800e0902301c0071a0d0c46003831081ff001c07f40f5800e03d217fc00705fd02a600380a8820b001c0824571800e35922a1c0070a85128e0038d4684cf) (q (ReplayFast.packedGroup 6 0x1a4616481dc8cb71b5c3448dae8b8f03ec2e3463380f6004a315c40101b518a6232846711ed185e21e8d28873f35741cf45fd87862f122e3c0f3002515d619c8370892b10f424a45418c2e0dd224ac0130c2e3222249c7070b9110b603d8602815302a403d849485bb021403682c70b1a30cc2ed84930859063600c85410bfa373c2ec85d700da14ac0c682dd17663044181418d803215042fe85d71b9e01b42c6818c8a83174c28d82148a7b11c46e8451b8be60062159c49f0565123600280da82db32440b685da84c713b419f401980323004131433f8b3e1732131c019063e098a14fc4e706f1098e00c85f11ad1094e2d48702805714341dd40198056280400c8ac7120a094c699899884a735fc4b282d519b61a043298c930a2a35f2121c467062e11d40f4cdd5072100ae0158d81003100ae01580191afe07a42e9423785962f1a11acaed0aea2af20f4cd3303d20f2c4ad898f05962b1c16982f916e20a7a0f4c21303d2256c47c833f131d07a62338253116e231c2f780ed8d661762069c1a509c22fac024c08500de0efa015c0191b02174c4fa85ef158e23a42578242803300642e9801b138228945008049022a0bec34086850d06194c310860d0c1600ac4cc82ed0e1a155c2d480ed12ca07a41c08463143e181c069859f000a0b1c2e3804f035a021c676855f016907a600d89c105f61a0c30586850c1a188434086a10ca60b2450c86f10a3a04ec06780b7016a159c2b183910366007427485410dd61bea076c5a90032174c5128083036e1bc416380cf04fa248c10886f48057084c48282d50036270417d867f16de1a0c305865d0d0204b416487a3022a34d404584571a6e04cc06e851b010625940d78d8917ea098c0f48231046e08d429e89e302de00ac07682e9051618a431585a90db6123427585c68a370bec3428621199628620abc51b02ae073a304c15502ae0002268c46508ce284a262cd1508f10b9e28e8392819f13bc6278b8b0b8d00662e9821300320f541738a03120e259c16a846d05960be43438a210d56359a00cc0cf0032084c2628967120e0b2c6df8465144113162e98de10031013e0278c14867f0b2c0bb42539b4e36fc04582cb1259033e06782ed0106006410985d304a6029c6f0871c819f00642e98213010637844838a1b1336119c0458da68167359c50940198092084c50181150ba6033c4a780b303c2174c474870d0aae00644fa838108c6181c0028ca1010e0eec027cd5f07b20cfa00cc46d08ce147412786cd0da2194c35086210c1a073c1c98391016a02dc2b185671b3a313c00c837d011213a402786eb0a81090e5ce8982819f084c474846d1406174c05981b705da020c16389f5049e1b2c5b780cf05b22734121825385da06dc163870d0aae09f4052820e819f0bb41638139010e1c342ab827d041d02ce474846d0e66260a024c0b31402174c024889b0036270417d86830c1618c434086af0cca25941668a25019e0f3412940cf8166174c50080491136006c4e082fb0d0618c434286210cfe19b438a8923019e24146a880b5141e021c045899905da1c342ab85a905fa18244f140cf8166174c50080491136006c4e082fb0d06182c31886850c1a188434086af0cca194c4b282cd144a033c129ca1f0b22167c623873b046e08cc12985cd1aa2131426886910b69033e177851d027602d42b181ad010e14e435e40b3819e174c02482131ab20f5444e8967120e0b2c16a846d14ae02cc31940d185960f54233851d0e32093c22a83930d521a2432d80d08e330b2c36686d70ca61a24068c13b056a336a067ca030092034417685d307aa253c44180cf11d211b423d8ca10e561b2c368808712322dbc3108bcb0e46155c4e689ed0c1305d410781bd17420212067c3d5110611ec36686530c121c644d682cd05da0f5409d8ca1035a021c067870c8c130f5423d86d10e2a183436686a10ca6078412486090e3300fc4fa460987aa119c28e82eb07260e440e785670ac60df400c860881a3280c024894f130606bc2e983d50e8e11ec36686530d5e03444d682cd027627d41c0846307f227ec28cc59f191d04ee28e81d081a3253c2e983d508f61b44367860b0c1a1b3435080d113ea0e043a585db0a2a14c429385670ac613b429c89ed19de0f641888c2281a30bbc1ea84670a3a0e4c650856306f6021c29c8463027633bc2c780d1062901262e98743036e020c28c889b1402289437882fb0d0a188410980b5016e021c024892304221c64088850f14fd1c764838a1b0e3a270a28cc5d305ce1d0c041874f0a3237844fa88e908ce11b444182e7036e11e43678dbd0c622e9465089cd0e4a24623a7c27f0e851d36299852903211d0e3a1813e8e8f1d1c2e9474b8b2e15c469785c88e93090c06d47438ba6084c6b681d50b2e1d2c1748a55181208c43a48a010e86270239bc73705f11d2e0888a730e92143c540474985ce14646f08747930637c447441b9851e08f452a8c5d0372180a2c8c59f1b2914666ac8a0285d713ac28c856685cf020c173429985b204e213ec27d0b220a62050c2eb01411d1628e8d9c8e870bec39bcb871b29098e0d7808b05a6098c55544a385de128a14fc8f91be6263a114c29f04511cd606a860787021c3463b84628003000430347339be62dbc3658d6713f5184623686111be5) (ReplayFast.packedGroup 6 0x87411a414b85961902004cd590011005643f8bcb13910026004814b096a00544bf885b117e119c23684790d962dbc042800b179601b44ba8a5501b50056004814b096a00542ce8d4b0a7208ac1c28225100e1b641d88aae844b11b423384790c221b443ec880f0c1a08921c2c8e511da0e14457414b8012052c4bf885b117e119c23684790d962dbc5e58975179a16742f78539130e01fc49483858a3a36ea0a5c0090296129416d859d0b7e2f342388b190a82296404380dd084a137c1c244a58b3a14e46a588e511da11ec368860d044a01fc457415d857a118a0a5c471029617bc01b414b801201fc0ae84a513f227440a58886894b11b425284a70a7211ec36586d116de18345e5893f044a27220a5c0e10295129e23682db08f61b2c3688b6f0c1a04e45e58087127e2724246851d1b3a271a252c46d05b621fc4268467049e14742a086d1010e183411285670a721234276887c891b0f94695415d91ca23b4457851d08ce057423d442587ca0ebc65843e388ce0626232888e80130024563809d194a1ad40c4803d17a100261778ccd001108d60e585a50ba9089628e856283530cc41f284e482bb1b3436886a10c1a0e4c2b18d9d06f614e447183e51ab5044e03a807f0bb2175c25b81130a6e0e1c2a684910c060264646411397fe16dc246406386520dca00ac1a9007a12d42a48bff13ca16dc00a403797fe16dc2a489e5043a12342ea857d0b4a0f8c01b401584f6092457683e30a922c142ac8abd046a08942bd8bbb15fe062c57d81910a0e130c25381650a7e2a64376864502ba00540898063149d06a625a822b007a2af20c4c22b155d00f636285ef0e6611c43a587210662177c25a8707010a10942608003071201b41b583690782062468d8a4108f614e42a685530bc21b441208c170c1a14540d4891f0ac6129401e474b8d8a1ad23a3c54d0ad209023a1c33106e60dd41d883ad192a33ba390c5ef0e411cce15185df15511c86408847107ee177c55747199aba13ea383c11317511b1625a8bea8bbf12d42f7822a8b1b128423144fb861613ea25ac0090b1a12d45e04595866e13f22c6c009096a366219bc33709aa10d226fc331098106260c48bab09be2d52212c331086a10946b745518672010a289c3b90d8e0af2260c3bd0d8e1302272c3bd0772177460c44c18bba10da25ac5f3001112c65878b17031e2caa252c90d0c22229a250cce1058d1236256861b032215142f244318aa62792160c2c115f510b64c38df311d910962ee8da28847272c4e48317138d10862a985710ad618dc3a684c0880314e46c9429188460a421eec61b0bc90efe26b8434870b11245734333820a0992192c4b103490b061a28ae485230e041ee83b68447152422541cb8bde1c1a0ddc3cb0c2103f61698dae806f0a8c017c4491589002601b802f052203f42df84711a96020c03d80d500260cf421a843d07ee0022064c1b71bf902a616a8dae805f35fc01b80d9005e0cc401b843d01ee11c40548d6f086a100412380c907b20ca439283570c3601ec1858430819335bc1ff8331086a15441c285e30c6e0b1c5e984b4805f00bc06c8036805f11c436283bf015200dc07b80831032204400483290e4a0d5c30d807b0616129421183bd010e072c01780c880131c341df803701ee206440883290e4a01ec3a380d500260cf421b84610d8e36c40438009005e0c2c064c325162902a639d80368073296416a82db0fcd00de6bf8471006e02a42248c05007216fc2db85bb083e14943a685db0b1a29cc2ef4039886e11841ff84010c5618cc38e8c8d0bda356c01c82c306d20ccc3a68513048102a601b87211ade10b41ff862b0b760d5c3a681bb048100f623d8dbb0dae32ec4074037806e10842128471180a112406480db06261c7431983bd0bda128401e83690582139410282410b2a1d3201bc0c90e660cc411185491a960f8c05483bd006e2ea2111c0c9044616fc2db85bb085602a45d4848d09421c62111c733066203242388c031832088c315871d0626346a399c7210bde2bda390c47101060fdc4088ae68a8311b45f045218d8e10da216c433085a18aa1dfc3bf0e661c9403d808306521cec39084a5086610d4200833d0c651296041873b1afe11c40e285b70b760d5c30d874d094a0c2c218833107ee20445b08b5f16ba2fc428384c30a4110c61c2843107ee10042a04721877e01ec3a183bf0e7611c43908d7f010610f440883f7086e153c363474787fe10dc3a1c33d01aa004a390cd7f01060efc21e881108e20fdc1ab84230e411cee07d80f30c651cce06c83bf88e20efc06d862b0e0e03240658463057a0a8c56285df980a10dc2ef8c0915511cae1858a6c8e4b14a424885da877f1c742ce8213010635fc1df83d507961c0c01d88fd112a11b40a647218a9e0ef21dfc47b1a2a084c0418b1908f61b3c318871d0b3a035c319833d0a9e0efc06e8117106a2f7443a471d8ae2154c2ed874d06ae15aa1dfcb55077e16dc2dd83870e331d34120454f810e3282103c0d7036e0bb45be82570bb635b4299810b8a9e081a081c10b0206004a383cbcd04f51c0e1ea83cb13f11bd634084530d5e1462216c435067210b2378c23d05150c96534832514b62d0a375c30b0321189623d8625016d1b6e3908a648d7b1d342ed459587fe1652354c3ff1805))) (q (ReplayFast.packedGroup 6 0x2461c826b02ce239427284da8203040426d445f881e01fc1304319879e27a2083c51f0631040622f8008815b02b441c40b982ce002428f80b8815b33642ab80ad1a36040408383890025059e0048b9f02cd05a61688ce882cf059c0b4826b106a002426184b50f5620b40688d331081130e0b3851302d2210413588350012318441682cb196e1c342ab84cf106616a441b82d10ea5129e36685fc80a7014c06241698a2605a425a800908e22fac042806f05bf155c68d426b85be00220b4c1670a26312c261846d08ce002423c86d10dae183434484a704d632dc0b4821705f6221c42684df108505a623385211b4e021c2ab80ab85da2edc10580ab0b760b140df82a5040a05a2290c46708da11e4368860d110e21d442682d90a3a313c2a08843010e155c055c2ed015509ae00484c31896119c23684790dae1a24368860d0d9619b4290888710d2213428e8c4f09ca21d4119884305b2085c2a080870aae08265db826b0411148616a8a9d1b5e2122261c00907860f2428f888c86b7348406d42e185960b82112c23701b5059e0b38009044a130c6258d33079612d423384710a42150c28e835a8a87356447645219ab222ba261c22502ce002462587c31a6612263e7828387923562112c167096a119c004846d044a0f2c23c86cb16de2f2c62585130912130c233846d079611e4368860d0c421b3435084710505130e1e58cb71ab224fa244c46708da0f2c23c8cb7098508960b384b508ce002429083c90912089425a846708be36f410c4489879211b4233821b091211da290c46d08ce11e43658b6f1796059c25a8009189632dc10c422588da1f8c112880e843311b43fd82d5043112266d684c2880305d40d342838a3a0e4c05a856304ef0dec20042598d9e182c368860d189e13bc28a853e826b05d4645828301ba04d413b423785ca2f8a112c2d5046d08663eb82370ff5059e004822502ce34cc244847a82cf144c36b868902ce13946ac8b6b079200ea0b3c4e50432089400482590a26059c476425988ce1b343508d3311da0f2403f88af0a3a0e4c1bd809f04b1024e049809700250896233846d08ee0894272846d0d962dbc5e5803b07923564290453f8e5e176a290c22509ca11b43658b6f179600ec367860b0432148400440ab995e02ac301452188da2dbc5e5870d0aae16a426785cb09da271a112c2190012152c112451f8aae133a0b3c3c908f5042e0b3810a8a2734cc00444e5996e002226fc51d189d133e04f848c89871b2c5b78bcb0075086610c8008894f3184004448b813e001a244c3c107860f2404f85571a5623d2230c51d0792116432c8c6e88b3119c355867d18e5108632580da867730f42c584630226150c19d8da2876711944ac435b88f632843668dbb010e1a8429c839306f6346a196cd831a3500266258008863323f41e788ee80e311ac03842bd88c20af2079c0f30765098625a818c846b0d6c364403586b600d2039c2e513a901c62328d8a807b0b5443d4009846a002201bc465046d0026004803700e200f405c8261094e0f04238844903ce0c6447e842508da36f40398bc713ba0cec16582c909f6257c4de85bf0842167218cc3cf11de087c5034261807a002404e8810817322241e78894807b08d4198834100e2002420780b9096a08ac55e8aad007a09842df859d15761534267832d0d321a74373867b0b6a122c24485850b0e0bfc55c84b3096e2acc55a855f0a3d02e605c845900e200dc004833107820c64261846d05f6295c33f808716de30341d844c38b3a153431488f705f61a0434386af0d56359c2298df511a201fc52a81c319e236aa18cc4a707820c6446188fd11b601fc17d88b30cfe1a0c16581af06b21974318855f0aba045c6728bac863311b418c814d13ad129e16982d5118502e604e84b506621c44194803d02121b542df859d01721d0c21b854d06160ffc17f445980e200dc0048459107208d442e82d3078222541ea87b5111e0c66232831888b32b1c0388009112a0f5404e87b480e732742f58a5880e308d4038846700120f241e18037012a01cc47a881108da2f1c165807f12ad01ce038846700120f241e5803700e612d43e783a30fc501ce01b8009079201c4039809585a60b544654073806e0cc4038846700120f241e0831911960254174859d0a72153425388bb059606bc36f8bc70cfe1a0422b84590cba0afc0f68231010e0b1c1dc80730385129e2ce871d1206235c1648daf0dea2f1a04ac8e100fe22ec16581af0dbe2f1c340845708b20afc11988d7094e025404c8602894f0ca41988d2b0aa61d1c1ab83730a42014c5d44071958e119c00483c9079600dc177809d096a1fc43f182d3059606bc36f8bc70cfe115c22c86790e2208c401e82c70daa01c42ce4319894e0c62252c5ef095a044a18cccbf14b2021c06e8318822708142eb4037801200dc089897f0792261a01bc5ef006d044e109800909862f3438184a50226203a252c4a50792239426dc9c9163236f2261c3c1098623b44fc82db0786119c25389f089870f041e783c911ca27a416d8b19094f296465f80dd010e137a252c87f0792221a212c46708ca285a18cc331091a1b1c26d8436806f2f34238803680030c6c18c800087630cc41f28512870b1b5c34486de846b1524112c4ad0bde17944f285b70c36) (q (ReplayFast.packedGroup 6 0x7642eb8c8518b2330c294831f038a08142d180b90e7e08b40c58717154e2a640ad86490c322b3c0ce819b15f6293c01086fa817309c427185e48167312c0598029001211c4135816909be02e412180e7100e1c0c23d8ccf0d9d05a6235821303a60a0c126807f0b660a342268219082e22cc36082cb02d10a361688dbd178e0b2c459424d849a2392141c9c91746236a135c9d9042623e42688dbc848716cc073846b16d6113c33f844d0c2502e64e480b90ff906261098c4b005202cc004824303a606244d088d1049b08642268dbc8313093422f84c91b5e236c33f8233031109364728dc71391090e4ec88f9137227d4070846d059200f20e9c0e701c6236a059c213048602cc014800903a623e4472821d8c52355a0e9c46d043a09345bf81d308ca2c644ac82cb1a2d074e071846d08ee074c36582d50d7227cc69d8b80849b09345b7867f0d96338c17d8b18843b27d4268844e822717bc2568113091e0872121c28d0167090c059862884b30b245d685c90abe0732112c2e90bda1e6414540b3801200a46258c6501660964112847b17461c0c4034259801200a46258c650166038c121844d08d6096438684790b522efc20b82d50d7227e448a870118b509660048029189602cc121824d16de19fc03f8b1909922a7449a424d9a3e2c2c66a4243801200a462580b319c61b5c344824305f62392121c0090052312c0598ce3044b00240148c4b09ca02ce4fa88f913720b542368daf0d0e1aac059421d8a8a195a04dcbef0135086616c85b3177d06e6273856f0a7d034e6bf84ad0a9205540698bfe83270a8c54040e581ce16cc5bd402980520bc40728467001202746ab801881cb00a423380091aae0bc4233801902aa03920b3c2cb079236fa0aac5ef0a92170c1f585d917fe162410e84d509c2160405d83bc81cb0394141890681cb11b422740b99bc200ea034c4ad0bde0acc29585d88093119c6ab4029842600a41e580b108ce00e423584750d9a1b3c33286a10d5e18c422180b9009222bc3a0808500d201b468888d905d2295416388cd04623534166824d04a2045c6a881550b2e039406f836f0bb61a5428a8cc50721012605c80290162110c2338039079611ac23a86cd0ca61b2c35c8b6f1a3a074c0718509056a0b3c154808702ce155c38685a908360cac0244167925204ec6e9842c817300a422181670012119c1e580b10072144c476846b08ea1b3c31886d10c421b34357872311c6096403d88a11a22328431280b911b2021c022833502f2057c021416788ce00a41e580b1007211ac2728474807300240c640298426110c0b381b908ce0a7c23584770d962dbc01487c3010a038c12a8039044a0862014c46708860a7c23584770d9e18c401481931a2223620c9c009022211c40c940298012119c221829f0a2611ac23b86d10c1a1b2c0dc8471065211142a5802911da0f24476851d189e22846ce856704d6238a014c46708d611dc365854b0da2183435c80e30052090c1e4851d0e1a11e42d48b81189e245a121c6b90a8627fa014c46703a60ae423584770d962dbc284801501c604b435c84db130e0fec6408b750792147430285af06fe090c014454b8d72119c45780e3002a24a44a685439a763202289c47109bf17bc6e8429f8012110c0dc84710ba623a44a784df14060ca4222851d0792119c23684770da2183462789191b3a27b42b3826b87ca017414f4167842606e4625846702ce11ac23b86cb0d9a1b4433686530c1a09ac28988ed0f8622bc46683c90a3a0b3462788a10a4222fc04f870d08f2085c2d488d9041a039c67f45218a3a31ba289c46702ce11ac23b84e58d9e18c462a426b82ce312c23380090bde17642958d3304ce04441518a8904d5059e0dc8c4b0012174c4d688e9129e11b426f81671406147412786cd0ca6378c48c847909ca260a23cc09f08f11396236824f0d9a194c28e82cd18dd137e47484670bde175c2ec84b704ce36f44e64479842e05d4106444380120ece2f9853c82cf119c0b383c9140506e60dc84670012312c221846b08ee1b3c318807f1a221fea135c975002a23620dcc3b316fe0ecc1748467001211e4221846b08ee01fc3f380150f8606e43e88ac7101e0f2413544c3847a0ba414784c289b7239c00a89808987312410285bd02f62ec223cc28d0767119c625847908d611dc36686af00fe0ecc3f944798012110e03f85d284e709cc38643b39a9a2022135c6cf0c161b4430684ef171a350c2e54225837a08da0c4c66d1875059e4748c7d139902e630188e71a9a2332056c44315ed014e04c8052802b0b6c0e9400982ce00540c4816704d6005443f80b9096a213c16587b5001211c4289889507aa36fc05640b982ce00540c480150a2602e40b3826b10fe002461c883908da0b5423c86d70d12336c03f884e802b005425a8009044a02140de806f05da16342318c17158a107c3864225802a12d40048085001606f4112410785960b2449a4015801230e400a816700121394289807f020e0b2c4a188b3076636f2083c45f05ee36dc33f868716de1aac083846d1796359c4eb445f85a20b5446d410185aa33e200ac45f0986059c1358101100e1c0c23d86cb0da21c5448a821316de09ac0b3800911ca2fac042846d002a06f4172817514c104060048b9f04d6059c08088e48987) (ReplayFast.packedGroup 6 0x6b41768242813705b40d5402b804200ac019c213121100ae010802b1b3622e2015c0210056147417d86810ca629540d68cec805700ac04e88d480570bc41c580bf05f61a0428e802b08f2194c08a809b1bc62292015c2fb0d02194c165809d0a422322010c03300420bc41c580bf13ce03844b482cb05aa017417b402185e20e2c05f8033004200ac386809f0aae16a405c8945127605144b285bb099e25541c580bf022a02ac10b81e709f603044b041459a2e04661558144817300ac178838b017e00cc01082d50596147466d8d170d0a1a0c306860b01710306152892503b102e638685a90aae027c1c580bf022a367405c80c10156133c10b89250b95030650784cb19f60f9429b8d63048102e64e084cf136500ae178838b017e00cc015894500c703845b5805d999e1a0a015c033005601742eb85970ae2094c2f2405d87160bc405f81150596345c16a8cdb0d0618c402e83290a3a1a143068d9d0e5225e44c480e10bf60f94043811903521234022872b05650176394899880570084015403380420b54178838b017e00cc4b489c50596345c11e82f7144a19fc3418cb70b7e1974318899d035e057c112403385aa0bc41c580bf00661c3423c8cb70b520bec33f8b6f19aa259415489228067008416a82f1071602fc019893b14aa0bec33f8b6f19aa2594377859c8067008416a82cb0a3a336c3408653005629540d681d080571ca44b8402180c60084178838b017e0b5416482f70d0a183433f866d0992027c38685570b520bf44f3894513c614746ce848d13a50086178838b017e0b5416482f70cfe2dbc0318249004204b401d8d230181008612482f1071602fc03182d505920bdc33f8b6f036a05b401582f1071602fc08a8131025a018c12482a30992059416a82c905ee1a0428e8a0b00422c7c05c8a3906620f945b48537164600cc0e681af121500ae178838b017e0454098812d00c6092415184c902ca0b5416482f70d0a183433f8b6f044e06d428e802107ca0174198816d0176123401584c10a7217841cb8d730ac106d64978945179603840da402185aa0b2417b86850c1a19fc5b7812d0a3a36744c489d31796115c01041659332278c4b281110a1e28a4010406380c60b24178838b017e0b5423c8cb705ee13243408923144a2594329851d1bc5018e16a82f1071602fc0b2899d125e147466d84c90d021a144cc86530c1a16746f18d9d0a72242c4c48561066201741f284e700c5059616a82f1071602fc6d7867f16de335412481650b3a0ba4618838b017e045406d417d85aa36bc34186310d02199433f865d0b22045c15d823101ba08920b2ca250e522592085c5ef08621292062c0d90bb2175c37f8bb30a56169a05fc0bf018a027447d40c580fe02fc00e817d12ba042c4ed89f705aa336c33f868316de19b4305816504aa286416a80c4821728744fb8a9d0d06182c23c810a82fb02fc0be89db132227dc4ae82cb003a2f64340866501b2082650a832b137505f60be801c83bf085c15a4165943a042e69e8920818b085c176809f0aae1c34104820b0b7616dc11981bf074a26ec1028165053a3432060c99d12d2271401089e6814f06dc0ef82ed014e042a05fc0c5003a01fc0608a0512a202fc4e78c3911d6147406c89fd135e167c166823304a2198c334866d0d4a24441f58a010a3e27ba05fc47912361c3417680d9041e100c05f816d04f22944206c12714a503060608951140a261428e89cf01b227f44d7859f059a08cc3338c6e81830ba4060891b044e083e4a88a0501b205b436e89af1732014c38c40c181b205b436e80c10b9d031603f80c480a70f9402940c5803a083c062870d0b52036436e89c51446025c234859f14220c5c249840c818b25a44ce80d9138a288c2cf80c513ce0df60fd82838cca0a0a062c6dd0132014406c816d05d2030406285cf07ca365c38c89251621083e1be801d05da083c19486dd12c2025c4aa871909da0c5c5998127169d083e386855705da0bec28e809f0d02194c06c80d519da06b410582c7041e09e4123437d86fa00721f5c3c51a4d0df60be80d906fa24bc4b8899506ff1474636437d85f61a043328729127625844a2832b8b3e07ea15cc0d9185905f636e805101b205b404c80c1018a173c1f289250a022aca060c09900a203640b682e9044e030414b81790b8205f412286eb034d0ad614b8a3e856715342b886370c3615aa0dac4571b8504be1be853b0a2e06d409741d39aba074c27e42a98596310a153c37b07710a7e2348b82851b136427d42838d021b7a138c41f0a4909ae12385ec819f06f4042402185a608cc6f386de803b00742f780d2803b312c010889304d61ee400d8871110a227c1e682fb0d021a1434186a10c42183430582eb042620fc05b860f003a021c045886305da1c342ab85a9019e21145d388530a3a31ac6ce83910b3e005a135c09d0042221441f82d5113e224c03f88530a3a336c1ac86810d0a218c329860d05da33b46ce81ad1116090e3258615012f025c2ab83e50a8d00860b980210485093610b8c3484871ce42f88deb0bb212dc29b850b0a1a179423184cb083e3162015c5d70bb212dc29b850b0055076618b8b3283a714cc25985da82c714cc0b14169854e08dc152415b836e0b9434d40b985462c92010c5f103b61a9c13d85f10bb2))))) (q (q (q (ReplayFast.packedGroup 6 0xdc01d816b02f6060c0c58898830705ac0bd808303160584447417b910211946d2807f0f6505ae41a818b107500ee0da8037842600e42078183005200dc16d816b044e00ec52a828f02f60a0461480dd0b52207452c417b851e08f40ca817902f6097c0e0860280770b6c04080b3007605f42268070838702cc44c824f111d05f6235847714b21b5c075868910ea2a74425416b8072103c0b5403b807621d443b884b079205ba01bc46b081e060c0be8835105a20ec16980368073312c0e1803902aa00620e2c0b31121070e0858038829702cc41e4039805200e4109814a830b02cc441414d87920c620a5c07f030a053423680d903860204059889110a2227423383c90295070e06c817d110506160a68184836b020c059418581b220f40bec0810165053606c8081001101266b389fe8073084c01480d9003212d4024846d00720534232882313fe29ec4b1414d88da3694227880e8073006425a822b007201240c2846d036a0f543db8809029a05f415b87fe836b012416d8471003212d401c822b08ca2ac465f80f50891061601c8471036a2aba024c471003212d401c807d0c0608ac5588449030a0ce4557804911da22ec1ac8aa90a2a04f2024c4b507aa1f0c3de83590702112c6d885150a9a0902014c02900fe0122014c029038a00a449382cb042622f416a804908da02044c68bc6809300a40e18927009231344b540498052070c4938261010601244b641c38052070c0e2cc4b12d5070e1098029117a11b454e86870d56359c4b741c1838208120c5cd151bf106262328de480e303ac10c402981b2312c014885703123604014885712d606244b98de101021f92014cc4b042601c40c58029010200240598861105e217416a846714b203ac089885880530204014418b8102002401480b310c2219442e816188d637ea0acc46517f901c6109807102b212d4289415982b217bc2a48bff0a7a0a4457b4159805202cc41787af108e0b8442e4071839a08b410981c304c212d42388dd102b202cc42e87af079635b46b8885f04ae01c20acc161031607141c58535088a2bc454984ab02b2191c37485230a0a141c12084c315e6137408885dd15062b7a0e6c1c308e212d409f41c38426070c238822b081e04fa0e1c019001208ac0e18aaf039a261c465846d14ae0e045588087192d073600483d5079e1f9c3df87e908da10520e1c00908e206d60c28ab083531b34671402990b600a44bf418587b211220c1c22b02d711c409f410985de1b542ce816b0b7e0424378828f040506061e58d5882fb00241c084cc82df0e1423d40ad88e202b2038cc490b2e01c2087cbb3062903c611982d707ad034e488831d1ad5031e0788284818b297453340bf8bb6090412d85bd030630a2055c2330e6d027e02883f3087a15d2001c07f000501e62ff86f90b4101ce2f782e90189000e00180618bde360406940218222064a001c0030042312c50240598c9e1682019c05916f1000e04e80031896045401940039896000c0b7802111d601cc4c28021139e0184500802105da155c04f84cf015627bc38c8449042e13b41528b3c80e700844758003139e01cc03c8061140101ce0108885139e1e1c4fb89fd08d2038416c8ded022e01cc229862d0c5e16b42d88b6f025e1abc0998407011a023c063800080e711a407082d91bda045c229862d0c5e18d45b7866d025e1abc384813304da09bc2038ca9011a023c11c81710001018627989fc8007312c001405d80e60a3c05c80bf0bb5000e010816f00061c3423c8cb70806246c22284ef15dd000e4fe805d14aa08f417480610b3a16fc2b8854d0aa60acc2ed81c3061612ec001838904be0a3c2b6891b030a1bc460384b080c323ac4c282db035a22141748a0119aa35dc31e85a90cc217b4112854d18620184087416f810200840b78c4b12a105be010817d003a05bc62589f7030206a44e7851d1b8e28042ab870d099e16a44f782fd1b3a183433941a98042312c4e78233003a0b644fb851d059a04b44c281af054606a431c8bcb08ae19420d4c1af04660b64166812d14620afa0b7c02102de060662589ae82fb312c475416f804205bc0108c4b02fa32dc500417d989627dc071817d0c5e045a0bec51d1896194c6f18479123505be1668c4b13ee261428e81af02de28044fe859f02fa31a432f417d88d2167429c85bf130a0b6c0f6808702fa18bc37981171b3a03741d889ee82fb167c16d86650d5e09446fa823108a6089406e8dec82df0b6c1668cd50c72194c29040bf85da169405f415f82be149c29883330c36168c2b5415f8bb6310412085a50aaa099203cc38102be348404c807882cb021c0afc38107be2fec690833d00f104165ec8cb5122102fe2d180bf020a2ec414d8181040902fe1ab829b093d00ae04f802a8173149c298849e80bb175c2ec84b704cd0086010805d0102257202ec0810042084c47d80b9017e276c68082cb05e6038402e40bf810202fa060c2c703fe0a2a05fc213059602e401088fb017e264468b8cb7143102fe16a82e9059606bc68b8bd9143219fc341859d0b7e1974318853903d605bc50a817d1376057c37840b985e200ce04080be8057155c0fc402180560084019402b8056008410988b88057008428e82cb0056084c68082f50d021a14329860d1b3a23cc1ac81d11192) (q (ReplayFast.packedGroup 6 0x22dc0248213116601d445a803d1161027e00f8213009222cc23584670426035c45588b51a9a1abc3668bc50792055445d401f803e17e404f801f01ea084c15781810911027e00f85f9013d02f62338bfc813f03d400f80490426035c03a80bd11e20f0c04f847a817b00f4467837f11ea34cc2f780ed1181027e36886d70c1a1a2436f88c51a661d1448140758dba014403a85c701aa0ca421e8617013e125419c837106ea02f420181990aa100f623383c3062e00f4366847308aa114c191403d8d421abc3be401f803e03ec23682cb009200f41d188191a6a34cc4c6403d803e03ec02483a3084a378440c401f81f6035c0b680f500921b74028815506520b5423682cb022a05fc0ca803d197a1a1c3558bc708ca2a4c5248ad508f6054c1a8801e832b0b5421e83a308ca10945038d051b5d05fe1658159136d03ee024821301ae234407d87c705f61a0c343860b0d5623dc6238ddf0b520c2447e40fb8092084c06b88d101ea23dc2cf80fb11860a0c0ca8c7b1b2a236c4518231060d03ee024821301ae234447b80f50dba014407d859f01aa05b416580931a660ae463685150bb6062c46d859d0b7e05fc0ef8d0b11461874206418b8816077209cc4ad0bde175c24c81a517fd03d609c8467074603d209cc0f505aa11b41658049027213445e3413980920b54236812d0596035c0c582f9178e19fc340845108ca26345b789b70076356409c8d8913ae0f04043823105d2170437182c683170b541d18465136e00ec6d789d70d0e01a43558a1708f637841e78819140e025c36e40f58092084c06b80f503f2006447f818b11a507e610980490439062e1bf8155120d03d647c818b11ed01266c081f901ea020410981fb040611b46ef80488407377c47641fb8f86314440441f99b0207ec0fc86cf0c161b2c5b780f50426035c101820b0d962dbc2368b1b01e60e3c368860d07aa083c65b859d0b7e14e421a8565087a13b44be420f88da1b3c30586cb16de083c4c0802912ea167c16c85cd027213b4043894712f9083e5ed83ff07020bb438685570666163420f8d5f061614c40f88b2c8407035c10980f517b60fe436686af119a146447341fb8d9a1abc07a808101ae1fcc40484650b3e2f6c1fc840883f307ec04080f50426035c10186cb16de1b3c30581f9041726c421681eb13fd07e600c86cb16de11ac58d86d10c421b3435783d5041626040fc802884172f6c38685570c0e0014393804e8407084c07a80d7119a020400c86cd0d5e07e447341fb810203d406b87f30d9a0064357880903f311946a64189852e100207ac0f50102084c0fc820b041e11b416a81890d46080a0c4c46d037e0b2469a82d5031219fc5b78139010e07ea107c20b116a37e400c8ddf08f622ec1e882231161082e36586d716de1a24103846d05aa37cc09c80871b0206241c08bdb059200a42ab870d1b46163c027870b0bed081e36b868901ae22ac164869117b222b445480691bc222ea101c46d015206fa0c4c2d51b5e0b5423680d7127a062449b41f981ea020410987bd0fba11b416a8d6701ae196c3ea40f583f211b416a80f5153a19fc5b78139010e1a1c35582cb1a6a07ea0ffcbdb07b2155c37b41fb9bbe359c23d83c1090607364cb8557182903d60fc808101ae07340fd82d508da359c23d87f51b5e360433f882316de0f3c09c80f5102507ee00c82d508da0b2c06b8df908f61fd401d87ff078236bc174803d0cfe03745b7865d0272021c5ed86f70aae0d5c61887eb062a06bc2c9822483f3020410980d703f607fc6ac83d503f2360448141ff83f636040fecde111ad07ee3e087c903f3167c2328bdb05f60fe434086af081107b61fc846281e326b401d899e81d704b407580f0837f035c6b3893682f7016c10b824d02ea0a5c65c81bf048a05ea0f5c70d0b52311a0ecc2d50cb5073616a862683870b245fe41c1860608a418240f185ae08cc23585b301e209b422e86be836b307c6a64195835e0b2414186df03f61a042cb86531a8a176a0b5c5bf02d5063e2cf8b8482fb167c6b5416b852e322a0b4c1691789050628e83c9028211ca0b4cdb90acd052e2388807079214741c9837b05bd035e06c802e817f03ac01e40a7984a0e9a038c4651bf20fec610402f805e0924103803680bb00bc1248037016606dc2388dd70a6a057c22280a7042205a4562402f805e09246998036805f00bc004816b049200dc23880b300ba01c4172823d046e1a34222853d0296035c0de801302fe02fc54f85d10a6e0c2c25d8aef1a1a2a4c147818f105611ac059817d109a21540b0884e82fb05f417d82cb0d0e2ff43558465038505f6059887f1086221c12783c90a3a0502038c05d005e05ac059814b032a01c40be4195907220d40c1c161108105f60be82d505b221d20a5c0b30012052c0c2821f112d01762f98249173a00da017c249006e00ac1248037173a0654124803705da0e042ab870d005e057c02e829b047e33ec163831103e2357a017c249006e1c342ab819505da08bc180802f0702060c1ec83bb076e07c427084b8805f11c40174195849200dc2ab8471027e2ac422584488307251c0fe844a82f713d427b819082d709245cf803680e31134233807110ed00ee12a80eb16de1b2c671844d043100de01c840f076600e401b840f0a2500de10980290072) (ReplayFast.packedGroup 6 0x11b40048051004e218443780730592119c0aa80a31139009e048802f013a0144013808f00ba21ac439884908ce059a02ec2d508da04b402882c9017e017442e8877112a213c54e81af0cfe1a04341868716de197430586ab08fa338c0b780dd08a209646c485a904620892047c0910012144a02ec2c90179009e04e82d5012200bc2368051004e0174014886b0e5a21cc23383c9049e150436586cd0da202340478b6f025e1abc306847d1b0a03a44368b8315961664000405d813a0b54028809105920be4343805d1bb502b616480bd0139009e04880090bde088401380ac813b312c048800900a2027441c883d106a060c048809d00a220e42338835001220f401788310592319441982d11b41028e1e48640813f00dc1098830804f0fcc013409388da2dca013c52f095a17bc2ea857f0b0612cc2a284f9040a06440138589058617a2048c07f002d01d6004818480e700240e2405d87c6007202dc02912e1014e08a805c806f092401b4039849200e2028c11501650126162827c808b0d8c04840438a4a179200bcc4b002d00f665c814d026900ce2f981c0803f11942358158802f007c1098017115e01244a58467007a00cc3ec81bb1a6624a2019c043003e005c4a68213115e11b4024894b006601d435784a71291010e01e801f002e253410988af0092252c23380d71262253c04b893f00861f640dd80691251010e00f8017129a01244a5846700661abc0d4403d802e007c024894b08ce084c457894d08da035c498895307922f1436686af00661f640dd89290d9e182c0f54033803e012400b894b08ce035c4988d4d007a253c03a8948802f035c09c80d7008a014400f8049163200cc109811500b611b423b86cd0da2194c350862100860d0402983cb00e6024c4ff851d028203d405b80b502ae005a049c0d70092007c019846d08ee1b3435086d10c4201cc16683cb0d9e182c35786cb16de084c08a859f1aaa0c6c0448093148610b2044c59f07fa323a039c3cb08e226c428e8393016a09dc6dd4053963211b423b86cd0d421b2c5b787f3101e0b3423087e7029632dc04382990ff5010e58c846d08ee1b443068053008627aa029c46d08ee1b3435786a100a5016e46687c311da239c16683cb040614743668dbb0cca14e42ce818f11b1011606b813901ae04541098049003e00cc028805b06822c6407d84770da2183431086cd0d4205e4022880913fe0f2c28e814107220bac05b80b5002f022400b404581ae084c00f803300922c64028816d02f203ec23b86cd0d5e00640398d4d008902662e28c1b1b3d024e1e584770da2188436686530a3a050409d80b7016a06c40a38089014501160dd83cb08ee1b4431089b101e200a428e8141016e05a4487804501d901ce00c8b1901ae35343f9405b86522c6407d84770d9a1abc3658b6f003211c4220805b04aa01cc04f80931012272c0dd8098813f20144e381bb00d225f2049c3170bde2d42039c329163211dc368860d08e220441fb8b4900e627ac4ff851d0d8501ce23b86cd0d5e0c5c6a689a680b72334471810711cd0146024801f0066084c472846d13e6359c36686af0092007c4f980d71352167c58c808500de03aa019c033003e012458c821301ae05b436e805100ea027c23684770d9a1b3c33286a10d5e182c02d8073135627ac1668093139604dc48b84f102a62a640dc8a9480e700f44d382cd0b3e31ec4898137170a271a02dc05313fe034c4f54053807a27c44d3851d0792167c6bd40518dba014402483290066007c58c821301ae03ec23b86cd0da21abc306805b00a601ca04cc069130101ce039809880b700cc00f80491632035c02d80bb0133269c4f68d4d13d500ce00f80490426035c47289a913e611b4166859f1ace00cc366816d00ea199436e89e918f6245404c8137170a27220a6c5a9190d03ae0f68408812708cc049825081a7119c1e184730da218343a2409981ae26a44f98b1913f2053427684730d9e182c19f40978b3e034a029c3f300a60cd40a783728127165c2e1405b88ce084c00f80fb01ae03540bc805b13f627fc4d5851d079205041668459122e118433a89811222024c0bd89ca80b7035c109801f02f21b74024832900b603ec0bf818107820f24501809900a6025c19a8227130e0ef41b8837301d60d5c0908127032e0a1c4e8418188ce11cc36686a10d5e167c6a684091406116c173417f88ce26c428e83c9178a1b34350839306f60f9404c8335077105e623380fb119a23a447688e7079205660da8bc4820f167c6c6407381f6119c1e184730d9619b401e809f13f626ac48889cb00d201ca05dc01f007a010e3a289fe806711c447289a913ea05b458c89f30dba167c6a680510d5a1adc336866b122231ec4e489150562173c14b8179006602ec0d3804306be110207dc46b08da23a207ac3c903d2093a076c4e70311027e473803d11c5007e07a809f08da119c00f81d908ed007e23380ed013e11b400f80d70faa0f2c26240f5813e007c02480f481db027c00f804901ea119c0e18049003e027c07a84670dba11b406b81bf126e03b436680750d421abc64e8939010e2e0c2cb85d70bb617bc28a893d07920e4c1f28335054d03d606b810702b22562076c0d7126e00f4499409f803e084c02488b3013e1ef41e5820708f5027e00f8213013e))) (q (ReplayFast.packedGroup 6 0x9e0008820802b001c0148027000e0a5400a80d9000224ec3fb88d50596005a014c0290057000400d87cd09e62002014c001134613cc46a4027800e020c6bf800101b21fdc4e288d51376022c68e863d0c42332a00ac00101b226ba003c213004e001c00a80011192371c6328978800f001c013cc010029001e00a8007005200040138d7f1b0217bc45c88fb0bae17642cb8515192619543588001053e2402013c2d30592009a014c015000e35fc25685ef0002175c2ec84b70b2e1f84124837d0b4e1b8c40082e902a1009e3498d1c802f11bc69a4015800e005400b80010592232468982f9021a1a0c4bc860b0002265400082e9133a0bc4124859f188e173463f85a909ce13b4485802513120a5c02f822b0135005600a80178492002e2f8800a802b0004003801501fa1a0c305801711be05f448040178002001c00a890901fa1a0c30586810d5e194c16482f1002e08ac45c81af0276240447d8001049205b4174859f188e31fc2e685a9114a139c27685ed052e23cc61883950355005e000808311f624042348d4c802b0004164846f1a6a00540828800802b0004164846f1a6a20a4000882105d203f42cf86810d0619943058d95188e31fc11885a90fa60b1c01286ff16da1b8a003c007002a020c1718db3006500560038001049236040418ddd13fa05b4115895111d6281403e80d50026025c2cf80ef139e173c48d400b8bae176425b8c85093212442d381a50b160eac2f24009989a005a003c007095235fc005808500da01bc6008001001227f2003c007002a005e2f982b8802b001c00b8001002a27f200bc00700160214036806f001200562f882b88013000420788eb002a118c174810e800f09240038c4d000227f40578329004e27aa003c007189a002400082490652005c47580af004e238a00bc0170029009e05785f118b232146f585d9024a12645e1874d07521b6a00bc0af065217c456d8dc7084500560008097139d002600081db11d611bc00089f7140a26141e68622800f3134000880d0f86076c04b87fa8003035c10980010122001c62581cb004d00060008d33000d00060008029000e17bc0048d3100a201d2004cd7f000f035c003802b000e002400a8001010605b400b87f91ab20f041e886770e1a0e044da81e501720e9c18584bd0641005e0048083002a378400b40378e1a31e45ed4017802e005400380010f62356417d83c10cfe19dc01f8b9d196e2dbc3e08d1f0a350026003800100a2002401b89bd0ff221cc1e5803b002d00de00a8001006e014400b88490f62034443540378426001c0648009002a000403980370f820f5401d403780123274043802f8e1a155c02440158002312c00a88cd000e00fc0008c4b002a2334003805110d209fc00b4015989600044d880070056000462587f307aa0054017847b0da2188405a8723010e07fc4d3402f8002312c434801708f61b3c3058b8f0b2e290a00acc4b000211b40288009135221a412780170d9e182c078870d0aae16a466e8c5b121d001e01780070002084c00a8053006e07f43e0403788da001c00080291b6a0054003846d0002014c22784650fe900560008015013e005c0418015000e084c01b805d1ab100de0008015013e005c130800704261f1c0b087ce802b00040148007006e020c00a403788da035c00b884914f61ec200ac001002a109401480ff103100560008213005201d41308d57000f00040148213189600e40488007006e233443482db00e2005465f8165135901c60008c4b08ca26aa01cc0010052084c625803900a626c446680ff0fe500e60388001189600e4130801710d101c603880811896022404740818002020404f4089800200a46258df316de1b2c6fc80d7135501c600082130052312c58c8071013e036446640718002312c6d287f301b21eca01ec70d0aae03240ad80a5009100061098001022a0144124809c803f0bb42df80c10b3900060178001003e3604041803d002e0b246f08841012605dc6ac8bfd010e0f0423281cc807b007c0008083002e1eac23680a90d0e1aac6b387b6803f092400f8c4b001200642358001059235fc01e8de1084a2f1c16a809500ba00ea01ec8191aad000605182490002007e00b849c8003312c0518009049235fc000817911c900060518001189635fc38180090032007c01dc0c90e1a155c2a78048803f312c58c8da51afe1c0c00f8980804b0a5c063863301f23262000cc4b0012006407d87b30f861c6c40380170076119c6bf87fb19c6203c17486cb0d9a1b3c5b786af0c1620242cf8089020e31fc40287d1052e017c00087e7042200f2000c07106360fec2338ce30d9e182c36586b916de0f2416d812f19ce2c24012808d06de1a7c04c85ab0b5e0002051c2490106005c04ec0db019a2f6a047c7b30103020c00b4009801212d400b407581ae005c4358831095e1ec2039c46708ca26da024c0490d2d01761ea83cb11f900ae0158006805f020400340278122144a003cc4b00a20244003807510fe023c44383c9012200bc434801f1101001e013809d05aa0244017846d0012014402e886b10de119c03988730792093c0b385410d9621240438b6f000e095443340739a66009a02ec027013a0244236800900a20b240568891017e21dc245884f153a1a1c3558df9111d009e048802f013a) (q (ReplayFast.packedGroup 6 0x115c6d4401d8e0a176a004c0090426235a000c001003903b600086fc81d7000428740e98002340206bc00117350356000880081a700043f740d1800224ba063c0011191031600088628183000441440bf8002203205ec00112f102ee00089a2817300044ed40b78002274a05ac001139d02ce0008a0c815f000448040ad8002277a054c0011431029e00088f2814b000447d40a38002237a050c00111a9027e00088ea81370004484409980021f3204bc0011109025600089f6812700044f7409180022812047c0011275023600089ba811300043fb4081800221c203ec001135d01d6000887880e7000444f40718002222a034c0011289019600088b880bb00044a8405780021f4a029c0010f7101460008990809f00044cc404980022672020c001130900fe0008a1c807700044f3403780022052017c001136500960008988801300040048873138a05cc4d885f1063e1ce44b989a5004a00a607082d501161cc2012cc450ff1002600089c50052270c0048025188900a600089c508761214012c0010be22712009c049176d004606c800a801f16ec68440038002000a006c0010e7e000a005c00b001a003c004818d024a047401d830b002215bc01785da80230c2c0148036801f00340028009031a0c2c00780110bae1264248801309f50046007800d06160014004818d0d1e00442ed856f09f6140c07b8497176e34b2008c00d061600240c685a707fe1624008802501e610ca012c00d0616003c24c84fb0aee1a3c0028beb010a01bc1dd4011801a003c24c84fb0af215dc18585a70b1213fc2e8832701aa00140b68009031a049c09081a100a20e0c02080a6801f00341858009031a10f400785d709321244027400f8012063421e800d061600142f7800f0bb6004408f8337004a00e62ed839d093500962ed8beb0ad20cb2008c009031a10f406a812b092a03cc189806f0ad2346a007c43d0922169c30d86a8801b00240c6800f024e047c00685d70bb2126424884b700710036000800f0246049c01f81e7000a00240c680f70bde004402989ef12aa26cc4798a0d004a2a742cf818b0d02274c3298665052e0032029c009031a0e3c531401180020fdc01989ef12aa26cc5068a1106fe2822007c009031a003c2eb85d9096e0044092811d005d0046004818d000a003c2eb85d9096e124401f8011002734c46e78beb00de0cea008c00103ce0ae410a8c830021003e007811d01aa0014004818d0bde34fc02a801300de01b42318d3905da05ac250400f807e0354002800e80a32fac042806f192d003e0b685ef1a7e069c007822b03de07d40ba81f704d500fe004818d087a00fc2eb85d90932124425b804f834a1aa42d3403f8012063421e85ef007e048c198837707420dd201fc009031a10f406a8005092a01bc03e8463065234fc02f812b08520dd201dc30b0bae00240c68499092200e60d28c9f187900460088814801b00044aa89b3001a247201bc4fb0a060efa019c0c500662d741a88b4e80670d545ab402f8b4e0ffc2c484328053017c2ca402580023642007c1a1051a06aa002cc4b0016000401280830012063439d81b705da35fc0648cb70e1a12842dd85b7048e003c19486bd0e9a169c00283f71786058c25f80650542061c4928a5116662ce459f838d1241009600084a3007e00a406a86330e4a020c1948009031a1cec6bf8025119226440198057087a00ba012c001005200fc6bf84a30106009401c82fb0d021a1433286210076332c04588d5120200dc46f4025800235fc06a8633001206342df82e90c2e00940e98925045a2aca01fc001094623ac4fe8083135e00a46bf800113ee28141e6898501160b6c2348cc91996114c30f86af1be900a600087ef00021fdc410859f101a03543198009031a0cf400082c90012063439d8d7f105203f40c586831002182c2df8029086900f6164818a8067000417d86850d061884305803300b626544ce8263131100ce04580330c1d00ee000820913b500e600089c513ce288c01bc2c90b3e062a019c00119963492017c331061a10d2014c001087a1734276881480130364003c00b000e34cc00080090fee372c0008009000e103c4d7821305da23542378029127606dc163803d046237144d1402980020bb44e282cb153a2dcc34080870ca61c342ab802f058e06b409d89bb17b631dc002804e801300a4003821b000e00a42078735001100a600380a1006600a401c800705da103c699803705b900e60b6803f00a2001c034840f0e1a00e400088b9121208bc01d88a480a3000400380690e1a16a40288969153a1a0c3058c4714450146003870d05aa11bc1648069042a0bb42078b7305f2021c33f802f0c9a0b1c18581ad037a014414b8413080101462ab870d05aa04b4164822f041a09d45908b1d14722c342ad867904962c8a01fc00700d2103c386803900022544502822f123600ee2018b9880731c342dc8201052e0c542318389070e104c17f830b080100a60148007019231d4386403380021f34406803902da00cc00087e105aa001c034882919b61a0c30588210002167c63f85cd0fa6139c27682970802017c40a403980021f3401480339002025c4104029800e103c01e4007800e005606c800a800f0004003801500b6006c3f740158426001c00a800101b226fa00dc0010035) (ReplayFast.packedGroup 6 0x21204acadd15a60264574407380e6025200fc01f01750136263832f009901ce00680030016000417d86830c6201cc05c821317ce0292039c213001a000c005800105e201cc0528d1701fa02a2031c4e90b5e172a025c439171100de01b806311cd00de00687c9018e240c17d86830c161a1430680af019e23dc1e685f10bb237ac39c85150b2e237401785631ad614e402585e513ca0c9401b40cf815e17c413480ae818f3004057406382e602ba017c02f0112159a027c0c71a2e013a021c04301a6201a021c469001e010c02583fb00c6068c39c82ef0ff61f0c30086bb190a1abc1f0801d0809010e067800f0be22f343fd80150eae1c442ec81a30f6603043e184b705da03840698807086203542c485e30e9a010c115841f08562a1206ac5f108622f342f2863700da162c15183ab085e10e45e18089005e2ce2069cddd001d033e6f5800e80c7165c2cf80630fe501361a0804c802f0d4c00b40cb878e005a05fc3d3002d02de1a7801681670d3400b40ab8696005a053c349002d026e1a3801681330d1400b40938686005a048c355002d0226276801680ff06dc067400b85e2002a003c249000d01c6058801080db15c4031cdeb0005015e0d1800280a7050c304404b82e6006201dc215001d00e60258016806f0f846ad403380660de400b402f878a005a001c003003d00ae00b82c115b500a6001800e803f006c007401d862e005a007c00f01b2014c62580bf001e007c11e8a5505d200a412d802b01320b54687818d027a00740eb815f019d00ae007802904b6007c147805705d2312c11e8109088a044c38885db0012309c1cf8c708053084c007801f05d229540298c4b017e026416a8d0f031a01b42df80fa804b106c2298418803f312c007801f01b2014a00fc0d5003e084c04c401f80c602fa007c2130112312c05f800b00a6003c04c84c9003218ac5f780db0196118c06480d301de0af406a400f989602fc012802901320224005805309920064164800f05aa18ac231806f010a00e42cb8737007a2fbc118801f01a900a65cf8025989602fc044800b00a6034c1098099099203bc00c80fd01a9005e0158017005200944f8802f002e179c38f402f8056005c01289f107ea00a2015c1730053009400480170952024a012c025002e024c2ac85f3005500962f88c45002e179c0d14017804a17c462280250be2190c01285f1002e00bc2ac82f119e5005e0178025002e01fc1788025006e00440388817111a068c2f882e905de00ec01488f480ff0fb44c54071802e0fb40124017802e01c410988f480e3009400b8bf70bea00bc4608025187e176435988b0802f01c41788025006e0044000802f05aa01fc04d80190bea347c5b7867f19b6024468f863d0cc20b540458029002e00ec15686e51605026e3ab802480ff01c4017809b007d01c601b82f1004a03045fb87c50eae3194409801909e600ea01bc037190a009201bc3e9004900be18f8025800600bc076807f00760b240ee867f042619b400180ed00fe00ec11982f1006e006c00580710592029c17e80e1146216a40f1870d004901fe17482f1000600dc00d800b00e203b405982fb0d021a0c33286310c1600bc2c8859f022e17241188c36805f0bc403f800b00e20a8c017821301fe029a04dc215013617c4004409b842a0f342f880250116183a048cc3f125500ee05b803b02e6271a01dc0b70be200ec3218940807700ec2f880b680770bec34086530bb2145416580b7063e31bc4bb402b842a000c01b40278012009c015803b003600046d98097010201d429685db0b2e00f2039c0950592023201dc009095200ac05881068057312c001802700a6000c00840278012009c001802b158e0262015c02b004e00246bf81150012006c039803b0b2e0a8c2b98aa880e72b1c0044049813e00f4051403b80ca027c05180e90596006c05580a0805712a40044027801212a4001803b0092002407081151a6600ac01380be805712b4098801b032604445ff84310349009e09880d3004e03bc04440278216009c0158018809300ec08a80d5003609ea01dc5ef001303dc078804900120244082803b05a203d40398daf0cfe19b4109809b1a760bf2078c09101e20024082803b01ea03bc039400981f2002207ac0f5042a02c42f981078036002a082c0f7000603e400580030426026c07b809101f2002403980ff8992006407ec35b0712040c15e40fb82062e5207cc01b001a030207bcdcb01eb000c06040f18426026a06bc0b1001501fe00d8036807f00fc07b80f5000200fc03f80c101ae286c078899305a6084c47e8d1f002e18ec15582cb0ce230ec4af81db13b903c618f803e81af03c44ee80d7179903c607a800100fe030401f80d7063e1c444c9802911f901fe07c80b101ea00040788a1b00fe035c607866f04e2179207ccc59007d03d607a803f01ef05cc4fc40f5801a0bc400840f18182000c0608115081e03c2079c5b30289030607987cf0e7a0302079c0c102e603cc3dd80f50492002a079c0f501e6203c060831f0e721fc4077880281eb002407a80d90f7503d600480c101ee1ce44018cd101e903de06080e10e72200a07ac2550ba60b6406080d90f76038409980870be2175c2188571008617942138da281e705cc06040f198b232141f8844681df03843488dc30cfe)))) (q (q (ReplayFast.packedGroup 5 0xe01480271b96000c0038249000a035c04b40078006085400d85f300f9000e0588005042a0024005851b000e0004001809c80170bc400f80b10006002a004c0b1000600140058080800b02c408a8dcb0426006c01d80330a360014316863116de1a0c17d809f1a3a142466a8041010e0b3c04e855700fe004c1634005823602c401d80330a36011c010811701ba038c06f80091b96084c04f82fb0d06182c340801b01420b240588115007600cc28d800f00c601940298515000a0784222822b1561014e32981d118d2073c0d881b30b36014a010c033022a372c109801b01d60082019c0b10066045400fc213003e006c07e401f8162006c03d801e801f003c174801b01b60334325846303aa0af409f401f801e006c06b800100120a8c03983cd15860fdc5f78a8101d618ac037833108c6038421b829317720eb400f80ad18ea032453b859f0116020a025c30b0a05005603a80110002201c03587c71746174c03587c7001e17c400a8bcd0ff900560078deb002a17c42cb800101e6174c3ab80c105f61a0c305804b01121732035c73d001d015e02b85f1001d015e02b85d300d6003c025800f090e320c2eb8b770fba1f6c00e8511166901ae2eb85d9096e003c2d384910b1601ac1cc83e70a6d01ae243800e80af015c03a87d880af003c02b87390fad015e03587d5010a1ef41778056810b16cc178846f00221eb408c810080d701ac04287ac80d70b24046808f0fae01ac68b87bc811f0b44072408d8cea18fc68f82130f790216008807582e6003a034c3e7004f1564632802680bb0c2c347403f817e032c01f405b97ca111a028ca4f15b6026c572404f8166291a024cadb15f602dc576403d812a00f456b809315c100f605b80a715a100ce6e5800e800b17642f7804f000a376402d822f0006176c0b68009001e035c01e8175006601245f78bf28093000c06b87488067000c00780d704e606740cd82e500060b1c0f881f300fe16742228bef0da61b84019839b183a036a01ec59714e628bc5188ac915220144024805d007a01d403484c90a3a006403d80b880bb02d402e82d90466071c0e48c2e80b73764007800301ae176c02d8a731551016e6ec804f001e000c06b8cb7027d0146050808100fa023c16a8a9d0a3a19fc0468b6f19aa01ec00c404f8bb217cc00780050bb217bc004800300b6034416680d7045601040628ab50a3a013c028807b8c562f6a002c003000a176c2cb8dd900f6020c0db82ed0841020e00280830002016c02082c9007a013c05e862b02060572037c559001e085400180a1014617cc151809f007a18ac554859708c6176c6b6806f073a) (q (ReplayFast.packedGroup 4 0x19c01a80170336067c5938b31014e2ca200bc005006a1c3c1b38b371682029c59d4005800a1c3c0028069002e014457d4017802e001400884e700b601ea00bc009004e1c3c00b4027805201a4006802b031a009c0258b66805701a403a402980ee2d62013c4111515007e2238011801a312c008400b80c200f4013800b005200141b6802b0bca2c0c1b08cfb003d00ae1d7804e803f2f7c00f802a807b009c005805f007a01541d782890bc9015602f803d00aa013e027802a80ab018402e403d80be018402a8087007a0176025807d0bc9015602a805f0d160212028c4fb09ae0142027c00f00fd011e023806300ca020c574804f0769011e023805d00c9021e023807e8107020c055809115c102165768afb016e024456d8235149d020e52580a714890206007800080ff0d94187407d89a613ea00bca6f16ca005c5a8407b95ca01ec04c80b314bd01ee538809b16a5009e013803280ef135c03484fa80eb13ec02583be80071e6c00140738e2e000a037c739000501ae18f800280cb01dc00140638e26000a029cdeb0005011e134800280830fbc001403b990a000a019cc59000500a65fc8002804f10ec00140218872000a00fc43f0005006e2f8800280270f84001400f87b6000a005c485000500262408002800f11fc0014005890e) (ReplayFast.packedGroup 3 0x1e200fc0210022000407385b304ba0034030800f0042004400080e70b660b44060801f05ea19fc341866d0d72182c61d826f004a35ac62d85cb047600b42758058803f0084008800105a20aac61d801d8cda1c046b5859700a5000e342851d0c1a000c017400f80c200340108015018200ec00d8033008a01cc00e831b06d60da41ae8a4f15f62b94277802300990026006801f001e0e04008841d192e331c0044021801e00ea00bc0431011002e62580708013003c0108046800b002c0048005022a2b3c0618abc80170024008808080130034002800b001201240948ace8017002c020830e8017001400580050e1e))) (q (ReplayFast.packedGroup 2 0xbc400e801905a200840608015003e015c0018cda803f003c00f8213006d007e006800f05e2007400c802100220004035801b0fd6176407785330a521fd403683dc803b0074006806105a2030400f800f0b660084008800101ce097400a8c3b04de0aac0a4823b02e22f6433f8683025e182c6b585cb09d6) (q (ReplayFast.packedGroup 1 0x12001c00d148e018401f8002801b00e4001400b8006003400580308007312c0068003002d003e009803a80070034001800f00de1ffa001c061001a) (ReplayFast.packedGroup 0 0x1100420004007800d000a293c52480070012000a002c00b0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20524 : (runProg 6 (evenMask 217) (s20524,get4 s20524 0) p20524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h28 h44 h60 h64 h78 h80 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s20524 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4844,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1190,Z5738,Z1190,Z1190⟩,(R u109 Z2122 109),Z3319⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R Z5005 u106 106),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1407,(R (R (R Z7296 u16 16) u28 28) u80 80),Z1407,Z1407⟩,(R (R Z2482 u110 110) u111 111),Z3615⟩,⟨⟨Z551,(R Z5293 u106 106),Z551,Z551⟩,⟨Z1650,(R (R Z7483 u16 16) u80 80),Z1650,Z1650⟩,(R Z2679 u124 124),Z3858⟩,⟨⟨Z980,(R Z5535 u106 106),Z980,Z980⟩,(R u109 (R u103 Z1899 103) 109),Z2891,(R Z4526 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4884 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1243,(R Z5839 u106 106),Z1243,Z1243⟩,Z2219,Z3395⟩,⟨⟨Z340,Z5197,Z340,Z340⟩,⟨(R Z1461 u124 124),(R (R Z7417 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u113 Z2519 113),Z3672⟩,⟨⟨(R u74 Z595 74),Z5385,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1750,(R (R Z7639 u24 24) u28 28),Z1750,Z1750⟩,(R Z2756 u62 62),Z4014⟩,⟨⟨Z1036,Z5589,Z1036,Z1036⟩,(R u70 Z1963 70),(R Z2971 u62 62),(R Z4659 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4933,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R Z2289 u106 106) u124 124),Z3467⟩,⟨⟨(R u70 Z395 70),Z5225,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u93 Z1489 93),(R (R (R Z7435 u16 16) u28 28) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2574,Z3724⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z5444,(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨Z1818,(R (R Z7722 u28 28) u64 64),Z1818,Z1818⟩,(R (R Z2813 u39 39) u63 63),Z4209⟩,⟨⟨(R u93 Z1088 93),Z5638,(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2030,(R Z3049 u124 124),Z4771⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4973,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1360,Z6848,Z1360,Z1360⟩,(R u109 Z2322 109),Z3540⟩,⟨⟨Z518,Z5254,Z518,Z518⟩,⟨(R u93 Z1582 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2615 113),Z3800⟩,⟨⟨Z920,(R Z5489 u106 106),Z920,Z920⟩,⟨Z1853,(R Z7799 u44 44),Z1853,Z1853⟩,(R (R Z2862 u24 24) u64 64),Z4374⟩,⟨⟨Z1148,(R Z5689 u106 106),Z1148,Z1148⟩,(R u103 Z2061 103),(R u127 Z3246 127),Z4808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4852 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1197,Z5756,Z1197,Z1197⟩,(R (R Z2159 u10 10) u44 44),Z3328⟩,⟨⟨Z305,Z5012,Z305,Z305⟩,⟨Z1411,(R (R Z7352 u28 28) u64 64),Z1411,Z1411⟩,(R u49 Z2492 49),Z3619⟩,⟨⟨Z557,Z5303,Z557,Z557⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7490 u28 28),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2705,Z3864⟩,⟨⟨Z988,Z5546,Z988,Z988⟩,(R u109 (R u103 Z1912 103) 109),(R u113 Z2921 113),Z4534⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4894,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1250,(R Z6251 u28 28),Z1250,Z1250⟩,Z2230,Z3424⟩,⟨⟨(R u103 Z344 103),Z5208,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1468 29),(R (R (R (R Z7423 u16 16) u24 24) u28 28) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2528 49),Z3679⟩,⟨⟨Z611,Z5420,Z611,Z611⟩,⟨(R (R Z1763 u66 66) u106 106),(R (R Z7666 u24 24) u64 64),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u126 Z2769 126),Z4031⟩,⟨⟨Z1040,Z5599,Z1040,Z1040⟩,(R u103 Z2004 103),Z2999,Z4696⟩⟩,⟨⟨⟨Z158,Z4953,Z158,Z158⟩,⟨Z1307,(R (R (R Z6786 u16 16) u44 44) u80 80),Z1307,Z1307⟩,(R (R Z2294 u106 106) u124 124),Z3495⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5230,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u29 Z1501 29),(R (R (R Z7439 u16 16) u28 28) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2579 49),Z3756⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5454,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1824,(R Z7741 u44 44),Z1824,Z1824⟩,(R u127 (R u103 Z2821 103) 127),Z4219⟩,⟨⟨Z1113,Z5654,Z1113,Z1113⟩,Z2044,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R Z4777 u106 106)⟩⟩,⟨⟨⟨Z194,Z4980,Z194,Z194⟩,⟨(R Z1381 u28 28),Z6857,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u45 Z2334 45),Z3568⟩,⟨⟨Z525,Z5262,Z525,Z525⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7462 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u60 Z2633 60),Z3813⟩,⟨⟨(R Z932 u66 66),Z5499,(R Z932 u66 66),(R Z932 u66 66)⟩,Z1861,Z2867,Z4402⟩,⟨⟨(R Z1169 u24 24),Z5708,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u103 Z2065 103),(R u127 (R (R Z3260 u111 111) u125 125) 127),Z4816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1228,Z5779,Z1228,Z1228⟩,Z2209,Z3339⟩,⟨⟨(R Z323 u39 39),Z5023,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1442,(R (R (R Z7400 u16 16) u28 28) u80 80),Z1442,Z1442⟩,(R u113 Z2507 113),Z3637⟩,⟨⟨Z561,Z5359,Z561,Z561⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7506 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2720 113),Z3881⟩,⟨⟨Z999,Z5554,Z999,Z999⟩,(R Z1947 u6 6),(R u113 Z2934 113),Z4539⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4924,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R (R (R Z6307 u16 16) u28 28) u80 80),Z1254,Z1254⟩,(R Z2237 u111 111),Z3434⟩,⟨⟨Z353,Z5212,Z353,Z353⟩,⟨(R u29 Z1472 29),(R (R (R (R Z7427 u16 16) u24 24) u44 44) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2549 113),Z3710⟩,⟨⟨Z724,Z5432,Z724,Z724⟩,⟨(R u103 Z1796 103),(R (R Z7677 u24 24) u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u126 Z2777 126),Z4079⟩,⟨⟨(R u29 Z1050 29),Z5604,(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u103 Z2013 103),(R u60 Z3008 60),Z4738⟩⟩,⟨⟨⟨Z172,Z4960,Z172,Z172⟩,⟨(R (R Z1330 u10 10) u28 28),(R Z6795 u28 28),(R (R Z1330 u10 10) u28 28),(R (R Z1330 u10 10) u28 28)⟩,(R u45 Z2300 45),Z3527⟩,⟨⟨(R u65 Z447 65),Z5238,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1554 29),(R (R Z7444 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2591 49),Z3761⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5459,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1831,(R (R Z7753 u44 44) u64 64),Z1831,Z1831⟩,(R u103 Z2829 103),Z4235⟩,⟨⟨(R (R Z1119 u6 6) u24 24),Z5659,(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,Z2048,(R u126 Z3195 126),Z4788⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4986,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1385 u28 28),(R Z6873 u64 64),(R Z1385 u28 28),(R Z1385 u28 28)⟩,Z2435,Z3575⟩,⟨⟨Z541,(R Z5270 u106 106),Z541,Z541⟩,⟨Z1606,(R (R (R Z7469 u16 16) u44 44) u80 80),Z1606,Z1606⟩,(R u60 Z2648 60),Z3825⟩,⟨⟨Z954,Z5516,Z954,Z954⟩,Z1866,Z2879,Z4450⟩,⟨⟨Z1177,Z5713,Z1177,Z1177⟩,Z2074,(R u127 (R u126 Z3293 126) 127),Z4822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4869 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,Z5802,Z1235,Z1235⟩,(R Z2213 u44 44),Z3357⟩,⟨⟨(R u103 Z333 103),(R Z5038 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1450,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1450,Z1450⟩,(R u113 Z2512 113),Z3644⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z5367,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1729,(R Z7582 u28 28),Z1729,Z1729⟩,Z2746,Z4002⟩,⟨⟨Z1024,Z5572,Z1024,Z1024⟩,Z1953,(R u60 Z2949 60),Z4604⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4928,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1266 29),(R (R Z6451 u24 24) u28 28),(R u29 Z1266 29),(R u29 Z1266 29)⟩,Z2273,Z3462⟩,⟨⟨(R u70 Z380 70),Z5217,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u29 Z1476 29),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2554 113),Z3716⟩,⟨⟨(R Z748 u16 16),Z5437,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1800,(R Z7706 u28 28),Z1800,Z1800⟩,Z2787,Z4194⟩,⟨⟨(R u93 Z1076 93),Z5619,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R u103 Z2025 103) u111 111),(R u127 Z3038 127),Z4746⟩⟩,⟨⟨⟨Z184,Z4967,Z184,Z184⟩,⟨(R u74 Z1347 74),(R Z6833 u28 28),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u45 Z2305 45),Z3533⟩,⟨⟨(R u78 (R u74 Z497 74) 78),Z5247,(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,⟨(R u29 Z1565 29),(R (R Z7449 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2605 113),Z3765⟩,⟨⟨Z905,(R Z5474 u106 106),Z905,Z905⟩,⟨Z1847,(R (R Z7781 u44 44) u64 64),Z1847,Z1847⟩,Z2840,Z4294⟩,⟨⟨Z1134,Z5674,Z1134,Z1134⟩,(R u103 Z2057 103),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z4802⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4997,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1401,(R (R Z7078 u16 16) u80 80),Z1401,Z1401⟩,(R (R Z2459 u16 16) u64 64),Z3589⟩,⟨⟨Z546,Z5279,Z546,Z546⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7475 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2673,Z3842⟩,⟨⟨Z970,Z5527,Z970,Z970⟩,Z1870,Z2884,Z4494⟩,⟨⟨Z1182,Z5721,Z1182,Z1182⟩,Z2083,(R u127 Z3300 127),Z4834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4845,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,Z5739,Z1193,Z1193⟩,(R Z2133 u106 106),Z3320⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z5006,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1408,(R (R (R Z7300 u16 16) u44 44) u80 80),Z1408,Z1408⟩,(R (R (R Z2483 u80 80) u110 110) u111 111),Z3616⟩,⟨⟨Z554,(R Z5294 u106 106),Z554,Z554⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z7484 u16 16) u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R Z2680 u124 124),Z3860⟩,⟨⟨Z982,Z5536,Z982,Z982⟩,(R u109 Z1905 109),Z2892,(R Z4527 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4885 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1246,(R Z5843 u106 106),Z1246,Z1246⟩,Z2223,Z3397⟩,⟨⟨(R u103 Z341 103),Z5199,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1462 u124 124),(R (R Z7419 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2521 113),Z3674⟩,⟨⟨(R u74 Z605 74),Z5403,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1759 u106 106),(R (R Z7640 u24 24) u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R Z2759 u62 62),Z4015⟩,⟨⟨Z1037,Z5593,Z1037,Z1037⟩,(R u70 Z1966 70),(R u126 Z2979 126),Z4673⟩⟩,⟨⟨⟨Z139,Z4941,Z139,Z139⟩,⟨(R u93 Z1292 93),(R (R (R Z6782 u16 16) u28 28) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2290 u106 106),Z3488⟩,⟨⟨Z398,Z5226,Z398,Z398⟩,⟨(R u93 Z1490 93),(R (R (R Z7436 u16 16) u28 28) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2576 49),Z3733⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5445,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1819,Z7733,Z1819,Z1819⟩,(R u103 Z2816 103),Z4210⟩,⟨⟨Z1091,Z5639,Z1091,Z1091⟩,Z2041,(R u60 Z3054 60),Z4773⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4974,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1374,(R Z6849 u44 44),Z1374,Z1374⟩,(R (R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111) u125 125),Z3563⟩,⟨⟨Z519,Z5258,Z519,Z519⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7457 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2616 113),Z3801⟩,⟨⟨Z922,(R Z5490 u106 106),Z922,Z922⟩,⟨Z1855,(R Z7807 u64 64),Z1855,Z1855⟩,(R (R Z2864 u24 24) u64 64),Z4378⟩,⟨⟨Z1160,Z5693,Z1160,Z1160⟩,(R u103 Z2062 103),(R u127 Z3255 127),Z4809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4853,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1198,Z5757,Z1198,Z1198⟩,(R (R Z2160 u10 10) u44 44),Z3333⟩,⟨⟨Z308,Z5016,Z308,Z308⟩,⟨Z1412,(R (R Z7382 u44 44) u64 64),Z1412,Z1412⟩,(R u49 Z2499 49),Z3620⟩,⟨⟨Z558,Z5335,Z558,Z558⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7494 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2708 113),Z3866⟩,⟨⟨Z989,Z5547,Z989,Z989⟩,Z1924,(R u113 Z2927 113),Z4535⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4921,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1251,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1251,Z1251⟩,Z2231,Z3430⟩,⟨⟨(R u103 Z345 103),Z5209,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1469 29),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2529 49),Z3691⟩,⟨⟨(R Z616 u80 80),Z5421,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1765,(R (R Z7667 u24 24) u44 44),Z1765,Z1765⟩,(R u126 Z2771 126),Z4034⟩,⟨⟨Z1041,(R Z5601 u106 106),Z1041,Z1041⟩,(R u103 Z2006 103),(R u60 Z3002 60),Z4734⟩⟩,⟨⟨⟨Z159,Z4954,Z159,Z159⟩,⟨Z1316,(R (R Z6787 u16 16) u80 80),Z1316,Z1316⟩,(R u45 Z2297 45),Z3496⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5231,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u29 Z1502 29),(R (R (R Z7440 u16 16) u28 28) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2586 49),Z3758⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5455,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1825,Z7742,Z1825,Z1825⟩,(R u127 Z2822 127),(R Z4227 u106 106)⟩,⟨⟨(R (R Z1116 u6 6) u24 24),(R Z5656 u106 106),(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,Z2045,(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),Z4778⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4982,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1382 u28 28),(R Z6862 u64 64),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u45 Z2383 45),Z3570⟩,⟨⟨Z531,Z5263,Z531,Z531⟩,⟨(R u93 Z1593 93),(R (R Z7464 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u60 Z2639 60),Z3818⟩,⟨⟨(R Z933 u66 66),Z5510,(R Z933 u66 66),(R Z933 u66 66)⟩,Z1862,Z2871,Z4403⟩,⟨⟨(R Z1170 u24 24),(R Z5710 u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u103 Z2066 103),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z4819 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4861 u106 106),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1230,(R Z5796 u106 106),Z1230,Z1230⟩,(R Z2210 u44 44),Z3341⟩,⟨⟨Z329,Z5024,Z329,Z329⟩,⟨Z1444,(R (R (R Z7404 u16 16) u44 44) u80 80),Z1444,Z1444⟩,(R u113 Z2508 113),Z3639⟩,⟨⟨Z563,Z5363,Z563,Z563⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7516 u28 28),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2731 u125 125),Z3974⟩,⟨⟨Z1005,Z5555,Z1005,Z1005⟩,(R Z1948 u6 6),(R u113 Z2939 113),(R Z4595 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4925,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),(R (R Z6311 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2238 u111 111),Z3437⟩,⟨⟨Z360,Z5213,Z360,Z360⟩,⟨(R u29 Z1473 29),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2550 113),Z3712⟩,⟨⟨(R Z745 u16 16),Z5433,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u103 Z1797 103),(R Z7691 u28 28),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u126 Z2778 126),(R Z4095 u106 106)⟩,⟨⟨(R u29 Z1051 29),Z5612,(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u103 Z2015 103),(R u60 Z3009 60),Z4740⟩⟩,⟨⟨⟨Z174,Z4961,Z174,Z174⟩,⟨(R (R Z1333 u10 10) u28 28),(R Z6799 u44 44),(R (R Z1333 u10 10) u28 28),(R (R Z1333 u10 10) u28 28)⟩,(R u45 Z2302 45),Z3528⟩,⟨⟨(R u65 Z452 65),Z5241,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1555 29),(R (R Z7445 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2602 113),Z3762⟩,⟨⟨Z894,Z5460,Z894,Z894⟩,⟨Z1834,(R Z7758 u64 64),Z1834,Z1834⟩,(R u127 (R u103 Z2830 103) 127),Z4238⟩,⟨⟨(R (R Z1121 u6 6) u24 24),Z5667,(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,Z2049,(R u126 (R (R Z3205 u110 110) u125 125) 126),Z4794⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4987,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1390,(R (R Z7069 u16 16) u80 80),Z1390,Z1390⟩,(R (R Z2456 u44 44) u64 64),Z3577⟩,⟨⟨Z542,Z5272,Z542,Z542⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z7470 u16 16) u44 44) u80 80),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,Z2651,Z3827⟩,⟨⟨Z959,Z5517,Z959,Z959⟩,Z1867,Z2881,Z4451⟩,⟨⟨Z1178,(R Z5718 u106 106),Z1178,Z1178⟩,Z2075,(R u127 (R u126 Z3294 126) 127),Z4827⟩⟩⟩,⟨⟨⟨⟨Z88,Z4870,Z88,Z88⟩,⟨Z1236,Z5803,Z1236,Z1236⟩,(R Z2214 u44 44),Z3359⟩,⟨⟨Z334,Z5042,Z334,Z334⟩,⟨Z1451,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1451,Z1451⟩,(R u113 Z2514 113),Z3645⟩,⟨⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),Z5368,(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44)⟩,⟨Z1730,(R Z7612 u44 44),Z1730,Z1730⟩,Z2747,Z4005⟩,⟨⟨Z1032,Z5573,Z1032,Z1032⟩,(R u70 Z1954 70),(R u60 Z2950 60),Z4606⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4930 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1267 29),(R Z6541 u44 44),(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2275,Z3463⟩,⟨⟨(R u70 Z382 70),Z5218,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u29 Z1477 29),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2555 113),Z3718⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5438,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u103 Z1808 103),(R (R Z7711 u28 28) u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2791,Z4198⟩,⟨⟨(R u93 Z1077 93),Z5620,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R u103 Z2027 103) u111 111),(R u127 Z3042 127),Z4747⟩⟩,⟨⟨⟨Z185,Z4968,Z185,Z185⟩,⟨(R u74 Z1349 74),Z6840,(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u45 Z2306 45),Z3534⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u106 106),Z5249,(R (R u74 (R Z509 u66 66) 74) u106 106),(R (R u74 (R Z509 u66 66) 74) u106 106)⟩,⟨(R u29 Z1567 29),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2612 113),Z3767⟩,⟨⟨Z906,Z5475,Z906,Z906⟩,⟨Z1848,(R Z7786 u64 64),Z1848,Z1848⟩,Z2841,Z4314⟩,⟨⟨(R u70 Z1137 70),Z5675,(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R u103 Z2058 103),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z4804⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),Z4998,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1402,(R (R Z7080 u16 16) u80 80),Z1402,Z1402⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3591⟩,⟨⟨Z547,Z5280,Z547,Z547⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R Z2675 u124 124),Z3847⟩,⟨⟨Z971,Z5528,Z971,Z971⟩,Z1871,Z2885,Z4495⟩,⟨⟨Z1183,(R Z5732 u106 106),Z1183,Z1183⟩,(R u45 Z2084 45),(R u126 Z3304 126),Z4838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1195,Z5743,Z1195,Z1195⟩,(R Z2157 u44 44),Z3325⟩,⟨⟨(R u70 (R Z296 u66 66) 70),Z5007,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1409,(R (R Z7336 u24 24) u44 44),Z1409,Z1409⟩,(R (R (R Z2484 u80 80) u110 110) u111 111),Z3617⟩,⟨⟨Z555,Z5298,Z555,Z555⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,Z2681,Z3861⟩,⟨⟨Z985,Z5537,Z985,Z985⟩,(R u109 Z1906 109),Z2893,Z4531⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4889,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1248,Z5853,Z1248,Z1248⟩,Z2225,Z3399⟩,⟨⟨(R u103 Z342 103),Z5203,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1464 u124 124),(R (R Z7421 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,Z2522,Z3675⟩,⟨⟨(R u74 Z606 74),Z5408,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R (R Z7642 u24 24) u28 28) u64 64),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u126 Z2762 126),(R Z4023 u106 106)⟩,⟨⟨Z1038,Z5594,Z1038,Z1038⟩,(R u70 Z1969 70),(R u126 Z2990 126),Z4675⟩⟩,⟨⟨⟨Z141,Z4947,Z141,Z141⟩,⟨(R u93 Z1293 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R (R Z2291 u106 106) u124 124),Z3489⟩,⟨⟨(R Z404 u80 80),(R Z5228 u106 106),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1493 93),(R (R (R (R Z7437 u16 16) u28 28) u44 44) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2577 49),Z3735⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5449,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,(R Z7734 u44 44),Z1821,Z1821⟩,(R u127 Z2818 127),Z4211⟩,⟨⟨Z1095,Z5643,Z1095,Z1095⟩,Z2042,(R (R u60 (R Z3073 u44 44) 60) u64 64),Z4774⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4975,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1375,(R Z6855 u64 64),Z1375,Z1375⟩,(R u45 Z2330 45),Z3564⟩,⟨⟨Z521,Z5259,Z521,Z521⟩,⟨(R u93 Z1590 93),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2626,Z3810⟩,⟨⟨Z924,Z5494,Z924,Z924⟩,⟨Z1859,(R (R Z7822 u44 44) u64 64),Z1859,Z1859⟩,(R (R Z2865 u24 24) u64 64),Z4379⟩,⟨⟨Z1161,Z5694,Z1161,Z1161⟩,(R u103 Z2063 103),(R u127 (R (R Z3258 u111 111) u125 125) 127),Z4813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1199,(R Z5769 u106 106),Z1199,Z1199⟩,(R (R Z2162 u10 10) u44 44),Z3335⟩,⟨⟨Z314,Z5017,Z314,Z314⟩,⟨Z1440,(R (R Z7398 u16 16) u80 80),Z1440,Z1440⟩,(R u49 Z2505 49),Z3633⟩,⟨⟨Z559,Z5336,Z559,Z559⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7501 u24 24) u28 28),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2713 113),Z3868⟩,⟨⟨Z992,(R Z5552 u106 106),Z992,Z992⟩,Z1936,(R u113 Z2928 113),Z4536⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4922,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1252,(R (R (R Z6303 u16 16) u24 24) u80 80),Z1252,Z1252⟩,Z2235,Z3432⟩,⟨⟨(R u103 Z346 103),Z5210,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1470 29),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2531 49),Z3707⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5425,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1786 u39 39),(R (R Z7668 u24 24) u44 44),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u126 Z2774 126),Z4069⟩,⟨⟨Z1042,Z5602,Z1042,Z1042⟩,(R u103 Z2007 103),(R u60 Z3003 60),Z4736⟩⟩,⟨⟨⟨Z164,Z4955,Z164,Z164⟩,⟨(R (R Z1328 u10 10) u28 28),(R (R Z6789 u16 16) u80 80),(R (R Z1328 u10 10) u28 28),(R (R Z1328 u10 10) u28 28)⟩,(R u45 Z2298 45),Z3500⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5236,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u29 Z1505 29),(R (R (R Z7442 u16 16) u28 28) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2588 49),Z3759⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,(R Z7747 u64 64),Z1828,Z1828⟩,(R u127 (R u103 Z2827 103) 127),Z4231⟩,⟨⟨(R Z1117 u24 24),Z5657,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2046,(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),Z4779⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4984 u106 106),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1383 u28 28),(R Z6863 u44 44),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u45 Z2386 45),Z3572⟩,⟨⟨Z536,Z5264,Z536,Z536⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u60 Z2645 60),Z3820⟩,⟨⟨(R Z934 u66 66),Z5512,(R Z934 u66 66),(R Z934 u66 66)⟩,Z1863,Z2875,Z4406⟩,⟨⟨(R Z1172 u24 24),Z5711,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2070,(R u127 (R (R Z3263 u111 111) u125 125) 127),Z4820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1232,(R Z5797 u106 106),Z1232,Z1232⟩,(R Z2211 u44 44),Z3351⟩,⟨⟨(R u103 Z330 103),Z5025,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1445,(R (R Z7405 u16 16) u80 80),Z1445,Z1445⟩,(R u113 Z2510 113),Z3641⟩,⟨⟨Z565,Z5364,Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7546 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2734,Z3982⟩,⟨⟨Z1016,(R Z5567 u106 106),Z1016,Z1016⟩,(R Z1949 u6 6),(R Z2942 u125 125),Z4602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4926,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1260 29),(R (R Z6315 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R Z2240 u111 111),Z3439⟩,⟨⟨(R (R (R Z377 u6 6) u16 16) u24 24),(R Z5215 u106 106),(R (R (R Z377 u6 6) u16 16) u24 24),(R (R (R Z377 u6 6) u16 16) u24 24)⟩,⟨(R u29 Z1474 29),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2551 113),Z3713⟩,⟨⟨(R Z746 u16 16),Z5434,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z1798 103),(R (R Z7696 u28 28) u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u126 Z2780 126),Z4103⟩,⟨⟨(R u29 Z1057 29),Z5613,(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u103 Z2022 103),(R Z3025 u63 63),Z4742⟩⟩,⟨⟨⟨Z175,Z4962,Z175,Z175⟩,⟨(R u74 Z1336 74),(R Z6807 u28 28),(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u45 Z2303 45),Z3530⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z5242,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨(R u29 Z1556 29),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2603 113),Z3763⟩,⟨⟨Z900,Z5468,Z900,Z900⟩,⟨Z1837,Z7770,Z1837,Z1837⟩,(R u127 Z2831 127),Z4239⟩,⟨⟨(R u70 Z1124 70),Z5668,(R u70 Z1124 70),(R u70 Z1124 70)⟩,Z2050,(R u126 (R (R Z3206 u94 94) u125 125) 126),Z4800⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),Z4991,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1395,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1395,Z1395⟩,(R (R Z2457 u16 16) u44 44),Z3578⟩,⟨⟨Z543,Z5273,Z543,Z543⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z7472 u16 16) u44 44) u80 80),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,Z2664,Z3829⟩,⟨⟨Z967,Z5521,Z967,Z967⟩,Z1868,Z2882,Z4470⟩,⟨⟨Z1179,Z5719,Z1179,Z1179⟩,Z2076,(R u127 Z3298 127),(R Z4831 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4872,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1237,Z5807,Z1237,Z1237⟩,Z2217,Z3385⟩,⟨⟨(R u103 Z335 103),Z5043,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1453,(R (R (R Z7412 u16 16) u28 28) u80 80),Z1453,Z1453⟩,(R u113 Z2515 113),Z3647⟩,⟨⟨(R u74 Z593 74),Z5377,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1735,(R (R Z7637 u24 24) u28 28),Z1735,Z1735⟩,Z2750,Z4006⟩,⟨⟨Z1033,Z5577,Z1033,Z1033⟩,(R u70 Z1960 70),(R u60 Z2961 60),(R Z4651 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4931,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2277,Z3464⟩,⟨⟨(R u70 Z383 70),Z5222,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u29 Z1481 29),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u113 Z2556 113),Z3719⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z5439,(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨(R u103 Z1809 103),(R (R Z7712 u28 28) u44 44),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2794,Z4202⟩,⟨⟨(R u93 Z1082 93),Z5621,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R u103 Z2028 103) u111 111),(R u127 Z3043 127),Z4769⟩⟩,⟨⟨⟨Z186,Z4970,Z186,Z186⟩,⟨(R u74 Z1353 74),(R Z6841 u44 44),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u45 Z2307 45),Z3536⟩,⟨⟨Z512,(R Z5251 u106 106),Z512,Z512⟩,⟨(R u93 Z1580 93),(R (R Z7453 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2613 113),Z3773⟩,⟨⟨Z907,Z5476,Z907,Z907⟩,⟨Z1849,(R Z7797 u44 44),Z1849,Z1849⟩,Z2843,Z4350⟩,⟨⟨(R u70 Z1140 70),Z5676,(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u103 Z2059 103),(R u127 Z3242 127),(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),Z5002,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1404,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1404,Z1404⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3613⟩,⟨⟨Z548,Z5281,Z548,Z548⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z7479 u16 16) u80 80),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,(R Z2676 u124 124),Z3854⟩,⟨⟨Z972,Z5532,Z972,Z972⟩,(R u45 Z1879 45),Z2887,Z4498⟩,⟨⟨Z1184,(R Z5733 u106 106),Z1184,Z1184⟩,(R u45 Z2090 45),(R u126 Z3305 126),Z4840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4850,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1196,(R Z5754 u106 106),Z1196,Z1196⟩,(R (R Z2158 u10 10) u44 44),Z3327⟩,⟨⟨Z300,Z5008,Z300,Z300⟩,⟨Z1410,(R (R Z7342 u24 24) u64 64),Z1410,Z1410⟩,(R (R (R Z2485 u80 80) u110 110) u111 111),Z3618⟩,⟨⟨Z556,Z5299,Z556,Z556⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2682 49),Z3863⟩,⟨⟨Z986,Z5538,Z986,Z986⟩,(R u109 (R u103 Z1911 103) 109),(R u49 Z2895 49),Z4533⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4890,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1249,(R (R Z6111 u16 16) u80 80),Z1249,Z1249⟩,Z2229,Z3403⟩,⟨⟨Z343,Z5204,Z343,Z343⟩,⟨(R Z1465 u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u49 Z2523 49),Z3677⟩,⟨⟨(R u74 Z607 74),Z5418,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R Z7659 u24 24) u64 64),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u126 Z2768 126),Z4030⟩,⟨⟨Z1039,Z5598,Z1039,Z1039⟩,(R Z1971 u110 110),(R (R Z2996 u106 106) u124 124),Z4694⟩⟩,⟨⟨⟨Z146,Z4952,Z146,Z146⟩,⟨Z1304,(R (R Z6785 u16 16) u80 80),Z1304,Z1304⟩,(R (R Z2292 u106 106) u124 124),Z3491⟩,⟨⟨(R Z429 u10 10),Z5229,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R Z7438 u16 16) u28 28) u80 80),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,(R u49 Z2578 49),Z3737⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5450,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1822,(R Z7740 u64 64),Z1822,Z1822⟩,(R u103 Z2819 103),Z4215⟩,⟨⟨Z1102,Z5653,Z1102,Z1102⟩,Z2043,(R (R u60 (R Z3074 u28 28) 60) u64 64),Z4775⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4979,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1380,(R Z6856 u44 44),Z1380,Z1380⟩,(R u45 Z2331 45),Z3566⟩,⟨⟨Z522,(R Z5261 u106 106),Z522,Z522⟩,⟨(R u93 Z1591 93),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2628,Z3811⟩,⟨⟨Z927,Z5495,Z927,Z927⟩,⟨Z1860,(R (R Z7832 u44 44) u64 64),Z1860,Z1860⟩,(R (R Z2866 u24 24) u64 64),Z4386⟩,⟨⟨Z1167,Z5698,Z1167,Z1167⟩,(R u103 Z2064 103),(R u127 (R Z3259 u125 125) 127),Z4815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4855,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1200,Z5774,Z1200,Z1200⟩,Z2189,Z3337⟩,⟨⟨Z317,(R Z5022 u106 106),Z317,Z317⟩,⟨Z1441,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1441,Z1441⟩,(R u113 Z2506 113),Z3635⟩,⟨⟨Z560,Z5341,Z560,Z560⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7505 u24 24) u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2714 113),Z3875⟩,⟨⟨Z993,Z5553,Z993,Z993⟩,(R Z1946 u6 6),(R u113 Z2933 113),Z4538⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4923,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1253,(R (R (R Z6305 u16 16) u28 28) u80 80),Z1253,Z1253⟩,(R Z2236 u111 111),Z3433⟩,⟨⟨Z347,Z5211,Z347,Z347⟩,⟨(R u29 Z1471 29),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2532 49),Z3708⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5426,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1788 u39 39),(R (R Z7669 u24 24) u44 44),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u126 Z2775 126),Z4078⟩,⟨⟨(R u29 Z1044 29),Z5603,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u103 Z2009 103),(R u60 Z3007 60),Z4737⟩⟩,⟨⟨⟨Z165,Z4957,Z165,Z165⟩,⟨(R Z1329 u28 28),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R u45 Z2299 45),Z3503⟩,⟨⟨(R u65 Z446 65),Z5237,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),Z1553,Z1553⟩,(R u49 Z2589 49),Z3760⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5458,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1830,(R Z7748 u44 44),Z1830,Z1830⟩,(R u127 Z2828 127),Z4234⟩,⟨⟨(R (R Z1118 u6 6) u24 24),Z5658,(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,Z2047,(R u45 (R u29 Z3125 29) 45),Z4780⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4985,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1384 u28 28),(R (R Z6868 u44 44) u64 64),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u45 Z2395 45),Z3574⟩,⟨⟨Z539,Z5268,Z539,Z539⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u60 Z2646 60),Z3823⟩,⟨⟨Z936,(R Z5514 u106 106),Z936,Z936⟩,Z1864,Z2877,Z4427⟩,⟨⟨Z1175,Z5712,Z1175,Z1175⟩,Z2071,(R u127 (R u126 Z3292 126) 127),Z4821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1233,(R Z5798 u106 106),Z1233,Z1233⟩,(R Z2212 u44 44),Z3352⟩,⟨⟨Z332,(R Z5036 u106 106),Z332,Z332⟩,⟨Z1447,(R (R Z7407 u16 16) u80 80),Z1447,Z1447⟩,(R u113 Z2511 113),Z3642⟩,⟨⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R Z5366 u106 106),(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44)⟩,⟨Z1723,(R (R Z7571 u24 24) u44 44),Z1723,Z1723⟩,Z2737,Z3994⟩,⟨⟨Z1022,(R Z5568 u106 106),Z1022,Z1022⟩,(R Z1950 u6 6),Z2946,Z4603⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4927,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1261 29),(R (R (R Z6323 u16 16) u44 44) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R Z2241 u111 111),Z3460⟩,⟨⟨(R (R (R Z379 u6 6) u16 16) u24 24),Z5216,(R (R (R Z379 u6 6) u16 16) u24 24),(R (R (R Z379 u6 6) u16 16) u24 24)⟩,⟨(R u29 Z1475 29),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2553 113),Z3715⟩,⟨⟨(R Z747 u16 16),(R Z5436 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1799,(R (R Z7704 u28 28) u64 64),Z1799,Z1799⟩,Z2783,Z4190⟩,⟨⟨(R u93 Z1070 93),(R Z5618 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R u103 Z2024 103) u111 111),(R u127 Z3037 127),(R Z4744 u106 106)⟩⟩,⟨⟨⟨Z176,Z4966,Z176,Z176⟩,⟨(R u74 Z1343 74),(R Z6811 u44 44),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u45 Z2304 45),Z3531⟩,⟨⟨(R u78 (R u74 Z491 74) 78),Z5243,(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,⟨(R u29 Z1564 29),(R (R Z7447 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2604 113),Z3764⟩,⟨⟨Z901,Z5469,Z901,Z901⟩,⟨Z1846,(R Z7776 u44 44),Z1846,Z1846⟩,(R u127 (R u103 Z2833 103) 127),Z4258⟩,⟨⟨(R u70 Z1131 70),(R Z5673 u106 106),(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R Z2053 u39 39),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z4801⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4993,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1400,(R (R (R Z7071 u16 16) u28 28) u80 80),Z1400,Z1400⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3579⟩,⟨⟨Z545,(R Z5278 u106 106),Z545,Z545⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,Z2670,Z3830⟩,⟨⟨Z968,Z5522,Z968,Z968⟩,Z1869,Z2883,Z4471⟩,⟨⟨Z1181,Z5720,Z1181,Z1181⟩,Z2082,(R u127 Z3299 127),Z4833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4883 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1238,(R Z5838 u106 106),Z1238,Z1238⟩,Z2218,Z3393⟩,⟨⟨(R u103 Z336 103),Z5047,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1456,(R (R (R Z7416 u16 16) u44 44) u80 80),Z1456,Z1456⟩,(R u113 Z2517 113),Z3651⟩,⟨⟨(R u74 Z594 74),(R Z5383 u106 106),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1736,(R (R Z7638 u24 24) u28 28),Z1736,Z1736⟩,(R Z2755 u62 62),Z4007⟩,⟨⟨Z1035,Z5587,Z1035,Z1035⟩,Z1962,(R u60 Z2962 60),(R Z4655 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4932,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2286,Z3465⟩,⟨⟨(R u70 Z391 70),Z5224,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u29 Z1483 29),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2557 113),Z3722⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z5443,(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨Z1815,(R Z7718 u28 28),Z1815,Z1815⟩,(R (R Z2808 u39 39) u63 63),Z4206⟩,⟨⟨(R u93 Z1083 93),(R Z5633 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R u103 Z2029 103) u111 111),(R u127 Z3044 127),Z4770⟩⟩,⟨⟨⟨Z187,(R Z4972 u106 106),Z187,Z187⟩,⟨(R Z1355 u94 94),(R Z6847 u64 64),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u45 Z2312 45),Z3538⟩,⟨⟨Z516,Z5253,Z516,Z516⟩,⟨(R u93 Z1581 93),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2614 113),Z3774⟩,⟨⟨Z908,Z5477,Z908,Z908⟩,⟨Z1852,(R Z7798 u44 44),Z1852,Z1852⟩,Z2852,Z4354⟩,⟨⟨(R Z1143 u94 94),(R Z5688 u106 106),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u103 Z2060 103),(R u127 Z3244 127),Z4807⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),Z5003,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1406,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1406,Z1406⟩,Z2478,Z3614⟩,⟨⟨Z550,(R Z5292 u106 106),Z550,Z550⟩,⟨Z1641,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1641,Z1641⟩,(R Z2678 u124 124),Z3855⟩,⟨⟨Z979,Z5533,Z979,Z979⟩,(R u45 Z1880 45),Z2890,Z4518⟩,⟨⟨Z1187,(R Z5734 u106 106),Z1187,Z1187⟩,(R u109 Z2121 109),Z3318,(R Z4842 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20524 ok20524)
