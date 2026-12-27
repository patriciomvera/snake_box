import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s24969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008885487810928656) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 7896026211044618059816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151800) (lf 108861046964236) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1941677)) (node (node (lf 1122313) (lf 1008901980485435427) (lf 1122313) (lf 1122313)) (node (lf 15906218155) (lf 9298122882434240004148) (lf 15906218155) (lf 15906218155)) (node (lf 1933508) (lf 108862657576996) (lf 1933508) (lf 1933508)) (lf 7047159865)) (node (node (lf 6420178585566483398790) (lf 6641539514444890226704) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973740181) (lf 1130494776001740822) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288969) (lf 7305739405685070168100) (lf 6510288969) (lf 6510288969)) (lf 3490077)) (node (node (lf 7896026205551489900678) (lf 8264925054926368129048) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825541145) (lf 1130538759554515012) (lf 3825541145) (lf 3825541145)) (lf 8929278100447367282850) (lf 3244369))) (node (node (node (lf 1204363) (lf 1008889885857701912) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 7084360466799689891884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613957) (lf 101164599672846) (lf 1613957) (lf 1613957)) (lf 1941737)) (node (node (lf 110511187370117) (lf 963870386754863158) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745452199) (lf 8265105225299742343240) (lf 11745452199) (lf 11745452199)) (node (lf 1513262256791027728) (lf 108863999754296) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 1153060609606975676)) (node (node (lf 3422740499) (lf 7379481334988652527632) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 16845946950) (lf 1499191) (lf 1499191)) (node (lf 778323) (lf 8560262117887677497380) (lf 778323) (lf 778323)) (lf 3260711)) (node (node (lf 119307280507017) (lf 8265042148516679974936) (lf 119307280507017) (lf 119307280507017)) (node (lf 499755) (lf 1130538760896692312) (lf 499755) (lf 499755)) (lf 16443547845) (lf 3539297))) (node (node (node (lf 4630814725) (lf 963877533244899358) (lf 4630814725) (lf 4630814725)) (node (lf 12416524455) (lf 8265105209906579554348) (lf 12416524455) (lf 12416524455)) (node (lf 40136939708425) (lf 9076536752677232869390) (lf 40136939708425) (lf 40136939708425)) (lf 68727329300533)) (node (node (lf 765696608578928779) (lf 1008913531800387648) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 12953428137) (lf 1130522262853320712) (lf 12953428137) (lf 12953428137)) (node (lf 134154513055892) (lf 118760544075846) (lf 134154513055892) (lf 134154513055892)) (lf 3227907)) (node (node (lf 10268876933) (lf 9298023783451228373008) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091735) (lf 1130534359360454692) (lf 105015777091735) (lf 105015777091735)) (node (lf 778271) (lf 8560181070686570725444) (lf 778271) (lf 778271)) (lf 3473717)) (node (node (lf 156136825651212) (lf 6641611579735509680158) (lf 156136825651212) (lf 156136825651212)) (node (lf 532541) (lf 101164197019656) (lf 532541) (lf 532541)) (lf 15638257831) (lf 3482023))) (node (node (node (lf 1543626759) (lf 819749701120606252) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 7896107279136445759534) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 101165136543766) (lf 57730333745161) (lf 57730333745161)) (lf 135805995245751)) (node (node (lf 25840603750407) (lf 1135024766928781398) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308936883) (lf 1130504671069667342) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 17181769832) (lf 135804250415303) (lf 135804250415303)) (lf 3375377)) (node (node (lf 100615582834835) (lf 7379454317788934766616) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655861) (lf 1130511270958104632) (lf 3825655861) (lf 3825655861)) (lf 843877) (lf 3506497)) (node (node (lf 1351843) (lf 8265006123018195828766) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 8560117987306438590472) (lf 12953575583) (lf 12953575583)) (lf 16040960235) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 711652308504789016) (lf 548875) (lf 548875)) (node (lf 30239724216359) (lf 7896107275837910876200) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 134149814779916) (lf 680003) (lf 680003)) (lf 7449960495)) (node (node (lf 40134926082057) (lf 1135002774548742190) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218149) (lf 9298023804341949300790) (lf 15906218149) (lf 15906218149)) (node (lf 15839297676) (lf 130852890460196) (lf 15839297676) (lf 15839297676)) (lf 1693417238545760312)) (node (node (lf 44531361898505) (lf 7895918111459421437968) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859493557) (lf 1130531059885998102) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101272279) (lf 8781478931584518651940) (lf 15101272279) (lf 15101272279)) (lf 3440927)) (node (node (lf 31337759301653) (lf 7379508360984463310872) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719529) (lf 1130531063107223622) (lf 106115288719529) (lf 106115288719529)) (lf 7047258149) (lf 3490135))) (node (node (node (lf 1597587) (lf 774708756708950046) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 9297969755648862617644) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 127552879132686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986913395)) (node (node (lf 110512261243017) (lf 1008906378532118582) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040452263) (lf 1130484879457419272) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 129754720993336) (lf 14430134419) (lf 14430134419)) (lf 25636552798)) (node (node (lf 14161207443) (lf 6715425569931664982032) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 15838961772) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 9076770951952484466724) (lf 1826971) (lf 1826971)) (lf 3457321)) (node (node (lf 119309428007061) (lf 9298167903037351002136) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548467) (lf 1130538762775740532) (lf 1548467) (lf 1548467)) (lf 7449944167) (lf 3309923))) (node (node (node (lf 13221568645) (lf 774711505823563816) (lf 13221568645) (lf 13221568645)) (node (lf 12416524453) (lf 7379508373079091216430) (lf 12416524453) (lf 12416524453)) (node (lf 57730333745223) (lf 90169885884436) (lf 57730333745223) (lf 57730333745223)) (lf 16980549813)) (node (node (lf 3020005381) (lf 963880277192015939) (lf 3020005381) (lf 3020005381)) (node (lf 12953395345) (lf 1130538755527983112) (lf 12953395345) (lf 12953395345)) (node (lf 48934106488855) (lf 17181491270) (lf 48934106488855) (lf 48934106488855)) (lf 3350935)) (node (node (lf 1237015) (lf 8265105194513416765456) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 140754334023716) (lf 135802102669463) (lf 135802102669463)) (lf 1827031) (lf 3506487)) (node (node (lf 157236471259158) (lf 7895990176750040891422) (lf 157236471259158) (lf 157236471259158)) (node (lf 8389107765) (lf 118756383326216) (lf 8389107765) (lf 8389107765)) (lf 16577781959) (lf 3187075))) (node (node (node (lf 4764917767) (lf 878307491996762156) (lf 4764917767) (lf 4764917767)) (node (lf 24741897609229) (lf 9298122879135705120814) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906183) (lf 17181098006) (lf 128107668906183) (lf 128107668906183)) (lf 1112522164304265398)) (node (node (lf 9731956875) (lf 5829855753602429288464) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579221) (lf 1130493676355878932) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571270) (lf 17181818990) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195157)) (node (node (lf 118208171548823) (lf 6420241640352802766872) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772715033) (lf 1044936279022436408) (lf 31339772715033) (lf 31339772715033)) (lf 1925349) (lf 3195205)) (node (node (lf 1351717) (lf 9298059819944828796958) (lf 1351717) (lf 1351717)) (node (lf 864796144030826654) (lf 891787498379329544) (lf 864796144030826654) (lf 864796144030826654)) (lf 68726792478765) (lf 98966985793588)))) (node (node (node (node (lf 1138821) (lf 819738698689306648) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 9298122875837170237480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 6789140486433576091660) (lf 1613893) (lf 1613893)) (lf 1958119)) (node (node (lf 79791760605869320014209030) (lf 963869282075697204) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 9298122883533751631926) (lf 1433647) (lf 1433647)) (node (lf 15973531790) (lf 101166210285606) (lf 15973531790) (lf 15973531790)) (lf 2072701)) (node (node (lf 79724190736521) (lf 7084306408210998558736) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460757) (lf 16845668388) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709622509721) (lf 7305793448880598712356) (lf 123709622509721) (lf 123709622509721)) (lf 3178789)) (node (node (lf 31337759285257) (lf 7084369463003828371480) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 1130538759688732742) (lf 106115288703129) (lf 106115288703129)) (lf 7852564549) (lf 3490139))) (node (node (node (lf 1409359877) (lf 878300893987373086) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 9297978762848117375020) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023060679) (lf 17181032462) (lf 127008023060679) (lf 127008023060679)) (lf 16443662547)) (node (node (lf 7379454317793297612932) (lf 900825483422752832) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8781505959233624260750) (lf 1130493675550572552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14161584277) (lf 17181376568) (lf 14161584277) (lf 14161584277)) (lf 17249050817)) (node (node (lf 3556941843) (lf 8264952072126085890064) (lf 3556941843) (lf 3556941843)) (node (lf 65424633159703) (lf 16846340214) (lf 65424633159703) (lf 65424633159703)) (node (lf 794717) (lf 8560118003799113007142) (lf 794717) (lf 794717)) (lf 3506477)) (node (node (lf 972878684850667668) (lf 8264898036627138740254) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564843) (lf 6124958618387998687240) (lf 1564843) (lf 1564843)) (lf 7449927751) (lf 3228009))) (node (node (node (lf 11074183301) (lf 864783498371137576) (lf 11074183301) (lf 11074183301)) (node (lf 12416524425) (lf 7084369475098456277038) (lf 12416524425) (lf 12416524425)) (node (lf 57729796874309) (lf 118757188632596) (lf 57729796874309) (lf 57729796874309)) (lf 974963)) (node (node (lf 11611021453) (lf 1135017068199903304) (lf 11611021453) (lf 11611021453)) (node (lf 864786797510852752) (lf 747682759690207244) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 103366625961301253300994070) (lf 15972810832) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3383707)) (node (node (lf 30238650343447) (lf 6420178589958019465240) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 1130512369261789222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1585320401457348696) (lf 3473723)) (node (node (lf 999903581552459926) (lf 7379508364282998194206) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559221) (lf 135249057988616) (lf 12953559221) (lf 12953559221)) (lf 1908841) (lf 3416479))) (node (node (node (lf 11208302727) (lf 1008900885470511148) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 7379562419573154644020) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 7305649325995941199894) (lf 119310502109321) (lf 119310502109321)) (lf 7986913369)) (node (node (lf 10671497359) (lf 6641512492847125954576) (lf 10671497359) (lf 10671497359)) (node (lf 64325255864357) (lf 137998642053140) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061472918) (lf 6789149506826970382372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227927)) (node (node (lf 100615985488019) (lf 7895981166252251250712) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542169) (lf 1130538758749208632) (lf 35737953542169) (lf 35737953542169)) (lf 1925351) (lf 3162439)) (node (node (lf 88255274378863047984037892) (lf 7379472340983537303592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223011896) (lf 6124958620587021942796) (lf 175926223011896) (lf 175926223011896)) (lf 1639378441399517228) (lf 783715955024183312)))) (node (node (node (node (lf 1138823) (lf 900827138058944536) (lf 1138823) (lf 1138823)) (node (lf 6715398561535624495238) (lf 7379481350381815316524) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940559313576148996) (lf 8560027917512914272268) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1958125)) (node (node (lf 110511187370119) (lf 1135006073083625524) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049777679) (lf 9298059838636526469184) (lf 61026049777679) (lf 61026049777679)) (node (lf 184724396580936) (lf 134151559610406) (lf 184724396580936) (lf 184724396580936)) (lf 14020088509751603462204)) (node (node (lf 79724123619464) (lf 8264916043329066860560) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 16845832248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564270233) (lf 8560181053094384680996) (lf 14564270233) (lf 14564270233)) (lf 3326245)) (node (node (lf 10330573028832560988180) (lf 7896071238244798824472) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 864792845495992472) (lf 138005084799056) (lf 864792845495992472) (lf 864792845495992472)) (lf 15638241477) (lf 3408225))) (node (node (node (lf 2483134469) (lf 900806791724818462) (lf 2483134469) (lf 2483134469)) (node (lf 10920940896786378440712) (lf 9298023798844391161900) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1646665) (lf 7305649321597894688782) (lf 1646665) (lf 1646665)) (lf 8389566579)) (node (node (lf 1006739467) (lf 963875879145463872) (lf 1006739467) (lf 1006739467)) (node (lf 1433769) (lf 1130504670667014152) (lf 1433769) (lf 1433769)) (node (lf 16443285653) (lf 127556503011396) (lf 16443285653) (lf 16443285653)) (lf 3162371)) (node (node (lf 99516071190675) (lf 8264961079325340647440) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957927) (lf 1130504672546062372) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 1153055657374416952) (lf 794719) (lf 794719)) (lf 3277107)) (node (node (lf 1269907) (lf 7084324430306089467934) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 6124994647185017716744) (lf 2056347) (lf 2056347)) (lf 6912794663) (lf 3244397))) (node (node (node (lf 1006706695) (lf 1008898681950724136) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 7379562416274619760686) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 7305649324896429572116) (lf 57729259970569) (lf 57729259970569)) (lf 7986667575)) (node (node (lf 17043571204107) (lf 1008923970718318659) (lf 17043571204107) (lf 17043571204107)) (node (lf 7717969971) (lf 1130538755796418572) (lf 7717969971) (lf 7717969971)) (node (lf 103367511432038389123694614) (lf 134154915053656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3326217)) (node (node (lf 47832447049751) (lf 7895918115857467949080) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 1130534359494672422) (lf 1515577) (lf 1515577)) (lf 15101313240) (lf 3375425)) (node (node (lf 303139) (lf 7084369466302363254814) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 8560027915313891016712) (lf 16980091061) (lf 16980091061)) (lf 15638257865) (lf 3539325))) (node (node (node (lf 13355835527) (lf 810743601377476654) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856059404) (lf 7896107282434980642868) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 972888033719779464) (lf 7305658333195195957270) (lf 972888033719779464) (lf 972888033719779464)) (lf 7986683961)) (node (node (lf 11745222795) (lf 8264825971336519286800) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 1130534358286712852) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288983) (lf 8560036937906308562980) (lf 6510288983) (lf 6510288983)) (lf 3375389)) (node (node (lf 6715326495144419672198) (lf 6715398552731947221016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639449) (lf 1130522266879852612) (lf 3825639449) (lf 3825639449)) (lf 1925315) (lf 3293511)) (node (node (lf 125906229469349) (lf 7379508369780556333096) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559295) (lf 90169349013516) (lf 17248559295) (lf 17248559295)) (lf 1941733) (lf 864780748316999696))))) (node (node (node (node (node (lf 90117) (lf 1008895936393117712) (lf 90117) (lf 90117)) (node (lf 8412526037914533249156) (lf 8264961092519480180776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 9395896332) (lf 565315) (lf 565315)) (lf 16980484325)) (node (node (lf 22541666230281) (lf 1008901984982138926) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125925) (lf 9298167918430513791028) (lf 130303739125925) (lf 130303739125925)) (node (lf 1605772) (lf 11006509092) (lf 1605772) (lf 1605772)) (lf 1693418338862825560)) (node (node (lf 1187857) (lf 6715326490739862650896) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 1130504671606538262) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287234073) (lf 7969822192339821985828) (lf 53332287234073) (lf 53332287234073)) (lf 3522845)) (node (node (lf 7896026205551422750854) (lf 9297942723055982067736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719541) (lf 140754334285892) (lf 106115288719541) (lf 106115288719541)) (lf 7315726437) (lf 3359063))) (node (node (node (lf 1335435) (lf 1134996726496591896) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 7379508371979579588652) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 108861181181966) (lf 1630279) (lf 1630279)) (lf 2105581)) (node (node (lf 110512261111941) (lf 963870381587324982) (lf 110512261111941) (lf 110512261111941)) (node (lf 11745452175) (lf 9298122893429356281928) (lf 11745452175) (lf 11745452175)) (node (lf 1761491) (lf 12348686392) (lf 1761491) (lf 1761491)) (lf 1153060609606910140)) (node (node (lf 10134659219) (lf 7895990169053459496976) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 2056272) (lf 31339772796967) (lf 31339772796967)) (node (lf 1558297154291384394) (lf 8707836070477622345764) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3309863)) (node (node (lf 119309428007063) (lf 9298059816646293913624) (lf 119309428007063) (lf 119309428007063)) (node (lf 417835) (lf 1130537662458789992) (lf 417835) (lf 417835)) (lf 16443547813) (lf 3162467))) (node (node (node (lf 9463472261) (lf 1008893184392585246) (lf 9463472261) (lf 9463472261)) (node (lf 11342766217) (lf 9298122878036193493036) (lf 11342766217) (lf 11342766217)) (node (lf 48933703852103) (lf 6789149494732342476814) (lf 48933703852103) (lf 48933703852103)) (lf 16980549875)) (node (node (lf 1155085) (lf 1135012670153392192) (lf 1155085) (lf 1155085)) (node (lf 1417385) (lf 1044920334828765192) (lf 1417385) (lf 1417385)) (node (lf 134154915709076) (lf 127556637229126) (lf 134154915709076) (lf 134154915709076)) (lf 3260675)) (node (node (lf 12147957909) (lf 7896107262643771342864) (lf 12147957909) (lf 12147957909)) (node (lf 135802505339063) (lf 1130537657895387172) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101321431) (lf 972885277557784644) (lf 15101321431) (lf 15101321431)) (lf 3359031)) (node (node (lf 1279072875734794252) (lf 6715398556030482104350) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8389140541) (lf 107761266884616) (lf 8389140541) (lf 8389140541)) (lf 16577847527) (lf 3252619))) (node (node (node (lf 2617368583) (lf 864785690750451747) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 8265042160611307880494) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125765) (lf 108861718052886) (lf 119310502125765) (lf 119310502125765)) (lf 135805928259798)) (node (node (lf 9961376916589078724614) (lf 1135030262339436640) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12282388627) (lf 1130512367651176462) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 135255768875116) (lf 119311441649815) (lf 119311441649815)) (lf 3408145)) (node (node (lf 118207768879251) (lf 7895963151853741735960) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558569) (lf 1130512370469748792) (lf 35737953558569) (lf 35737953558569)) (lf 876645) (lf 3522881)) (node (node (lf 1368227) (lf 9298023791147809767454) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 7305793433487435923464) (lf 12819292335) (lf 12819292335)) (lf 15906726059) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 774708756306296856) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 8265042157312772997160) (lf 56628540203047) (lf 56628540203047)) (node (lf 1614019) (lf 135249326424076) (lf 1614019) (lf 1614019)) (lf 7449927727)) (node (node (lf 79791760533807327459983364) (lf 819754099167117364) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12684992653) (lf 7896107283534492270646) (lf 12684992653) (lf 12684992653)) (node (lf 16040648847) (lf 134151425392676) (lf 16040648847) (lf 16040648847)) (lf 2072827)) (node (node (lf 44531361882121) (lf 8264852992934283558928) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973625493) (lf 1130537656955863062) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 9002839860469435924516) (lf 14564384969) (lf 14564384969)) (lf 3473695)) (node (node (lf 48929945346069) (lf 7896017195049270280216) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719513) (lf 1130533262130511942) (lf 106115288719513) (lf 106115288719513)) (lf 7852630117) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 783715955963707422) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 7084369473998944649260) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430052551) (lf 129751902421006) (lf 14430052551) (lf 14430052551)) (lf 7852679219)) (node (node (lf 6198790635083801870468) (lf 1135007172595253302) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218744414351) (lf 1130485978969063432) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564352197) (lf 130854232637496) (lf 14564352197) (lf 14564352197)) (lf 25636487262)) (node (node (lf 7748434236364146507923) (lf 7084360451406527102992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 16846274670) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056403) (lf 9003056033251550101540) (lf 2056403) (lf 2056403)) (lf 3375405)) (node (node (lf 119309428007049) (lf 6715371534432717832222) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548459) (lf 140754334695542) (lf 1548459) (lf 1548459)) (lf 7047274567) (lf 3342691))) (node (node (node (lf 10000375941) (lf 783718705078321192) (lf 10000375941) (lf 10000375941)) (node (lf 11342749833) (lf 7896017207143898185774) (lf 11342749833) (lf 11342749833)) (node (lf 48933166964745) (lf 101165002326036) (lf 48933166964745) (lf 48933166964745)) (lf 16443547829)) (node (node (lf 9731940491) (lf 963880284506996808) (lf 9731940491) (lf 9731940491)) (node (lf 1581225) (lf 1130484879725854732) (lf 1581225) (lf 1581225)) (node (lf 65426915254295) (lf 14496235600) (lf 65426915254295) (lf 65426915254295)) (lf 3449251)) (node (node (lf 17044108140563) (lf 9298122862643030704144) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968320663) (lf 828753601303609382) (lf 135801968320663) (lf 135801968320663)) (lf 14967038111) (lf 3359035)) (node (node (lf 157236471259150) (lf 8264925058224903012382) (lf 157236471259150) (lf 157236471259150)) (node (lf 499757) (lf 127552476479496) (lf 499757) (lf 499757)) (lf 16577781927) (lf 3219847))) (node (node (node (lf 4765048839) (lf 900814494413422636) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964965) (lf 9298167915131978907694) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125705) (lf 6125057705276382412822) (lf 119310502125705) (lf 119310502125705)) (lf 135805122822326)) (node (node (lf 87420906365063) (lf 6198790635077291409424) (lf 87420906365063) (lf 87420906365063)) (node (lf 29140480991253) (lf 1130494775867523092) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191327264458147414166) (lf 135256305746036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3277077)) (node (node (lf 100615582834823) (lf 6641602569237720039448) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655849) (lf 1130531062167699512) (lf 3825655849) (lf 3825655849)) (lf 1990885) (lf 3227973)) (node (node (lf 29140078370853) (lf 8265105202209998159902) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 7969885227341442498568) (lf 1581121) (lf 1581121)) (lf 68726792429613) (lf 878285499884830736)))) (node (node (node (node (lf 1204357) (lf 864780748853870616) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 9298167911833444024360) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459221259681833026) (lf 7231862344203410636812) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 1958063)) (node (node (lf 79791760605869320014209028) (lf 963877534721294388) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 25841409253391) (lf 9298167919530025418806) (lf 25841409253391) (lf 25841409253391)) (node (lf 15973728398) (lf 108862791794726) (lf 15973728398) (lf 15973728398)) (lf 1711436585663037500)) (node (node (lf 9731956877) (lf 8264898028930557345808) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 11141341222) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441666201) (lf 7969876235535350530084) (lf 119311441666201) (lf 119311441666201)) (lf 3195173)) (node (node (lf 48929945329673) (lf 8264961083723387158552) (lf 48929945329673) (lf 48929945329673)) (node (lf 101716973658265) (lf 140754334302278) (lf 101716973658265) (lf 101716973658265)) (lf 7852564517) (lf 3539291))) (node (node (node (lf 2483101701) (lf 819744752982736926) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 7379562415175108132908) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503909063) (lf 6125057700878335901710) (lf 15503909063) (lf 15503909063)) (lf 16577880275)) (node (node (lf 7379454317793767399558) (lf 900827140743299136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745468585) (lf 747682759421771784) (lf 11745468585) (lf 11745468585)) (node (lf 16443449541) (lf 108864805060676) (lf 16443449541) (lf 16443449541)) (lf 141304224555201)) (node (node (lf 3556974613) (lf 9297969740255699828752) (lf 3556974613) (lf 3556974613)) (node (lf 11437512781245968695334) (lf 2097307) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1024093) (lf 9002839861568947552294) (lf 1024093) (lf 1024093)) (lf 3359023)) (node (node (lf 972878684850667656) (lf 6420241643651337650206) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056383) (lf 8559928836122088685576) (lf 2056383) (lf 2056383)) (lf 7449927719) (lf 3309929))) (node (node (node (lf 13221798021) (lf 963862690173468712) (lf 13221798021) (lf 13221798021)) (node (lf 15637881001) (lf 7896026214343152943150) (lf 15637881001) (lf 15637881001)) (node (lf 44535120437257) (lf 135249863294996) (lf 44535120437257) (lf 44535120437257)) (lf 974951)) (node (node (lf 11610988677) (lf 1135017065582231619) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 1130494775330652172) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 16509747280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178761)) (node (node (lf 47830836387863) (lf 6715326495137909162008) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 1130522264866586662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401457348688) (lf 3506491)) (node (node (lf 999903581552459918) (lf 7896017198347805163550) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559213) (lf 17180983304) (lf 12953559213) (lf 12953559213)) (lf 7047274537) (lf 3441021))) (node (node (node (lf 13355786375) (lf 1008900880973979692) (lf 13355786375) (lf 13355786375)) (node (lf 11068316684945203691532) (lf 7896071253637961613364) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595131529) (lf 7969732112650693017622) (lf 128106595131529) (lf 128106595131529)) (lf 7986913337)) (node (node (lf 11745239183) (lf 7084234350616960499728) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864341) (lf 1130522263658627092) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 7231871364596804927524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079)) (node (node (lf 118209782145171) (lf 8264916047727113371672) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543157) (lf 140754334187576) (lf 4362543157) (lf 4362543157)) (lf 1990887) (lf 3211591)) (node (node (lf 88255274414891845003001860) (lf 8264916056523206393896) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 21475369020) (lf 81373255860236) (lf 21475369020) (lf 21475369020)) (lf 1639378441399468076) (lf 810737552788455440)))) (node (node (node (node (lf 1204359) (lf 963853888912646168) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447522) (lf 7895990184446622285868) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1459221259480481796) (lf 81373390077966) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 17248936169)) (node (node (lf 110512261111943) (lf 1135014320561684532) (lf 110512261111943) (lf 110512261111943)) (node (lf 1360112928808026126) (lf 8265105220901695832128) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 184723389874192) (lf 135251071254566) (lf 184723389874192) (lf 184723389874192)) (lf 139104664527037)) (node (node (lf 1204243) (lf 9297933711458680799248) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 13154607172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627905540248) (lf 9002902910864219226148) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3162407)) (node (node (lf 10330573028832560971784) (lf 8265006119719660945432) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 864792845495894168) (lf 138005219033168) (lf 864792845495894168) (lf 864792845495894168)) (lf 15638241445) (lf 3473761))) (node (node (node (lf 4630618117) (lf 900806791725080606) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786378424328) (lf 7896107278036934131756) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535120453701) (lf 7969732108252646506510) (lf 44535120453701) (lf 44535120453701)) (lf 68727329415221)) (node (node (lf 9597722763) (lf 1008911876090232867) (lf 9597722763) (lf 9597722763)) (node (lf 12953444497) (lf 1130511267736879112) (lf 12953444497) (lf 12953444497)) (node (lf 134154915823812) (lf 135253084520516) (lf 134154915823812) (lf 134154915823812)) (lf 3187075)) (node (node (lf 10268876947) (lf 7379562399781945344016) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957911) (lf 891802896575283236) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510338079) (lf 1153056756886061112) (lf 6510338079) (lf 6510338079)) (lf 3326259)) (node (node (lf 1269899) (lf 7379472335485979164702) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 7305586267904576503816) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16040927463) (lf 3162479))) (node (node (node (lf 1543577607) (lf 1134999476013858856) (lf 1543577607) (lf 1543577607)) (node (lf 7181033515) (lf 7896071250339426730030) (lf 7181033515) (lf 7181033515)) (node (lf 57730333810761) (lf 7969732111551181389844) (lf 57730333810761) (lf 57730333810761)) (lf 7986896983)) (node (node (lf 17043571204103) (lf 1135024762163740707) (lf 17043571204103) (lf 17043571204103)) (node (lf 92487031301390908245950482) (lf 10403037198) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 135254426697816) (lf 119311441748119) (lf 119311441748119)) (lf 3162383)) (node (node (lf 84022336846697872777953286) (lf 8264852997332330070040) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953558581) (lf 1130537658029604902) (lf 35737953558581) (lf 35737953558581)) (lf 140752589668568) (lf 3408193)) (node (node (lf 319523) (lf 8264961087021922041886) (lf 319523) (lf 319523)) (node (lf 16980091053) (lf 6789149491433807593480) (lf 16980091053) (lf 16980091053)) (lf 15638012073) (lf 3359103))) (node (node (node (lf 11208417415) (lf 819750793317302307) (lf 11208417415) (lf 11208417415)) (node (lf 11068532865973856010252) (lf 8265042163909842763828) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044945627757707400) (lf 91270471270436) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7852597337)) (node (node (lf 96217938911367) (lf 9297843639466133225488) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 1130537656821645332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348761) (lf 9076545771971115532324) (lf 53332287348761) (lf 53332287348761)) (lf 3391773)) (node (node (lf 7895918115861830975622) (lf 7084333434206809341976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953443865) (lf 1130531062973005892) (lf 35737953443865) (lf 35737953443865)) (lf 1925283) (lf 3342663)) (node (node (lf 99517413499013) (lf 7896017203845363302440) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559225) (lf 91268860657676) (lf 12953559225) (lf 12953559225)) (lf 15906676909) (lf 864770297789153296))))) (node (node (node (node (node (lf 155653) (lf 1008885487811190800) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 8265006128515753967656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 118756651761676) (lf 581699) (lf 581699)) (lf 16980484269)) (node (node (lf 40133852274697) (lf 1008901980485607470) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992677) (lf 7896071254737473241142) (lf 12684992677) (lf 12684992677)) (node (lf 1933452) (lf 118758262374436) (lf 1933452) (lf 1933452)) (lf 1693418338862694456)) (node (node (lf 9346855575561) (lf 7084261372214724771856) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447589) (lf 1130511268676403222) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288921) (lf 8560118002699601379364) (lf 6510288921) (lf 6510288921)) (lf 3359007)) (node (node (lf 1253401) (lf 6715425574329711493144) (lf 1253401) (lf 1253401)) (node (lf 101717107974313) (lf 138001997496390) (lf 101717107974313) (lf 101717107974313)) (lf 7852597349) (lf 3408215))) (node (node (node (lf 1597579) (lf 1135014318682636312) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 7896017206044386557996) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504451858498) (lf 9530114062) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 2105577)) (node (node (lf 92919001391241) (lf 1008906378532012067) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819226791) (lf 9298167929425630068808) (lf 12819226791) (lf 12819226791)) (node (lf 1990867) (lf 118759604551736) (lf 1990867) (lf 1990867)) (lf 1139548161054703804)) (node (node (lf 14161191059) (lf 8264925050528321617936) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 16846094424) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 8781623046772594769956) (lf 1827027) (lf 1827027)) (lf 3326247)) (node (node (lf 101715094446217) (lf 8265105198911463276568) (lf 101715094446217) (lf 101715094446217)) (node (lf 172627352502314) (lf 1130538761970434152) (lf 172627352502314) (lf 172627352502314)) (lf 15369543845) (lf 3228003))) (node (node (node (lf 10000343173) (lf 1134993975838007326) (lf 10000343173) (lf 10000343173)) (node (lf 15637749927) (lf 9298167914032467279916) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874311) (lf 747675608838094862) (lf 57729796874311) (lf 57729796874311)) (lf 16443662517)) (node (node (lf 3020005387) (lf 1135014321366990912) (lf 3020005387) (lf 3020005387)) (node (lf 1581229) (lf 1130531058946473992) (lf 1581229) (lf 1581229)) (node (lf 1761367) (lf 134153707094086) (lf 1761367) (lf 1761367)) (lf 3293443)) (node (node (lf 12147925125) (lf 8265042144118633463824) (lf 12147925125) (lf 12147925125)) (node (lf 101717107859607) (lf 1130538757407031332) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 1044942872669454404) (lf 1843423) (lf 1843423)) (lf 3408183)) (node (node (lf 1302559) (lf 7084333437505344225310) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 108860778528776) (lf 4094074925) (lf 4094074925)) (lf 16040911047) (lf 3424633))) (node (node (node (lf 4764852231) (lf 864785697394393132) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 9298059828740921819182) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 10066984982) (lf 128106595147973) (lf 128106595147973)) (lf 135805928259766)) (node (node (lf 9961448974183116652550) (lf 1135030259721961539) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 10403086356) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 17181802604) (lf 135804250415255) (lf 135804250415255)) (lf 3457297)) (node (node (lf 87421443301511) (lf 8264898033328603856920) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558553) (lf 138001057972280) (lf 35737953558553) (lf 35737953558553)) (lf 106994141370981130044981282) (lf 3547567)) (node (node (lf 1400995) (lf 7896107270340352737310) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 882780299124572168) (lf 12819292319) (lf 12819292319)) (lf 1126030764565946538) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810737553325326360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 9298059825442386935848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 17181016076) (lf 1630403) (lf 1630403)) (lf 1648378493627318318)) (node (node (lf 79791760605864921497911300) (lf 878307492533633076) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 8265042165009354391606) (lf 130303739076749) (lf 130303739076749)) (node (lf 15973728454) (lf 135250937036836) (lf 15973728454) (lf 15973728454)) (lf 2056435)) (node (node (lf 1224988445433233416) (lf 9297870661063897497616) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025317) (lf 1130538756467507222) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384921) (lf 9076626836764408348708) (lf 14564384921) (lf 14564384921)) (lf 3490079)) (node (node (lf 31337759301641) (lf 8264952076524132401176) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107875993) (lf 1130534361642156102) (lf 101717107875993) (lf 101717107875993)) (lf 7315693637) (lf 3391835))) (node (node (node (lf 1089541) (lf 810737553727979550) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 7896026213243641315372) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503794375) (lf 130851414065166) (lf 15503794375) (lf 15503794375)) (lf 7986896947)) (node (node (lf 7379382255801213173892) (lf 1135014320695902262) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131403384971431) (lf 10402988040) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443449555) (lf 134152767569976) (lf 16443449555) (lf 16443449555)) (lf 210014640652382)) (node (node (lf 1220629) (lf 7379508356586416799760) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 16846323828) (lf 65424633258023) (lf 65424633258023)) (node (lf 137453853360282) (lf 9076843009546522525732) (lf 137453853360282) (lf 137453853360282)) (lf 3391789)) (node (node (lf 828746454143238280) (lf 7084306415907579953182) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056381) (lf 76974940848136) (lf 2056381) (lf 2056381)) (lf 7047274535) (lf 3178857))) (node (node (node (lf 11074117765) (lf 810740302842593320) (lf 11074117765) (lf 11074117765)) (node (lf 15637749925) (lf 8264952088618760306734) (lf 15637749925) (lf 15637749925)) (node (lf 57729259986953) (lf 108861583835156) (lf 57729259986953) (lf 57729259986953)) (lf 1135041812513980596)) (node (node (lf 11610988683) (lf 1008916274136809507) (lf 11610988683) (lf 11610988683)) (node (lf 1384593) (lf 10403020812) (lf 1384593) (lf 1384593)) (node (lf 65426780905495) (lf 15570108496) (lf 65426780905495) (lf 65426780905495)) (lf 3514795)) (node (node (lf 47830433718291) (lf 9298167898639304491024) (lf 47830433718291) (lf 47830433718291)) (node (lf 7010591510958326464662) (lf 1130504672680280102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1826975) (lf 3391803)) (node (node (lf 855771350710796430) (lf 9297942726354516951070) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107757) (lf 129751499767816) (lf 8389107757) (lf 8389107757)) (lf 15503777959) (lf 3375485))) (node (node (node (lf 9597689991) (lf 963864889196724268) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 7084369478396991160372) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147913) (lf 6789140491931134230550) (lf 128106595147913) (lf 128106595147913)) (lf 1112522164304265398)) (node (node (lf 9731956871) (lf 6346364587667236257808) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412517) (lf 1130504671472320532) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571222) (lf 17181868148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162391)) (node (node (lf 118207768879239) (lf 7084324427007554584600) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655833) (lf 1130533261190987832) (lf 3825655833) (lf 3825655833)) (lf 1876163) (lf 3293509)) (node (node (lf 29140078338053) (lf 9298122870339612098590) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223011896) (lf 972852292208951304) (lf 175926223011896) (lf 175926223011896)) (lf 1639378441399517284) (lf 756694357259911184)))) (node (node (node (node (lf 1335429) (lf 878307490654584856) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 6715398563727063498796) (lf 100617059360903) (lf 100617059360903)) (node (lf 1459205866317692932) (lf 7305649320498383061004) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 16040960233)) (node (node (lf 84122371432583) (lf 1008905283517022260) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026049810471) (lf 7896107289032050409536) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783495310) (lf 11140726822) (lf 130856783495310) (lf 130856783495310)) (lf 1711436585662906428)) (node (node (lf 9731956873) (lf 6641602564839673528336) (lf 9731956873) (lf 9731956873)) (node (lf 6936804533563976614036) (lf 16845684774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272265) (lf 9076680879959936892964) (lf 15101272265) (lf 15101272265)) (lf 3227941)) (node (node (lf 48932092846101) (lf 9297978751853001097240) (lf 48932092846101) (lf 48932092846101)) (node (lf 7084382990303170461848) (lf 138003205521488) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 6778560549) (lf 3318163))) (node (node (node (lf 4630585349) (lf 864780749256523806) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 7896071249239915102252) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430036103) (lf 6789140487533087719438) (lf 14430036103) (lf 14430036103)) (lf 9224480056519836713138)) (node (node (lf 7379454317793767399556) (lf 963875879145439267) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12953444525) (lf 1130494775062216712) (lf 12953444525) (lf 12953444525)) (node (lf 14564237461) (lf 13153992772) (lf 14564237461) (lf 14564237461)) (lf 17248821441)) (node (node (lf 3556941829) (lf 7379517363785671557136) (lf 3556941829) (lf 3556941829)) (node (lf 11437512781245968695318) (lf 2097403) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1826911) (lf 9076626837863919976486) (lf 1826911) (lf 1826911)) (lf 3457327)) (node (node (lf 972878684850651272) (lf 6641602572536254922782) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466539) (lf 81372987424776) (lf 1466539) (lf 1466539)) (lf 7986798663) (lf 3342697))) (node (node (node (lf 7231862348606289805445) (lf 963877533915988008) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637749897) (lf 8264961095818015064110) (lf 15637749897) (lf 15637749897)) (node (lf 57730333745221) (lf 17181081620) (lf 57730333745221) (lf 57730333745221)) (lf 974935)) (node (node (lf 774698310208405636) (lf 1135017070347386952) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 1130504670935449612) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 2097232) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211529)) (node (node (lf 47832447000599) (lf 7084261376612771282968) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 1044926383417786406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585320401457315920) (lf 3522875)) (node (node (lf 8191210140077751713934) (lf 8264952079822667284510) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 6125057697579801018376) (lf 16980123837) (lf 16980123837)) (lf 7047028777) (lf 3473789))) (node (node (node (lf 10134610055) (lf 1008913530458210348) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856059428) (lf 8265006135112823734324) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906121) (lf 8560027923010472411158) (lf 128107668906121) (lf 128107668906121)) (lf 7986815065)) (node (node (lf 96217938911371) (lf 7379382255796850196496) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987297813) (lf 1130531059751780372) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 7305658340891777351716) (lf 1777753) (lf 1777753)) (lf 3375385)) (node (node (lf 100615985488007) (lf 9297933715856727310360) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339638497305) (lf 1130512371275055172) (lf 31339638497305) (lf 31339638497305)) (lf 1892547) (lf 3227975)) (node (node (lf 88255274414894044026257412) (lf 8264925063722461151272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 21475369016) (lf 6051198665889813790732) (lf 21475369016) (lf 21475369016)) (lf 1941739) (lf 819744752043212816)))) (node (node (node (node (lf 1335431) (lf 963853888912908312) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 8264925065921484406828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646789) (lf 90169483231246) (lf 1646789) (lf 1646789)) (lf 1958121)) (node (node (lf 84122371432581) (lf 864791188510081078) (lf 84122371432581) (lf 84122371432581)) (node (lf 1360147563759878182) (lf 9298122889031309770816) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 184724396580880) (lf 17181229094) (lf 184724396580880) (lf 184724396580880)) (lf 1153060609606975724)) (node (node (lf 1543675923) (lf 6715398548333900709904) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 16845930564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 9076689887159191650340) (lf 778333) (lf 778333)) (lf 3211559)) (node (node (lf 84122774184073) (lf 9298023787849274884120) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845361676440) (lf 1130531064315183192) (lf 864792845361676440) (lf 864792845361676440)) (lf 16443613413) (lf 3490145))) (node (node (node (lf 2483200005) (lf 900827138461597726) (lf 2483200005) (lf 2483200005)) (node (lf 11342766245) (lf 8265042159511796252716) (lf 11342766245) (lf 11342766245)) (node (lf 48933166964805) (lf 8560027918612425900046) (lf 48933166964805) (lf 48933166964805)) (lf 8389566565)) (node (node (lf 11476770955) (lf 1008911880586788928) (lf 11476770955) (lf 11476770955)) (node (lf 1581231) (lf 1130512367248523272) (lf 1581231) (lf 1581231)) (node (lf 118761350267028) (lf 17181474884) (lf 118761350267028) (lf 118761350267028)) (lf 3195139)) (node (node (lf 12147925139) (lf 7896071233846752313360) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669491) (lf 1130512369127571492) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 891820483728162884) (lf 778327) (lf 778327)) (lf 3391797)) (node (node (lf 156134677839884) (lf 7895981169550786134046) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362575925) (lf 90169080578056) (lf 4362575925) (lf 4362575925)) (lf 16577798375) (lf 3211631))) (node (node (node (lf 2617319431) (lf 783720904101576748) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 8265006131814288850990) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 8560027921910960783380) (lf 48933703852041) (lf 48933703852041)) (lf 7986798679)) (node (node (lf 25840603766799) (lf 1135024764781297750) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282405043) (lf 16845488142) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 17181638744) (lf 122610110881991) (lf 122610110881991)) (lf 3211535)) (node (node (lf 84023517546404981246148614) (lf 9297870665461944008728) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 1130538757541249062) (lf 31339772813353) (lf 31339772813353)) (lf 17181712606) (lf 3440961)) (node (node (lf 352291) (lf 7379562407478526738462) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 7305658325498614562824) (lf 12953575607) (lf 12953575607)) (lf 1049465172316979368) (lf 3383707))) (node (node (node (lf 13355901063) (lf 864786790262095907) (lf 13355901063) (lf 13355901063)) (node (lf 11611234469) (lf 9298059832039456702516) (lf 11611234469) (lf 11611234469)) (node (lf 1044953874296242312) (lf 101166076067876) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7852597305)) (node (node (lf 10671480967) (lf 6198817656675055681552) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593222676) (lf 1130538756333289492) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401673) (lf 1153012775078117412) (lf 5973401673) (lf 5973401673)) (lf 3440925)) (node (node (lf 7896026205551489900690) (lf 7379481339386699038744) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543145) (lf 1130533261996294212) (lf 4362543145) (lf 4362543145)) (lf 1990851) (lf 3178833)) (node (node (lf 6641602578041397330052) (lf 8264952085320225423400) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728441) (lf 101164465455116) (lf 141300197728441) (lf 141300197728441)) (lf 2072813) (lf 878307490117713936))))) (node (node (node (node (node (lf 548871) (lf 1134996725959720976) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 9298023796645367906344) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 127552744914956) (lf 614467) (lf 614467)) (lf 1957999)) (node (node (lf 40134926016521) (lf 1008913530592428078) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611185293) (lf 8265006136212335362102) (lf 11611185293) (lf 11611185293)) (node (lf 15839297676) (lf 127554355527716) (lf 15839297676) (lf 15839297676)) (lf 1693418338057388088)) (node (node (lf 44531361898509) (lf 7379409277394614468624) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447573) (lf 1130512368188047382) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973286937) (lf 8707691955289546227748) (lf 5973286937) (lf 5973286937)) (lf 3408159)) (node (node (lf 13745439023113) (lf 7084360455804573614104) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 1130522267014070342) (lf 101717107974297) (lf 101717107974297)) (lf 7047258181) (lf 3424599))) (node (node (node (lf 1335443) (lf 756694358199435294) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 8264952087519248678956) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736542807803314182) (lf 118756785979406) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 140753462198504)) (node (node (lf 110511187435657) (lf 1008906383028650038) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745419407) (lf 9298167937122211463254) (lf 11745419407) (lf 11745419407)) (node (lf 1728659) (lf 127555697705016) (lf 1728659) (lf 1728659)) (lf 25636552814)) (node (node (lf 12013723795) (lf 9297942718657935556624) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 16846225512) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 9002983975657512042532) (lf 2056415) (lf 2056415)) (lf 3375401)) (node (node (lf 119307280490633) (lf 9298122867041077215256) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564861) (lf 1130537662861443182) (lf 1564861) (lf 1564861)) (lf 1892455) (lf 3260771))) (node (node (node (lf 11074084997) (lf 1135014319085289502) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335497) (lf 7084360467899201519662) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453641) (lf 9076626824669780443150) (lf 44535120453641) (lf 44535120453641)) (lf 16980549861)) (node (node (lf 3020038157) (lf 963880277192015907) (lf 3020038157) (lf 3020038157)) (node (lf 1417361) (lf 1130537656016338952) (lf 1417361) (lf 1417361)) (node (lf 65426915254343) (lf 135253218738246) (lf 65426915254343) (lf 65426915254343)) (lf 3326211)) (node (node (lf 810731505810817156) (lf 9298059812248247402512) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669479) (lf 140748495478820) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321375) (lf 972886377069412422) (lf 15101321375) (lf 15101321375)) (lf 3424567)) (node (node (lf 157232243326990) (lf 7379481342685233922078) (lf 157232243326990) (lf 157232243326990)) (node (lf 499765) (lf 9127460872) (lf 499765) (lf 499765)) (lf 16040911015) (lf 3449251))) (node (node (node (lf 2617434119) (lf 864785690951942188) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 8265105211006091182126) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 135249997512726) (lf 110514274869385) (lf 110514274869385)) (lf 135805928128694)) (node (node (lf 87420906365067) (lf 1135030264486920288) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638579237) (lf 16845537300) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 135255903092846) (lf 135804116066455) (lf 135804116066455)) (lf 3490065)) (node (node (lf 100615985504407) (lf 9297915701458217795608) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543159) (lf 1130522266074546232) (lf 4362543159) (lf 4362543159)) (lf 1892581) (lf 3178821)) (node (node (lf 1466531) (lf 8265042151815214858270) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 7969876220142187741192) (lf 12819226783) (lf 12819226783)) (lf 1941613) (lf 92369916026920)))) (node (node (node (node (lf 1106053) (lf 878300893584719896) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 8265105207707556298792) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 6125057699778824273932) (lf 1728707) (lf 1728707)) (lf 1958123)) (node (node (lf 79791760605869319544422404) (lf 963869287243235380) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709974640019669132) (lf 8265105215404137693238) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14899789966) (lf 17181212708) (lf 14899789966) (lf 14899789966)) (lf 2056427)) (node (node (lf 1225023080250851340) (lf 6715371526736136437776) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702859460773) (lf 11007123492) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709622509769) (lf 1153022670682914852) (lf 123709622509769) (lf 123709622509769)) (lf 3522847)) (node (node (lf 48929945346057) (lf 9297969744653746339864) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288703145) (lf 1130537660177088582) (lf 106115288703145) (lf 106115288703145)) (lf 7315693605) (lf 3440987))) (node (node (node (lf 872488965) (lf 810734798842003486) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 8264961094718503436332) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 135249460641806) (lf 13490512007) (lf 13490512007)) (lf 16577896691)) (node (node (lf 7379454313395251101828) (lf 900825489529700416) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131404458746023) (lf 16845438984) (lf 131404458746023) (lf 131404458746023)) (node (lf 16443400389) (lf 135252279214136) (lf 16443400389) (lf 16443400389)) (lf 17249050849)) (node (node (lf 1677893651) (lf 7896017190651223769104) (lf 1677893651) (lf 1677893651)) (node (lf 65424633258007) (lf 16510050422) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389402717) (lf 1153052357497307172) (lf 8389402717) (lf 8389402717)) (lf 3457325)) (node (node (lf 972861642219094152) (lf 7379454321087469649950) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564851) (lf 78074452492296) (lf 1564851) (lf 1564851)) (lf 7986864231) (lf 3211625))) (node (node (node (lf 13221601413) (lf 819747502097350696) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 9297969756748374245422) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852101) (lf 9932767252) (lf 48933703852101) (lf 48933703852101)) (lf 2023543)) (node (node (lf 9731940485) (lf 1008916274136809539) (lf 9731940485) (lf 9731940485)) (node (lf 1581201) (lf 16845471756) (lf 1581201) (lf 1581201)) (node (lf 103367511432038939215151174) (lf 15838576720) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3547567)) (node (node (lf 17044108140551) (lf 6346391613663047041048) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653869361651925158) (lf 1130511269750145062) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 3440955)) (node (node (lf 999886538786652302) (lf 7084360459103108497438) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1024061) (lf 130851011411976) (lf 1024061) (lf 1024061)) (lf 9076870068535266164902) (lf 3391869))) (node (node (node (lf 10134560903) (lf 1008900880973791267) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723173) (lf 8264961099116549947444) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668906181) (lf 7231862349700968775702) (lf 128107668906181) (lf 128107668906181)) (lf 7986913385)) (node (node (lf 96217938927759) (lf 6420151563962208682000) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638464533) (lf 1130512368053829652) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 17181884534) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211543)) (node (node (lf 118209782161559) (lf 7379472332187444281368) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953542185) (lf 1130537659237564472) (lf 35737953542185) (lf 35737953542185)) (lf 1876131) (lf 3342661)) (node (node (lf 88253503491431971867082756) (lf 9298167906335885885470) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223011896) (lf 78074720927756) (lf 175926223011896) (lf 175926223011896)) (lf 1639370194860933164) (lf 774708755769425936)))) (node (node (node (node (lf 1597573) (lf 900803493190197272) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 7084333445201925619756) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940559313576148996) (lf 7969732107153134878732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 17248936173)) (node (node (lf 92919001325703) (lf 1008905279020490804) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049810447) (lf 8265042170506912530496) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750363153) (lf 127554489745446) (lf 53331750363153) (lf 53331750363153)) (lf 1711436585126035516)) (node (node (lf 9731940489) (lf 7895981161854204739600) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759972) (lf 12349300792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272217) (lf 7969885242734605287460) (lf 15101272217) (lf 15101272217)) (lf 3309861)) (node (node (lf 48932092846089) (lf 7379562404179991855128) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845495992488) (lf 138004279394384) (lf 864792845495992488) (lf 864792845495992488)) (lf 16443580645) (lf 3375457))) (node (node (node (lf 1409392645) (lf 864777994370547742) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 8265006130714777223212) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486466154191170060422) (lf 7231862345302922264590) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2007157)) (node (node (lf 1138699) (lf 963875884313002048) (lf 1138699) (lf 1138699)) (node (lf 1433773) (lf 828747552714588168) (lf 1433773) (lf 1433773)) (node (lf 16443449493) (lf 118760409858116) (lf 16443449493) (lf 16443449493)) (lf 141304157438144)) (node (node (lf 10182836929063844724740) (lf 7896026197850478526480) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512781245968597014) (lf 1130494776941264932) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 6510338135) (lf 1153022670817132582) (lf 6510338135) (lf 6510338135)) (lf 3506479)) (node (node (lf 1302683) (lf 6715389548831227346974) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 82472499068936) (lf 2056371) (lf 2056371)) (lf 7986798631) (lf 3178861))) (node (node (node (lf 1105927) (lf 1008898686447255592) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 9297978763947629002798) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166948361) (lf 7231862348601457147924) (lf 48933166948361) (lf 48933166948361)) (lf 974903)) (node (node (lf 1171471) (lf 1008923970718318627) (lf 1171471) (lf 1171471)) (node (lf 3557187603) (lf 1130512367516958732) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215052822) (lf 127557845188696) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293449)) (node (node (lf 30238650327059) (lf 7379409281792660979736) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 1130531060959739942) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401323098192) (lf 3350935)) (node (node (lf 1335331) (lf 9297969747952281223198) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 6789140484234552836104) (lf 12685058221) (lf 12685058221)) (lf 13282128667113555558440) (lf 3506557))) (node (node (node (lf 11208351879) (lf 1135001675037114412) (lf 11208351879) (lf 11208351879)) (node (lf 11068532857727317475340) (lf 9298023803242437673012) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044953874296258756) (lf 9076536757075279380502) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7986815033)) (node (node (lf 10671480971) (lf 7895891089861657165840) (lf 10671480971) (lf 10671480971)) (node (lf 93089501971846011145191444) (lf 1130533258775068692) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287348809) (lf 7969741127546529169444) (lf 53332287348809) (lf 53332287348809)) (lf 3424537)) (node (node (lf 118209782210711) (lf 6641611576436974796824) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639465) (lf 138001863278660) (lf 3825639465) (lf 3825639465)) (lf 1892515) (lf 3260743)) (node (node (lf 99517413531813) (lf 6715425583125804515368) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575609) (lf 7231790286609372577804) (lf 12953575609) (lf 12953575609)) (lf 15906726061) (lf 864770297587589136)))) (node (node (node (node (lf 1597575) (lf 1008889885857439768) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 9297942734051098345516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1876165) (lf 91268994875406) (lf 1876165) (lf 1876165)) (lf 2105583)) (node (node (lf 92919001325701) (lf 900827140072210486) (lf 92919001325701) (lf 92919001325701)) (node (lf 1360147563759878158) (lf 9298167925027583557696) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1513262256791027728) (lf 107764488110136) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 9445872513900345131196)) (node (node (lf 3422724115) (lf 7084333429808762830864) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424645268) (lf 13288824902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 1153030367264423972) (lf 761939) (lf 761939)) (lf 3227943)) (node (node (lf 101715094462601) (lf 7896107267041817853976) (lf 101715094462601) (lf 101715094462601)) (node (lf 499763) (lf 1130537661385048152) (lf 499763) (lf 499763)) (lf 15906676901) (lf 3514795))) (node (node (node (lf 4630683653) (lf 963857187447791646) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335525) (lf 9298059827641410191404) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 9002749776382260445198) (lf 57729259987013) (lf 57729259987013)) (lf 8389566517)) (node (node (lf 11476787339) (lf 1008911876090257472) (lf 11476787339) (lf 11476787339)) (node (lf 1433745) (lf 137997836746760) (lf 1433745) (lf 1433745)) (node (lf 134154915823764) (lf 13288210502) (lf 134154915823764) (lf 134154915823764)) (lf 3219847)) (node (node (lf 99516071190661) (lf 8265006115321614434320) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015777091751) (lf 1130533259848810532) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054815) (lf 7969885260326791331908) (lf 6376054815) (lf 6376054815)) (lf 3424565)) (node (node (lf 156136825651220) (lf 8264916051025648255006) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362575917) (lf 91268592222216) (lf 4362575917) (lf 4362575917)) (lf 15638257863) (lf 3285391))) (node (node (node (lf 4764803079) (lf 810742501865848876) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 9298023799943902789678) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 90170020102166) (lf 57729796874249) (lf 57729796874249)) (lf 7986667575)) (node (node (lf 25840603750411) (lf 1135024762163740739) (lf 25840603750411) (lf 25840603750411)) (node (lf 12148170899) (lf 1130494775464869902) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 135255500439656) (lf 122610110881943) (lf 122610110881943)) (lf 3244303)) (node (node (lf 87421443301523) (lf 7084306412609045069848) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813337) (lf 140754334040102) (lf 31339772813337) (lf 31339772813337)) (lf 17181712600) (lf 3473729)) (node (node (lf 417827) (lf 7896071241543333707806) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 8560036922513145774088) (lf 12953575599) (lf 12953575599)) (lf 7449976939) (lf 3408255))) (node (node (node (lf 13356032135) (lf 864786796906020910) (lf 13356032135) (lf 13356032135)) (node (lf 11611234445) (lf 8265105214304626065460) (lf 11611234445) (lf 11611234445)) (node (lf 15906414733) (lf 107763145932836) (lf 15906414733) (lf 15906414733)) (lf 7852466233)) (node (node (lf 11745353871) (lf 6420178585559972954128) (lf 11745353871) (lf 11745353871)) (node (lf 101716973740197) (lf 16845553686) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401625) (lf 7231952429390097743908) (lf 5973401625) (lf 5973401625)) (lf 3473693)) (node (node (lf 7896026202252887867526) (lf 7895990173451506008088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543129) (lf 1130537660042870852) (lf 4362543129) (lf 4362543129)) (lf 1990819) (lf 3211601)) (node (node (lf 8412526040113757855906) (lf 7379517376979811090472) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559289) (lf 107761535320076) (lf 17248559289) (lf 17248559289)) (lf 16980484269) (lf 963849490866135056))))))
set_option maxRecDepth 524288 in
private def p24969 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x78c6ce4e538062064c0474e51899210a220cc4030b0e10623c7c4cf0f0f148c3c387c70f1d36761a28d9c9c5b172c71647b58db21ed42eb4e4f823a062c0ae4e49834a3922273c40d00fa139c21b46f380ce1bca726c61d0921392e0e2817a8db71f2436d41a7834e392602280b08e971f743a583a49c8f0f5c18e433d83b60c8419e838304220a441684e458c5e198a2b0c561084d390e1928e249c83069c71fc04501591f2e03587cb1c4938f60f18d9c9c3f06740584e1d808a02aa6f3c06b1c391f2e70f87248ed31da43e5806b1bcd38be2398e2e9c7700fc08e841902ba1d9c376c7c90dd938e6192820e9c6f0a443064e1d9c3a1aec0484e219c42023a048c1db01210d0e2ef85ee867b0cf41a1827e9c6b13142b941d183a237ba70cc11d02b936ce20283311c32389435dc6bb0ef111a620685bd08d236ca719c5b1084d0a8e1518281017e0992718c1e3043d11962df84651c5f16642ee4de78ee6378a049c1db00ba02462db8de68003024400080929c5b0d1c10f4e2b8806389a714c6fb0e0d37766ee876889e300d42784e27806a1062712c1db0b72083a711c7790d760832710c6d91c3f1d5c3bd8de29c3b10142da84c708510a2e0d58251016509fe145827f0775386e6cf87728d771e5439144df8d761d9a26dc4df09b614b22c8cdd30f5913c62018591083113be277852509e136d62868db4800b016c0ae8005011d384e1988e129c3316d426684288daf1e5436b4e17834201bc05843558b9201cc21b435386a60ebc1aa4dc783b2371a709c1db1c2538560bf817d002603c4056471f8e3e1b7e3e186de82f3004c00781789c2716b4033820e8de7076c08e8189064a083c0ae8721063f1efc379431b863e0ea418d4e118a72383e3548e0d9aae0722274c549085613a2705c5430ab1367603f8d9c9c1315142ae4e0798a229dc1e68a2098a30f0c1de83bf145106060c08c4b032632920c0c191032e31420bec181003605f2702ce051c0e321c1188ca69c0f08d411b8c7c9c0b2f2c5e082331779380e0f0804d03f9380629d8dba9bff048c0a34dfd8a2a1562397c7c10e5d37ee2d28204896312c42964df9817603526fbc0f7005537d61f1834c9be7048c0bd47b58eae1ed26f8c6bb0f5907c60ec803904e207c26f7c0bb020119ae2a4852c8ccf1a2c35b45738cce15cc3354d79836e35e429641d18a9a07426f6c7e50eab0e943b287549bd70cd43f087478f8e1d1a0e9c3e703a537a62a385589bcf0c9c10747718da61aee35d8771084d18d625286349bcb00742c04de38b72109e20284269bc3101403584289bbf091c2e38071043937763e586d49bb71c6c3d64dd99ba61df26ebc7710f921b4a6eac45f088a2af257dcb6f05de2bea319c5810d1a18cc29647c58f321542365c6cb0f89105e201841697ef00e40208bf6884b10142124dd38f921dc26e8c32713fd373e0ec81f09b9b01bc05644ad895a14b2318c68d0c61372e201858708a2105a6e4c5450ab118c6318852c9b8f0bbc2c4803d03e5097612e80bf0201371632486a09ad70f946b54dbb9b7615426e1c41d090537060a881c89b7f191c32185809b7b154c6ddc3f31b731e743cf87609b6f06dc0e8424f9b2a1c2205ac1e1008e168c186824f040502ce05a800f01651afe03780b28d7b003435f86bc9927154c632c6ab0def1f6c3cb42218f8e1bda02bc05b00ba017c02c805718ca308c6318c93054e078c1228cc30442172c6638677194209041a282188443091466181e31b6e0884650834b0cee331a632c10b00b63194085805d00b2015c6128c95054e17341228da51b6e33341a58ca30cee334a6dbc1e304820d1410f4db5894613b26d9c4e1086d36c6257852c848b078c2e0824504390aae05f82ab020136be16e834e9b5b0f0c1f94dab88160784029802a8dd31f2c37447bb8f921eea3b6c7950ed91c4e3e587128cd318bc3344da985ca0e6238cc4e10cd11b2636487189b4f00ac060c1bb01810a8615282a107751c1638287dd0f2d050609d81410055074e2a681b701fe074a6d2c1e30b9a08826d1c4a309811bae3df86ea8f731f0c3dc4da18bfa180452246a38d161a8a6cfc7cb0ed136762e6821e9b371ee43e1876a9b331bec3cc472d8fa21cb26cbc7cf0f311e263cf87889b2b1b2c3c347498f121e7c3a44d938e7e1f1c37e4d918ed21f2c3d74d558aca35543db4d8f8c7e0f2434a47d38e7e1f1c3e94d8d9a9a1f5a0a2c1450842130a6c5c7db0f9936263ef8d878f9e35fe1e38d7e9b0b07940f383ba9b0705bc0d74d818d160f6c30286a49aff14cc31f86949afb1d6c37dc7d10df51b9e36883ee8d9b1d8408786cd0dcd35ee1e183bf147d35e609481d08e7b1f4439e4d77881e14b26bac12d1ae718dc25f4d7185ba09741eb83ba8f0714cc0df46d18f9e1d6a269c6d10f06134a6b7c5330d2935b60a181b49ad706dc0b381d09ad31c4438dc7c90e35359e6a883f49acb1f943b1c3ef0d9f1b3c3b147a38d761e8c2b247358f821cd2399c7dd0e65358e091802a9ac306dc0e94d5f894612fa3e7c7d10f9d35760e58d5b8eb235663ee87049aaf1f8c386c79f0e191f6e3ee87da9aab1f243d14d5387e635463ed87dd0eb1353e1e083f3018e1d840e08d4d8d9a1c026a5c6fb0fa21b8a6a4c531078206fa2abc53b039115562ab851d0aa9) (q (ReplayFast.packedGroup 6 0x3a1619287ca920701cc1aa87c1120606ac73cce7918f9240e03987c11205185664186151d093a1e2de8e448c2b3a1c30a8e4c9d0f3a1c30acc8300e61f0430a8e80812f025c2414e899d2e372a41cc0e310721b02742ce85190210ec63f4e8580e61f0474246c18dbe1b0226fc03b1b9616ac26f4e83848601c46e24e7f8b56019401d84df1b9533ee3c0876a812f307404b85bb8b76393204bc615012d0ec60e78525076118560d584b3190e31f433e8c8a812f185467d81a519063a5404b87bf1b4e029404a84911cfe371463d4e7f990210146f187731c5f018c0ed8c4917f2317c08e80371c2f02e435e4cfb99063a5430a809719f601c470b80a51c29385e3df8da7928634b66408c850992317a67dc615012e1efc500cc7b18fa280467d87cb190131de643868118f928061928c5e8f8f340c690822d19ed185604b87bf190601cc1aa87c31d16124c2a6890303563a5430a87c6926b34b470b490386aa3a0a3e3c3531206250c49a81590cbe31da30ac0a5140116ee03987c0812f185403980970f8e12442dd8e2e8c2b1f1c3e084910c2a12121d8c1cd075e0ec40958da68f8f320c3e380731c851f1e64187c71c8539de18f800c8f8f1f1c3df8c8306aa1f0c50081ab1d0128061a98c7d18f639dc67d8a010caa323267dc22d190d1f1e64187c70846390a620c54d039d1f1e64182510f8e0d5467d8c41187a19dc61a47c78f8e346474484b30cfa346a67dcc831d2a1efc21b83551d1615dc249852504860944052804908163a6401580c104c239fa481c3531212240c32f8d0d1cee33ea74cc2510486029409d812b075e0ed41588e7f86a631f463d8e77123a0a646444e77864a0c9c63b45618ac2105a3dfc7bf00de39dc3e08e7e9d2f1ae43b34e779cee1efe03787bf00261f4273bce771cff1efc0248045034239fa74acc1d020e2fe273fce6f097939de3df801300de1f44273819f034239dc73f4e939d1a161c01f87af1d23367c20b4e8f8a8a146a4cfc4f90a0a267a746c5870bad3a2e2e284369d1334142228d009d0f390c6414e85990e114463f4dd99bb2127a3dfc7bf00de3a14058819f18f93a161288c7c9d07321c642867519193a06643845b190939fe6818e179a1a19d468246bb8d7638923dfc06f0f7e385c73b87c10922186c64747bf84aa1efc0378e77034202b473f806f0486045c60e87d1190231ec5fc80650236048c20281db1bc602e46248773006e1af273fc4e71cf3321c33b8c8c9a5b19e43408d2c9cef32143408c869cdf149424747bf8f7e01bc0d08e5d859a02b2721cc87088a32023dfc7bf190538ee642844319011efe111825504861f1c27387bf08b6321a711c5471ac11c7e072871f04191f1e3e38d17088a348270ac4911b8b0aa42e3821c9b67151424747dd8dd600323dfcc3b1a4233dc69480630f7e02423e8c17b02fe0f943e4c54d1ac11efe2d680630e461de43df8d17088a109a3e3c45b088634623e1c5cd086d1f062df84368f7f139c33b8d288f57062c71d47a9848239723d3c0751c2916c62d88e228f4b01dc73c479f808639da3cec06d1cdd1e560358db28f2701ac72147658d1637120fac1d903e907be0ec81ee83e707640f944138806104a20ac4030829106e201841a8423076c1084429880a10a2106c1db0419115622a8dde8e1f1d9438747038eca1c0a3a8c79f0ea11d5e3cf879c85b71d5c16d46c78eae1b1a36cc7570db11b163ca86c48ef31e543bc47298f821ca2372c7c10dc91cfe3e3873e8e9f1f443a747398fa21ce23a9c7dd0ea51d0e3ee87428d871efc36147818f861e0235cc7c90d7115963d585648f231ea42b2478d8f4e15923c5c7a50ac9148e3c985228ea71e2c29147518f22148a3a7c78d0a450e963a983a48e9b1d3c1d2473b8ea20e9239cc74d07490b6e39d82da8d871ce416d400d8d860032360c6c100191ae635c800c8d8b1b1400646c78d8e0032719c0651c6539f62848e0a9c4b01ac7124355881a0d526fdc1e11bf518d6346863483e3163c0f84de380d6378a5fbc03d17ed371e1198dc6855701dc155412b837204aa132c1e504c908760f1821c8437078c10d420583c20812101c1e1040507fe0f081fe84030784100421983c608622f2c68f0bc91a8634586a08d3f1a2c34f469d8d161a7221bc40d086d07f60f081fc839f06dc0e741d5836e07520e6c1b703991a9634586a49adf0f3c6b744e78b92139a151c1e50545369603f8da49cf701940358c328d7f090c08a86be9cf3090c08a80ae9cef094473ac117015539ce0cf82510d7d36761238d9c9ce301c40f18243054e0872737c251022a02aa736c1150515377e01f84189ae3051c01080d48e0311ac20684e106a90abe1f18d70855b1c041d2879f0ea5087e123807103c6377c2e382ad055e087a716c071048e38b2392c7570e4938e61168e389cd702e4071421f843e0ce619c83ba9cd304041688def017e188c1474e678b86198a6edcddb0bad399602484711c2d398e2d58df0992714e464945918b22175a730c6bd0ee50d1e0f183470b96086a72fc54d091939760f1821f043a0ce41504e2d83c638b272dc2411b3939666be83ec9ca310147284e278806161c713420f83b6083a71cc1db0b5a38e2151c5e30545395e12083450735388e0ed8e330532388a3b8c5ab0ee139562d584269b3b) (ReplayFast.packedGroup 6 0x24459d8b3d08ee05f40d582471c5a34743378d1b1a3e124410f83fd86120ff41ce417d9a0219dc33e8d1d1a3605362e58e44825304a40a68c8082b7056c68c84751a2d056e235846d1a410246048802c8237046c64340e381c616ea0a6c02d08da321a094c0030ba2046e63b86751c5a3232048c46b1909000e60e802d000611b47264003812200b409480030236053463d8c85190e00b423884391906378c3bd87250ee616e4032815b0206041c63f8c5f09be38e40be8c7c82b700b423884391906378c3b98d9f18fe16ec0ad811717f1056e01684391906378c3b98d9f00ca1dec392847118fe16ec2dc815b18fa16c40bec4b7161e2c445fc8c8b0cde323464783ff02f916c664184df9b3e312401f8dca82b708b43e5836d11d5053663d80650872378c3bd8725190a06ac3ca8c86823700b408d846b1901046e0948c8481c733ec24d4003825202440168439190601bc0a686db1d2a056c03285b1000633e426f8c0e800700b420880651906101403786db1d2a10e40ed85b91bc61dcc3ba877b1b3e1b7c39289350236161c0718003082d16c62d88cf708e233ca2d8c0650846101403786db0872076c2dc8de30ee61dd43bd86df0e4a24d42d884711826046c73545b19072240c3e3415b82b633d42358cf682b70cf40a6806f03b6018c0ad846b140234620adc06303b634840ad8c16867b0cf423586dc867b345c2338d12829b10e40d0819f1a4233dc3e38d030cfa16b403186771a4e34a40a68d250b620a6468b820d08ce1c6c61b8d1282531f4419e802d09ea104423b8c870cf619d4646812919151f462118c870cea19ec30ac7d109210cf663f802d08ce346433a867b0c2a34720bec39b067a0e7208dcd9f00c6076c0e2817b02fa37cc08d83210422037c35e8c11182600fc5fa4c118b7600dc62b4a0182b63052481c06f033e1e7c60b80b901c607140bd8df30236240c62d493580de1b6c60c80b901c607140bd8df302363174481c0370d8d1f46646814d19150cee19d817e8f7f019c71c415b880602e42dd803b02b61d9a36dc0431ce91ae63a986f882b71b6c35c80e30236392a06cc0d902b51e5663e8e3918bd024612a80908dbb11c468846159a36053424841298b92391204dc50509f223da048c02d044610e41288091013633e46828e851a3211ac69089350cfe17247228d2a813702441288223005a10e40948c33186a0c943e5809b187104a60488251005a04a467886150b5633d423587d08c2b0944678861519e6161c030822308721a0467b846b19ea16462c884268c2b11c43e8412984a2088c21c81290c2a1b7468087950f96343419085728dbb11ac68189350cf617247228d0a8c2b16b40308223087238e419287230e361de43d68de30d0218542358e8d1a2118563df8d128253018412882230872119c23881291a02340c3ca85b10f96343468483210b8619ec3348d0a8253018471c87230ef2378c3408d16812309440168223087202446198c3d186a16b404d8c391cf637c430a41238f5a374c6f1409b88d63a6a048c251044600b421c809118ea31ac63685ad024631c46f18dd30f5a026c7468c6e813711c404d412398ea0944636846b01371a04639409184a200b404d80a9044610e409486dd08ee3044111809119ea33cc03285ab1876109a048c223140202446808c3f19fd02460318223012205fc190820f0e46240c3bc8de30cfa12dc68d409180c6088c0918903041e02441908c591bc6374c3d68e8d0ae6345262cc5731a39240e38e87231b3e1de46f18d111bbe316236ec1290dba00b405482230872240c608cd1919f21f2c190817d0a9a123a481c251044610e46088d0119e216ac6f18dd30f5a11fc4818d06982311c43e88471044610e450086811a2e378c6e987ad08fe348c481c5830bad1f463408cf68f7f16b4107871b186d1b76128802d013602a41118439190604a43e88903182234b436e8cf51cfe33ca36ec1db0f7e1b742018d109a5b30546078c13191316ac61fcde31877374c61bc7ad1d191b7605c806314021efc688803b0db9304621c822301521f4423886811071240e6808cf10f7e304241ccd1719ee1efc60b47d19a3233e460c87bf80c602e40838de30f961dd419086df02fa07140714129805a026c054846b08ce04a236ec5bb0ece1c6c35c820f02360c840bf41298fa2048c09484bc8c2b175c74685850d0230dc61f84b3187500b601680710c2a1f0c70a4615848600b22ddc03b1b9505363178e66805b16ec01640979b22104a016cc1d18f6025c016814d0166040c64086151906378c3ba87810935053601686150f7e09441118c5f190231ec7428c7c805b185404b87bf190601cc7458903016602c4081802d0092010c0228c4118be018436e8c8913ca20ec0a6883901722fe2644c061190e31ec0a5815317f231fc0ed88c901723a2236ec061102e31ec5fc8c891c5e02e414c86dd01c9240e12883551cf11b0636080e48c2b025c48186150a3618947044a018b5a16e468c49039906390c0398e8b0c2a025c74784928b7b16f42ee4615990638ec03987c11d01025e69689030c2a025c3df8e4d0086280408b8e9780e2090c0574a01835628026d3c3e1039934b660e89030c2a025c3df8117092231046d38e9701ba34b43098a609d371a0461d4e9987ca073274bcd2d13c9))) (q (ReplayFast.packedGroup 6 0x14044cf42db83be0b6a361c1df0d853bf62a086a89df715142494ed7879e3b5a186c5a3061913c622b84f0982709246094e2387c2388a07fc54d01fd1df6029877c9c2b0f5470a47c380fe1f0a6fdc0531bf53be61f08e9a9baf375c1394ef78a620f1c28285511b323aba77ac7d91de71b3c6d64d09879e14cc37d87cf037e34246b74ef187b2050c32483189ddf084c6fa4c758a7a31d2776c53d0caa39347724eeb877e0fb2194c5411ab21f6c0e483290d5103fe1f380ff03a93ba629c85509dcf14dc29885509dcb0dfc1fa4e9982ee3a62771c7db0d4e0cb43a547dd817200dc3ee4ee18a7e054c0e44edf8a8e1ad42ae4edd8a9a3b6e0788d608def154437b86a89db3059c1f2834c9daf14cc0e043a58c021212191c25907da0e94191829a9da7011c1258e1a9bcb13842b94ddb85ea07ca035c06b0b2136a6124831896d3107423e420d9bb608325aac01f1bc924d62ca8934969706146d4428d809a0a32594c0531c352b0e7648b28956f01dc7694ab396962b0c559822d156d2d2e5aa8b69045e2d2a5aac23704562d5276ac16f03613b4e0dd81b7054e0402146c59f051a080270dc2891c3530f62d18c3c9da3031c42e44278882109a767c1bb01aa1c7e02784808b670a642d9871e9d9b15040e54ecb8b0608bc2eb4ec98c462cca763c533079e1a5a762cd5b07e1304603f8c109877117c2c4823518753b0e397875e9d8315046908d571b811f763ee813698bf063c2648c5e9d7f10342464e938b523a4a75ec1b90376102c024802a9d77193c679c54119e5081602882049d73017c2144eb78456065c0474327864e27da75ac049008a12f2759c459082d0e8629d83a09c331314190805b030e38623cac4e106a11d961ec87648bf3173403f8794861b0c340ff45f58bea17e42c04eb18e8e1d72757c53119093ab62fe8eab883a1202754c5390a621d3a753c4a30a1612f2102c31304093a9620584809d4714e469386f70aa13a861f2854b02ee36da74fc3e502ce073274ec54b02d2073a74dc54b02d236da748c3e502ea0732744c5311cf13a162988e791b321542382c5311cf236642a944318bb210c423b43a1839609ee382855084ef09ec1d082769d031f6c6ac8e2f0396181c06b84949cff152424a4e7b89461524215850b09d213ac32781491c2139e61e580c7038139d63ad83ee9ac70efc6b142058b460812735c5fd0901398636785229ca71abc2ad4e5187de39366a886a89c971ccc14d4e458b96086a095c4a90255390e21a848e9c770f543514e3980ee0862718c4e70f860d3a717c5410d5538b639f82f89c37167c1004d09825a342270ac6b30d4537b632b82d51bda1aa26f9c6b31c1137c663c86a89bc7167c0ff47378e1a1cda6efc20905351f4e3e982f89baf0e8c17c4dcd8e6235340e14d6384b209e22fdc6af1c1117de2fd85f70b0134b629e8d189a5718dc6b74d298fb6349e29c8c729a370f6c68d4d2585ba0c62691c64f02920d4a690c54118e5347e36886968e931d2419a4d1d8b8e086a68dc6af19f5346632a86a89a2f1f346c74d15879e14cc2f386969a2707dc18b4d11894613aa684c6370631341e1b582090665340e16a865704120ccc3a387e118e52a2e32b8a8a9a03050c18c4cff8a2e37222adc5450ab533ee2ff86a299ef151c6b54c6f87ce31ba67ac4f90aa933ce3548d570395322e3ed86a8990b04cc0df4c818fbe1f3c6c74c7f9b161a5263cc6cb0fc131de3a887e298eb197c3544c738cae1aa2638c2d50e9531be0778e228b83170410d47898f121f8a636c5a303fd31ae02881fc97bb0524327835097770f741c58400977331ac5dd806b00d22ee25ddcc6b17ba019c5dd4c6b80b6017402f8c7898bf017422585b9011e375c2144c5d808e080262dc0751ac5015e0478057000131661fc83ba8b6316542d847958b4a014c3ca4c5780a2168c1898202989300d40474c3d84920c341014c3b805e16a40858c398f6a02322b0c2990ac130de0c3808e8b2316a42c84c358b2a105a375c2dd06a1166609b86eb0e4111be2cc846f0bb927fe19289fe983301fc3d44c17811e3a4436a4c1598261ea42b3820304020bfc13e82a107760cfc10c4c13850a0c140fe4c118b9a0872607c27d0775022e02c8e331bae022a5fac07101612cee0d08dcc9403105c6c885d6926b00fc17781f29207168c10148398286357a0b1c16302551f46037819f016119ae251866a8247048c2eb47c7894e04aa3cace31043a080c15782008efb16941004775850e080236ec06f033e02aa36dc4051cc20cf234dc04703f918560388243015511b6039846d015d16ee2a68db68b6b012423980ae8b63010420b45618b5a08bc10644df8daa1b4c389871b03e6373c106820f078a0bac12c87390e8a0cd224dc05d045e394a23ac02b02e20402208c3e506a10cf60348e508007000c60e42638c5e1a6c326421f8076046a0bec72f0e7505362a8874f0f31046e24d877f0efa367c6e985608123172c10e402d84c61602001c003005a02440a6811b0c4a323a08dc065087238b464685b5084e1dcc6cf8c87023619bc6428c8b08e231fc2c384b7082e00fc624414d8122108c001802d18fa053423a8c850cfe19e430a414d98fa321c33b867d191a0534645415b8a52123a094ce1b1c650246001802d02520cf40ad84110ba2) (q (ReplayFast.packedGroup 6 0x3e96036810100221e727d1cf0d058a28127d0c5cb00ee08727cccab715ba0eea7c5c12d0629352e76b8d4b02193dfe3f18efc9c1b14fc63a81591c193aee75d8231045631ea75dcbbf044a2ef2722ce45045a08ac5e54e45992e08dc5df4c478466325a02ac42100a909163a186f883f70b141618f9b1e1a0f5c52e81fb13c2091462382dd1e8a3b8a623ca5d01ba28145438e451c720dac32b8c46848b3c340fd8a5d13c203741228a8705ba3aec1a74d3787ae3422122cf0d0586281452e82091f2d07ee161824503f6230616e861582ce185476c41fb85863e6478682c314ba09147868a87140a082445e88c1193a189469b81fb1ea315346db8f7f1ac134de6488c97046631ea607c6b706d634da122cf0d05862814081899b01063d447cc82dd048a18561a885cb043a01dc0e6424585ba18540db83d702ea09145578c0f1c0918561eb861503f63e2a7a8cf0d1f360f5c7a882dd069e0d343278177153614f47cfc6a91a121f7a7a8cf0d05862974502899b1ea22a1a55bcab715b53e761b6899a8d5b193c3564f9b9e1a0b1454f4f99843238e403d81cc9f2f0dac6484f0d87d63c327cac15106693e3e0a48db683370214283819a9b8315046e04f8d85a60c52786c2b703f23e3478689a914d63b947768759154e35647508f279dc627ba786cf8f1f1a1adc1ac81f907860fb45998b350eb21d6c6ac87db0df63e547938eed19aa3e5c7868ecc9f2f19ac4f54f2786b20f0c1f6875b0f9e1bec59a82dd07ae0f9478a87831ade04b47934f9593023b8c696895b1f273a844d24f8d9f1a3e3a7c8c1550cbe0cda7c6c1f91f1936860968da09f1f1adc0fc8cb105863cca7c6c2c307353e2e02283149f133e241bd836514053e264c9836312c93c1e4d48a6b13de3c1c5494f719ee22a4a7c3c3c30d293e163338b349f0726fc7718a1c9f03193c77e41f99eea07e27b7c3af05be37dc6b04f558c0e3dba6d0c0c3037917ce72c81bc8be338a477145638be6158c2f844119eaa1a9a157c5490f8507e60fc83c1055e29141f987590eb61f6c37d8d2d028639e4553851d0d52143432b8a93070e3b52157c6b703f22ccc1e0841114d636841578a929b430d9c32b83f10eb21f6c6968efd154e19844f7441187820fcc3ac875b1ab21f6c37d8ee31a5a27bc553854b02d23684327865715260b741c384109b43099c35486a70a3a181c0e08da10186189c2468489058611927bfc15f1bed3b0e1fa83f306ce0efc5174d639d86358a7bec0dd038d3dee1c382dd1de13de61ec8f729e33192478845c19e32170460f4f778c923602351c5fd0d453dd61ec85fd1ee719243524f71942608245354f6f81ae124a0fcc1f906b20e1c1e183f10eb61f3c37d87590fb63dbc2f386010d2e3d6428e8c729edf0f0c1f8875b0df63db67878ed69ed73b5c3008f0e9ed3041c66a4f3b93ea03744d84f0d820e3b5a12ec3d71bde097478683ba9e5f10ac2484d8d9e5e28ba0fccd8d03f20f0c7b482dd07e60f8c3ac875b1ab21f6c37d8f3b1eba15045eecefd17ba07227b4cd8d03f20f0c1f987590eb61f6c37d8f5918ea3d7c7b485410cc23d727b4c3c307e61d6c37d87590fb631cc7ac4f6784e63d960f4831a9ec70df41fa4e4b8eb60fca6c6c2b703f119860b480fe855f2cd4157432b9b1a3b5a0fcc32b1ec60f0c1f9875b0df63d6c1e183f30eb23564771875b0df63d741e183f30eb21f6c16e83e51db2059c10381e306a2193c2e586a90d4e14d429e860703aa035c03b8e4b043a290433081f89ec70cac1eb82dd07863d861f98d090eb5071e6ac8733038e1d2a797cd21137d3b8e2a08f16853b3b8c14e432b86560f0c1f9875b0df63d6434886b71e5d0cae16186910d6e3cfc65841f9878636b43ac875b0a661ccc37d87cf1a120a6c0df86950d2e0eac09686370bce179418d81f906553d7e77f8a409ebb3bfc4df4f5b9dfe28727acceff145d37de07e8df68477021c2ea823a9eaf0b4c3a54f5587460a541994f53825a03ee29983cf1e9606fa07ac0fb01e93d461b48f4c9e9f308471c8c909e9b08246484f4b9b1a35ba7a4c72f0dfd3d1e0a183149e7f0df479f4ea7883a3a9a195c32b0b0209644434f459a121c1a7a1c07b0439392e6d682591c961d627a0c37f06ce264a79fc36714053cf66be83f29e77059c07f4f399ab60fca79bcec51dc13cd620e84889e670df41bf89649e63050c18d4f2f86ce32c207ac0f500553cb66db8d7902fd0cae43888750b01071e14d832b038d3cae1e685331dfe363434b4f298eb61bec77f4f278c6e0c72792c1431e213c8e76784849e4333346418229192900b66c2802d07753c7e77f8f1d9afa0fd278dc209183d3c6660e8c29046a08a45d78f13183d3c5e06e81ca9e2b0f5c17f8c0e9e2701c410c40bf817e0992788c41d0a32130a787c0c309093c3617f828e9e170dfc6584f09894a12ea6b4c1f31ad2083a783c0dd02a2071a782c7d90d9e0fca781c3e507751dd602687749e03056429f81c89dff14cc73c4ecb8c1e18442c04c158a92124a10fc43b043d08fe11f8c148b67014c06a406b888a01aa031c0630b653ade2d68eca9bb7017475b4c198b9a30622c8c4450b21344e2c98dda884f017c2134c85878e321202bc02f00ad30d61eb8d128937118424d456180ba158219dc0391869049e093833a933f) (ReplayFast.packedGroup 6 0xa6c0ef810d04f209cc305860900ba089c2c7803303e61c4438d820f05b20c8c45f87a28e6f18dc13b81fb0dc617c406e873701ae192c2a68d6107ca1adc39d8eff13523c2c54f473b8c6e07ec37d875b18863b0c54f4737988627ba371ca37148a0f041f986d18da235ba325c63703f607e454f8c43146d09de32482768b830f846b042778b821cdc13b83d1188e09641e580c70596192c7a289a91426020c08686e50dc61bfc39d872d037a0b4c7c582729e8b18dc621464b8e6e311c31b80d70c96191462188e311ce3b2c7224e8798221242722c54d092536362a5817703a934ae2e48664988f07ec52281fb10e221d431b8d6f0f9a1f5c3ed8d4d1a5a3b5c52080c30a9a192c32284851d9617d4219848c84ef192413b4bf18a9a35aa13bc2cb04ed2f7e6a687e28e6f0f4431b81fb0b822fc45ef82dd07ba30cc12c8c4313de30d477182070e6d310e7a58efe986707ec5228f451f052f7e2e0863703f63ec45f88bb318662f7c1e682591efa1f346954c33855627ba5edcf4904e52ece7c1870d0fc636322e0c63703f617c213bc27707a218dc0fd8bb30b820f8477c87c90be22f6c0b38c3297b7035c2b98e3917b627cc5018a0f018e197c6054bdb880218947028bdb01023dc41048a2f179b031c6a545f194d63d2c7ad45c184ee0f440fd85c105ba0f7418a8bcd01ae2b84619819d0802189470285f098670b747d18fa106a12f362e083dd176609dc1e8863703f62f346198c430be3284c4f989b10be23bfa621c401183a30843128233185130ce0fd863717e303744f78bdf9e963d725e6c1fb14d63d6c29983cf0e061f6434c8bb18bce12122e0c27703f60f445d885c101ae38e45708fb1179a08245ed47378e6e0a6a5edc4011e9e31ec3128c4697ab031c5224ab397b62f541198bde8b8309dc0fd83d115662b847d885c1179b284c4f989b1079a09640e3c1c71dfd2ece13b83d103f6040c5d983e10802189406187c91bf204fc02183151c0a0b4c50989f313ea3b5c1e7825905592ece08181fb04ee0f445d88bb305ba0c5409f8df901aa008c01281bb017a0eec293868d0d1e2ede24986110b0217d42d0848097670f4413b8ab3020607ec0618ae11f622ecc0868bcd0022003c0808bb6979b030c0fd8ae11f622ecc08681031bf2035400c8bb7843211cc1048c43046230ca5d9c6e11ab23c9c37186fb0dc235647718f5c956707ec55980dd13de26fc7ae83cf04b21be43a581431f192ec613b83d1075e3d1a2e0c2090b812b8653589cb1eb638a47664ab383f629ac52a89cb1ea63d6a13bc1fb07a2168c10083130606004c00780471f5e09dc77c8401035a18940b382190f92035c5598bb714252ace7228ca71e9e08bc5e042779762040c2d181fb0402004400781010626004c023804d1f5e0c0c3be81e907a209dc5f88ab3043a15c41328f9895bf14ac25e4ab383f63e8c1a7816f0c5e198c743857104ca2f345598adf15c20eea56fcab317662b7c1dd4bb3845a08ac5d94bb18206168c0fd82010022003c0808047009a1df40f4821908e62ec413bc4890bce09da5d8cbf11f6208245d8427794d628747ad80c70dfe1cbc13b4fb195263d642f889da988b356477141c7838e1be25f8c0dd13de3d744df83cf0dfe031c12c872f04e52ec65f88c4502162ec27d7c3dd07c206d40d6850d03053dce7228bc1192208bc65341fb83f617fc7b94f8980ba083a7b9c1fb07ae3dca69bcf891a6e28127d6cd5b1dc53e961148c909f1707a47c54f9b81ba0aaa7a9c6f91e671f6c6904f0d9e6628141c0899a85070f5c17f82829c1f0f842004d3786d60e044c94c358a820b741a78fa3181f193c0a48e0e83f70adc0fd43e98c9e36d20fdc1fb058a303c61a833f07d209047864c3583f60ebc7cd83d71a6e07dc61a83150c6e3d4a69bcc0f03f634dc1f28f0d9c72086403d8c40981f0b0c6078f0d058a29740fd8a051f4a0f9454382090d6e32727d2ca5d020627841f480dd070e266c35b808317a63e946184c0f85860b1478681fb1a6e0f945438a5d140a08246074d379e1a0b1452e89e11dc634dc3834fab8caa33ca7d4c3cf0f0534de0fd83af1a6e3e6a2fbca5513963b044c045e58bee17942c04f1b81ba3c6a0fdc2b703f53e9e32a8a8e9f470b741a6428385060eea03acdb700ea358279dc7cd0fb631d25e7c043015507366fb81cc979b193c79d8cf313612ede5078d09156f1f7c696447394063cec4d882ab8cae33ca140c42b04ff1524246425d808602b20fdc1fb04ba090460883471e1a0f5c08182c514ba281413f82dd070e0d144cd808305022f445e28aad155e2edc26683bb15363a844f082ab01ba2eba140c10314ba16ec4f08fa501ba1adc618427f8482281452e82070206086471c807b039a278406e8add156e3c542e0425d9e1a07ec12e8385070628141c3899b01060b741eb826705ca11cc5df8aad155e09fc78a83bb175a2ef4140803904522f345e5858f0c3a07d45e787150bbe1ee42f744739e1a07ec12e8383070a2814081838705ba0f5c05986b716662cd464e827f1e2a0eec647828104523384239848884bb0b0c7d181fb1e1a0b1452e8a8704122c545898f1518f609745df8235192e189464e425d87362974543820916262c540818fa713c203742e0806d0c0209727d3ca871d362a6c32c85731935)))) (q (q (ReplayFast.packedGroup 6 0x1cdc38f873b0d6e2f545998f8503f60e141c381e907c60b7408185410f6e17dc5e78d590fb63b340e48efd0292193c1ab82a1060e31540c38bd306023da460647b7820628dc3db83c307e62f4c3ac83011ab230347b48ecc8e771cdc0f4871f07c60b740fd873b17ab26fc4f08f5d079a3cf239dc73b15c217da39dca3707860fcc57087588e3f1cec39b871f03d20ae41cd4bcf879a266c5dfcf2907e51c7e0fd871e97673d047ce48879e822a1a39dc73b057207a2437c3f11ab6370239dc73b0e6e34dc3a1c6b719611cee0fd871f0e6f0af40f4471f83f228dc54389e11ea63bfa2cdc6130925165e2cd859706351b861e787830fba3b5a2fbc6f91dfd11ce20e84bc87273594355426184c20302197c315110e08020bac4a30a16107425d417182ea05c4015426f8a823bf419781c883d307ec08181e904de0e0c1c282d0868f2f2c5df8229177909be7ba826e861317f4242426f83d209bc18283d1060e0c241a382230d6e323c62a8ced007a164c689824104a6094438887170e2632746708bd30e361b5c3d7805d0b5a083c24d85f70bad0d1e0f4826f07a20e4a137c1e904de0d1c23986b7181a09445e9810b19a911ce0f48393068f09bc1a381fb03d20e441c784730dc2031c3db46e187c2040c1ff8bd30b761b74024848288e70ffc606434783f60d1c0638bb284df07a4172826f08e6088c35b824104a609441248c9d19c22f4c647805d0b5a162401981f30e221c4c38d87af041e175c23085f7889a195c66e8cc91bca33ba239c1e9072735541cd432d8e8626a2180cbcf0086006406a426f8206030c1968d5503d20e3c1f085f707fe2f4c39d81fb01860cb46aa81e9071e040c1f085f707fe2f4c3db81b7166a3614370830105fe3154647826f0c32188423f8ce919c232f439b8cd484df07a417f8c8f05a611cc12c8b3503f633941c9826f0a961d2c2b986f90e3e33ba370cb3503f6040c1dd80bd01aa003c025804d04320c743708c9c8f6f25cc04189f28e77264c0418a028e6f114c11a8e928e3f19647af8aa68dc318dc6c645f78b7601bc5e7447383f6040c5358a1d14aa3d6c79586f90bce1f6c39b4393836e35dc38f886e865b07ec0f48359068e0e4c19683f50f6e1d643ad83bf17aa356437d82591f623c1c7be8f5c865b297451b8a9f150e278412c83cd06590e4e0f481fb02060e4a1a3c1e907220e3c2fb84730e761b844ed865704120ffc67783471939358e6b18c469b1b310c7b84d5583d207ec081839107270e4c1684d018f12133a254c4a90a59311e1df83f2988b1d647724bdd84420662196c0dd1dc633cc383870b0e721cd4196829a97ab0efc1f987590fb635644e589811dc23b347178a67176f035c3038c1495c315046ac87db17b9221e18a85a3063121d61f2834e90df15347b742db85b61592307c4930c1e2eda3e4c2dd1e051ede51b8a4507860fcc6ad8f828f473eb41f947438106284a370c0dd188a11cc370808302191cee4c98f9b12b509de06e8cf283d307a41ec82770d4f17f435244758fc61c3477043238d1619aa14fc7db1df90a76103834e84b71ccc14e420b82ee3e8a0f4c27703f61a9c5ea820b06460fac0fc83c103f6291412c825b1ab2239c47182e502063b8c3a589ef05a606dc2a681e9074e0eb46b080751b6e035c07b829f037a19ac0968f2d063635e423a8dab009a120a353c20b0c9714cc1e083f30eb61bec3e785f19dae1a5c2f7c0c317610c8e0fd83c114d63cf47ad420b84ee07ec172820b153e297451b83cf018e096477f825b1eae07a41d3829f01ae03743e489e084170c8c32583d104ee07ec1058a4517aa0f2c12c81e905a6096c52282590e95096e1e586f90e5606f439d827283d30f2c18b831903d204b4443420b8c960f4413b83cf0416031c12c8eff0df21bfc397827303d23d5c18b420b87a209dc10582dd07ba0c5c18c8051079e04b43c186f90fb635640fd887110ea3e0c6968a411b1a04f46fb420b83f625cc32583d104ee28bc2f881b706da07ec43788730a660f3c32b86a70f0604b418c82d3076e10443e68d6f0d2e18f431c87430fbe1f8439c874704b60ccc2f7820b1aa91d0e6968ae088231f6c3a184110e951a9e32b886f10e614cc1e786f90e061f6c3ec86a71ade1a5c30586090c7a18e43d187b70bdd17c61e885f0986709641394ae18cd62902443cbdb03791cee0968f648c970f4413b81fb020629ac4418887143a3d6c37c87db0c960f8479585e70e6e295416e83170632014409e8d2d14ce05dc0e6473798e6195c29a86a70c0e124c371c4850902013c6fc464b87a207ec4e5864b0802187c16585f715c230d406b8e868c970f742fb41d58a960752191c27703f60c8c54f8a5d146e0f3477f80c704b21bfc397873686470f4413b83230c963be416586e30796096468082d30e96031c1e5872b0e6f050c7b346e383f6291452089f30caa34b429e87df0fc23e7c37d874705a60b746838f588c9709dc2f88d0105a609641e5874b0e721be43838eff1e4d17c60fd8c3305ba2eca191c3d104ee07ec5358f5b0df21f6c0a1831905ba29546908c7513963be453342778c9209da16ccbfd184237bc0078df884ef09dc325863703f61b8c2f88737018e0f2c172829f1dfe26a454f86b71e150a7e12c86f90dfe1bec6a687330e961b94397875b053e) (q (ReplayFast.packedGroup 6 0x151c1f08db69c3f01bc0228e1e9f7b01b40564de1850e1df22dcc5b91bc13eee63e8c91044e2f027dccf3d1a91393629e8e4d1b593ede03980b09f6b14142aa4f9f82a209ea7ccc6b30d41357e2848d5e9c5332147148ee09f0f3a1c1fa4f7387863ba437b87990f421f3c3678f870ce60fc278cc5010aa93b3e1ea86b10d453abe1de83731ac933d63718cf49d03180c32386a49c6314dc27c85509baf0f1c0df4daf8caa135a2f2c5e50921344e0a18f18865b045c1964c65807a344a130c3c71d5d03e607c826089bf00f426f4bd5878a375a487c5411d011b6e03486da823710ec08d47ab88061eaa03ec07d1c61058e1e0816291fb14e463285508b83138c5ea40138c463de42a78013059e1ada231c5051f310fe61e6869483070f2c0e041639cb2070209ec13902c5004e7cf813d0c3e3e8424886250c46243c27a85c10a9e0f4416283ff057a0b2c1fc80130a62060c76784810cd6118a009cc110025060e6088f73156623f2009c1430a1a146400981ad09ce01f46d781829f6712cc18c4fb18d2e1f5c3ab8ee897c32f8447f446388c6146a7d0c527092538462a484ea921f3e846b6890e97ab01f421b4b698032003c06a490f8c3e04f47d0890f16d230544cf4b698b8204f45ea8bc9194a332c3128cd708be241c47a8677031a3842487c62516d123f660888fd121d179660a8436865f0cbc47a84fb1285097e2c0825f0bc93ebe1e08dbc8b8304f42a685c11f3d3e9e0e982d09f4b14e43544c358a7236f2371cdb907e90cbe2818c3485bf149c246413d8a9e3e9431186e28027004c16f813d065d26de75189b68c6b140428288f485c30b8431a4fa59eee0b1435b4fa187fe3e7e2a78f9d8d6e188c7bc47c9836e1f226eecd090f3134c61e081c0986b13dc47b48fd986a23f2487cea3121d1bde29c86f699f307840f1825682c7129c0b14cf18a022a5262ec5011545033e067802a984f167c62e416385be058a5f0c91d1e02248a31ac6450c692f666138c7c935b37746ed49ab935a0df41b389aa97af3084651810717f92ace5598bd7180604145e34063817208a40314bd7820e04245d64baf80e6011c0574ab3984a2fbc0858bae84f714ec13d81c8846308c45ec8bd7045208d45594bd9846208dc1168ab297af2f5c1178cf084632f645f0822504622aca5f0cd31044e2f825eccd0519f208ac5ec4f9b827e04e46fb451382d2144c2754f058a5e3e1a4ecc3c31e0a3e1a4d6c9ad06d627627ccc4f912e13e560788e9c9f1f03c474f4f8d81a212126becd7d188d35966b28d2c9dbb0f9476e4f4b9e962b0a69ccc6d1a713b6e2a683e11db53e2e16a8c0e8cd3168c326462f8c5e19342b38668804b3d94012858096ab0e6465840218042006c080402596aa00940804eef83d6281268bceef1a2d3e0e6b28c748d0f31e43434d038a9a3e3a1d1c35d1a0505f61d1817d03853d361ae8f4c9efb378c7b8ce031bf6121a34fc1eb191d178e6368de30d3d02fe2f180be9edf2ff47018c7c9ed33b641538e9e9ecf0ef41df8a2681ff05dc07f4eef87921042319c5c90c651cd66e087090e8e1cd2607c259078a1ce239ac65705aa0d7c7ca469987921a6223ac4751a59084e1f182130a823bbc607834e8e170f741c48400853b1cb439c82ed04e90a6e383870b0e721cd4169829d053533ee1ed8cfa9d630dc478e8c848ec7128c3b1433385aa0fb475883329b1b19ac53f47839b1a1e0a7b2c023003a040219ac35f06692ece1ad83ec82f3266c5d9813318c205e46254f5f9aa234826c5cd8b1a413d067af8f4114e93d7e1b98361150d05e60bc8dfe85f30b5417c41cd839a1aaa7aece9b0ae512be29984ae9eb70d7c17b4f07877a3b0a71dc5ff0d6238ea6d4cd870e0d104616a84108fcb0f0478347638a1a12fa0e6c3cf039912be1b88e59190907363ef87e502e336a43b140cd836e1a2c2a6852d1aee360430284a7095e121c06980cd02e207326f5c1551bd5104632b84109eb314cc6764e879d0e1d627a9c7db1a5936d62a58db49c5b35643ed8ecd1c5e035c7a9474d9c5a1d327abc66b15353d4e30382b09e97179c71d4d939b2606f27a2c5fd0dc53d061b38a6e85d30e9c6b0417d85de0ba40be827287470f141d142eb85d609ca794cb351e4f2ccc3354bbf879e2efa5eecbdd0df93c1e6c38f038eb63b0e1b983f09ae3012c6b84da9879e36a2156c2ad03790e8e37c86ff0e961cbc173c3a305ce09ca6f5c65f1bd631d2749c131026a1b1a743cd591d9937be6c58d2c9bcb05bc6d5c5491b6933b66768d7e9b531bec3e7878305e635ba6c6c2f51add356e02281469aab18fc6214d3b8a6632066408d209a6f011400d814699db1f5c6a68c84988b004c00d80aa984f3e946534bd599962f240848c26979f195c7d34bb393c2266c0a88a86853f0a7c3ac41e99eea07a2443c3bf04e91ede6d4831c8e6f15346bb40518632014418b45f78ae634ea2ecc54103910cb60218e9683f31764216847a83d307a40e981f883f72ecc44341f98bee1cdc54f81f9135227bc0fd8a45077e2f3c1ac83ed0eb235647708aa70f6e0e1419681e902061adc766861317a6035c79780b2979f07a43db83e305ba17dc39b8a9f03f226a44f78ae118891ede2fb8737153e07e44d489ef03f629141df8a930e770d94437471f865e011c18a45f783f6) (ReplayFast.packedGroup 6 0x172601d8416851b017c0188191011d024e115809280030004241828d090116ce6ea8abf089a2e1224ac5270929169e5c48b7b08762e5a2d1c117090916460008b291bc212122b0c68d0b921c62278ce3d0f2a1f0a0c6c05b031a13c2272cb2d0cfa2c6223fc0351b9510a625a8fb2800308f4000431389ca0c4a192cd9f02450c4e34685cb0cc5065e3468196849b1a346954001849200020cbc5c909c2198a091c5870245063e22c8b768247116471540058d1a198c33284c506420012000c001049a2c9a017c657113d001635d85b880032c64002824b000200bc55a8abb0496048c55e86811582138c192868d031d048e2d68223087e30fa017c00116320014111868d0d16078434086770cfa00bc2d1866906262b7c0cb81230852116471587670ede1c6c36c847f09ca15cc33183210b4e17247c48b5088ff2d7457e805d032213c2214c68f0772149c5c08b75081a18ca0cbc5870b062e0c3118b7c8247113402f8223000a000458c86810cee19f4017868d0d1619a4189812315d62d3c0188191182d048e22685ab0446048a017c68d16fe2e7c5d48b5b09ca399c02e8663174e17245c785911731000658c80010ac210a401786810cfa2e7a017c4b9005e1a045a9402f832e113402f8fd1044638842268031005e2bcc578847f1bce2bdc57e85830b8601ac57c4197832e0644579442989660eb41db84b5085100be01780311595158658c85610966092c33e8ac68ac3092c3408ac080031694205824b16321a3c1dc852703c2000455e8633064b19dc564400180020c945c5862317250c960008b190b4a102c34783b90a4e078431983250c462eaa192c67719c5000658c83ad076e000419284b5096610a63db82c31bf50c9629385a503c2102c34783b90c6619dc33a8ba08003088c58c8fd10b4e00145a8805d0cee2e442e18b8d064a1eb43d9871b0dae083c2b0832115c610a45c38461032e015c0008ad702060a1c05d85b2885313942b943259d6e118433e8fc6840b00bc085808c831f172433140058496088c34683b3076e0d34126800515722d345b58b0300ba16b41928b710b9e08145b08e8d0f6610a436b8b6309e217240c7866d09c22d9a214c5ad00ba1eb43d9871b1ba61b5c712842902aa13c2102c24b157209345b585cf00ba1a3c1dc852703c2102c2d2863316c6398c1258ab9049a2dac2e782230d1a1a2c3798b6f040a07dc33446f38b5a16142eb42058a4e0784205868f077216943198b63040a2bb40188c5f09662d9a2e7c459089a2d845b185c91fa10c96125800515722d3402e8b03049a2dac11183ad076e384c39186d7064a173c230845916ce2d8425a8fb31bf5173e3378b6f040a2bb40188c36864b09340028b6b169a088c5818e130e3a367c1258ab905120a1c5b68ad5064a2d842e784611f962d9a2e7c583169a2c0c709871b0f5a13ae2d685d6864b00bc2c18eb2800b09341118005064a13ac5ab8b0900ba024c0c687230dae173c5bd8035011e114c5cb45cf849a19cc33c8ba309662e72275c67700090c96126824b0cee2b12002c24d076e0ecc1a6824b04461a3400283251a562b22192c40d0d1e1a341dc852703c20c945ab8b0116ba016c0c685c90c663f4433685a3169e13845ad84f116a613ac36a432580ba0c942e48ba5161a1efc0c687230dae13c45c085cf08c22e842598fda89e31164624432580ba1034347868d03c23f442c085a3064a3f6c33684e10d1a149c295866509d90c96192868d16122e945bd8ba3031a19b401a808f09c21b545ce84eb9b3e13c2192c68d064a2e945bd866d08ae13845ce43258d1a118422c8b810e322de2002c24d076e0ecc1a6824b04461a342758fd1000a3f847ef8fc51fba19b47e684c5064a113422c8b74864b092c5548abc800b2ee434680050cca2b22002c325000a1bca192c68d0cca2c32002c325031a00143c987bf1711001634687210e460c7c36b8005011e131401a866d17011bce3468fd489d7092c5dc824d076e0ecc1a682230b4e13ac5ab8ab516022d445ae844d0de61b4c6e98e3508511bce0c6844d00ae023c5698031050e2bac1028fce89d7092c5dc824d044613ac2e18ba515922c345c8844d0f7e063439186d70b9f015c047867d15b200c45d48287040a2bf2275c24b177209341db83b3069a173c379832515562c242b98b07089a169c293852b098a13ac21487731b3e19f458584b31c4e2c12379c5a7049a092c11185270a56083c3908723063e1b5c3bc8573098a13ac57a8b89160e2af4379818d15de001422c84b516e92bd6125822308522aa42268b091f8a1bcc25a8af49553092c1118ac5155610fc3798abb096a2aa27f1c65514a53f865648b9108822e027efcab516a211045a74fdd9fba2b045c3844116f13f767ee8abb08962dd27eec43d08ae2af27e4cfc916e23f6e33e8ba89f9319dc7e44b658cee2d927ecc67716c12eae5b9867717553f5e7eb844508a22dd27ebcb85087e2dda7eac66516b93f4e2ac86668f4f11ac27181a10f4d3f46347868d03c2102c2d285809f9f19f45ad4fcd8b5616b45a846758d0219d45b84fcb89663f263378b6e9f8f2e3c2598b869f8b2e245bd844115892dfe2c3858516fd3e661ea8f98841b16b41064fc3868e08d41178c7a9b7336e41f64f738a5e3dca6dec53b1b793f061b383ec9f7f))) (q (q (ReplayFast.packedGroup 6 0x2cd4000843f00ce16242c1856c80cf019c59a82df032e10fc260820d162a017419080010a2613ac3d787ad0f661c4c6e986d707fe09342ba8b44849b0174000824d0ae613142dc8b3d0aeb00cc0f98b4b011d144e16f843f00ce130432b820c898300041178235166d0836033843f032e2cd416f861f000213045a08b590b5a017410644c180ce10fc0cb8b35000216a4289805d041e130438d87ad1d6e15b63118b3e8a270b7c58a44c18b520836107871b0f5a1bca033c067087e065c59a82df156a000455882290b5a1bcc3d88781157e0ffc333854f0931019e21f8197166a0b7c30f8527092600041d68527076601b4260811507fe094457f8db7162a2c440338e690b1208a4148820c89830454739443f887e2c9a0cbc43f164e2cd40cb83ff0b21065e30f84c1032e12cc0c7c18f08be114455d418f831e2afa0cbc5b3032e117c31944c18a4e39b424944bb822e0a2a16fcb350c3e0b7a225cfd70b4d0b7e12082df0cda3042224c0011621025e04b85d6887f189459a443d8ace198a207c3b3076e193c1a78dd0881b0f0429883b59e7a07021d5cfad1b590cfe34586b11e960eea067c3b507560c52017c0170196033a014cc611782061c6254017802e112c21e4017805210fc00b864f081a143419f802e881b00a400b840d081e112221ec029087e10f400b883d0a1a0cfa224c16f15b100a621f8ad5089210f40148017097620f442085011d5e3dcc41887b7108d12ee25d844b889633ca25dc65515aa112421f88cb0a022bc41d0844b81ae2baa21fcac1081a124406b844b1f56112c560828115aa112421f8af108bb13e437b444b881a2b0424880d70502005c2be8029087a210442a837d1f0d10fe21e8655108110f600b843f0052112c1e08531087a005c25d87970f421f6c36784c1115a08747d28ec307ca059c1ac864f0dd6226a21ec4f5067e06dc01483c1089613e421e868b08ba186c6bb8649025a152c44987bf1a9110f600b840d081e2384289843c898306dc345873688870f047e0421f85ba2b82014c4430051005e00b8ad5089100a62b68aa8803f1d641f840178a62007c2b680170dce1e6437d8e79005215d440a821d1a92130410f45758ada09842ba88691eee2232014c56d002e112c41285751189005e27a80170a0a209200bc029002e186c22e8649028d1b9e29884bb9582103425d401f8ada007c3fe87eb0dc714142bac37f043b14c410e44bb8aa214d4246440b877a0dc41f8411b8a961de200fc01f0ada2b54224811b116620642828f730886235210ec6e31dd1046e00f8ad5067e146c560840d04fd007e00f8ac1081a0454248401f881a102c00f8cbd19922f4c01a805f0206046c66a401f803e2b5425d821d043d12ee081840d0816327c6508bc1006a017c08d8ca2843f087c2b6837f06f2223210fc56d102a0dcc407401f8ada2b0455e839d003e1b9c10ec0130891007e56082810ada2af41ce840b081a12ec1ac8103158215d4014801f02f61b9c57580f3089208743b28cbd199233545dc8aa90a62087c0b14abd84a62af2578cad50a62112256fc3dd15bd2bbe29c8ef695d72b04206849095c7141475148ad9a4e22b2260c12d09812b7e1c186ea95b31524279455f8abe323a093c12707752b5e0638c0c8afb103420585db015211ea2bcc5391d0915b6167840d15821244246854d0af215d42b6857d057a009256acac10dcd2b4e2a383e51b6d10fe21f844895971ad4704443f8a2e10fa563c37f02c52b160778e989583102c30c84808ef303bc3bc4abd881a102c23d482588962092555c531078236f2554c44b1189243e1c1840091cf0f940b386ea913f39640df47bf8df63c0a224c44308911ede0a184c08f2b0ddc63e431987a20c62260c40b081e1924260479386d6082469a47218caa362477e45138a96144a30dc40b081e12f218cc2dd07060c622afcbd3044e3272227cebb1f75110e2058e6a887f10fc30d855e887f0cfc21f84431166103422781b70a5220f41e083f3121e1d62227c44f0d161c82227c33f087a110e206840b08ed10fe19f840d081611dc2af86b3087b112c46a433f867e1e4c221843d089e10fa3c9c40b087a103465944498896239a21fc40d081610fc6a0845b1a7910fe22484431a890cfe3c9833f04aa335c3ca843f081632da3cac40d19811e4e2068cc1087215d42b685dd0816335c21f8cb6867f0cfc206840b0f262f9c5f5843b17d91e4e206840b0f26111c2298d3e8f2710342058d430882351a3bcc3e71ac1186e30d86e78a8a3afa21ec40d087a1b9c227c62519a910f6227843b19810cfe19f840d081610f45f1844317c910f6227843d17d10cfe22b833e8ed307740ef87388e4315146bb44bb881a1534078848e88bb102c20784ba8897102c75284830bce0cae061832b1d8d0cfe206840b08ba112c69e4339867e0ce238cc0711c91023602c810908be0232379c5890bad172667b8f5c8b1b16342e446e78dce335c66584451981131e2638c630996331a263c4c9098e319a373c6e7199a112465f46e788b6110c66146d988761da42d846bb879e1a3e3738ec68b23149c7e940018b22000233ac5051ee519b61538fa0832f2b1c337867b1592065c56046699c6e3042319cb990cde19ec5cd8197172901960328107043d173e0328e548b97372c6c885ab1d19) (ReplayFast.packedGroup 6 0x1ac081827710ba00e41f288291eca0374610403983c601ac64881e118fa2c5c58c87bf109215bc0f38321069e0d346c280390e221c4c38d87af1c4a328427384390bb608346534039807207c40f78dcf19520b942c98263195909de3df82b9109101ae3df80c710920ae4063835903c6079c03588291d420f941a780a98aee15fc331406b818e217408181c501ba3d94035880b101e202c56d8add002a009c1ee8d8507a2051c42f8133183501ae063885d01ba040c0e28f65062e1efc424835901860eac13b81e1183a078c60f86190c4230945598c2d185202a41aa858900d6308a1d5c103038a3d9442e80dd03c60d4c617816f0caa21b218bc0c706b21efc08181e303ce078418b8ed9105220941a783dd07c6219442e8f65075603746158c1d03e21c543dc8562904b031c1ac83170aee15fc33182778c9e078c0f38ed9105205bc6fa827710b90c5e063880b06b2079c0f0882506f2217c1e88315062e04b431b80fb1ef221da412c80b101f0dfc43247bf901e031c3df48159d923c8a3dfc2230206005400e88251052205441880ab1016020c5578aad10821efc41c484187ba20f61fd8d849073088c1ce48318206078c0f283870716217c168886507c60ef41f68e2d0eb12096111810303c6005400e81e703c220647dd8ed9015520661f28ea10aee078c2bf81e71032059c3318356903306dc1118103002a0074055880b01062abc6c283fb1f4d203e1118103003a07840f18ebb018620641118103003a07840f18ebb01860894119880f192d206663d822d101e321a40ac2230186040c0f1801d03c22f647dd880f8b6a120a3dfc7bf0446040c00a801d0156203c5e947bf83c6078404080831d763eec1c387be901f078c0f08625068d1ff606388488fd7008c00e8015020603540f181e117fa2fe45fd8acd070a0e1c6c280ab07b22eb4113885b1e3e21223dfc0c710150cd616a83348f6f192441c47b38cae24e23d8c1e912891eb60f4891285471524215848e824f0f842a380751f7e388c0db868b07aa385435984010546049a3d3cec503911de679c8f168e6f0f046a9455589ee125c2aa470181e23102373c4971f6919de0568bc08cdb13ec0a9827a8c6713ec2a8461b89f63b9a307cd671a5917e62988ee88beb14ec78b45cb8786172668f83f28b8f10ac70845c38782227a2e0c12d0df63ea22dccd590aad12be1de84ae8b670d641fa45a78df61f3c7d48d750d2902ee1a28f128133028404c802a802f02ec02580168b431df461384888b230c6c3be84868b033c7473c457d82660dc42f9423d8bc2171411e457599a630bc0848bd08adb12246fd8c828ac31f343eb8d591a9a1b840e545278a821302289c6f90f9a1382275c53302c613962f786ba89c33b5c2f78ec6898335643ed8ecd0d56035c3038efa82d705840b5802e892b171c15483390435112e2c385a91401005e00b8c5a84bf005c12f443f802e3e6a207c0170c1d0ece00b8eca8763005c7a843ad802e37da07ac01701e900b600b802c8283005c0a04327802e17d2179c01707610b7e00b8dbe847b005c2c0402b802e00aa106c5ad0de5063e2228dd90b9d024603984670cd610da033c23d0bf1001659a8067087e144c048800509d6174400083ad0a4e0ecc1db820d05be139c2e084e3069e171424987a704ae063c25a831509660bcc4fb832713f6117c32f8b9a85bf08341d983b7069a158416f84b3081e2e6c2288b80881f103c2288b64881f12cc7ec42df841a0ecc1db834d0ac23f22106c3b70b66174422584b300920ecc16f834d1f9215cc207820d0cce0b3c28680b285bf068416f440f9cfa15ca160c52f0ded00160488513087e174403380010582001412b420d8596199a002c4eb00022c8c58a8b111632162433b8b310e022c84035820d00090b061608067087e0244275852707660edc58a8b191ac2103c4d787e30a821c340e481490981103e033843f012213ac160852707662c5458c8d61081e3bf44d742c180ce10fc04884eb0a2613d42e880010d160b0412b8a0d092a282c2978b151632103c37b449580ce10fc04884eb0ba20004160825701ae144c1d98b15155e2c642078cf3166226bc2e489610cfa064459684b715cd0c4e2978fb0858301b404080d700ce10fc04884eb0a2600041d6868b076e0454720831505822c4458c8ae705de29f453885330cfa2762160c001076e0eb418a868b16222c6457382ef14fa27e449682c1179a288a048c56d00ce144c27083b3076e0c4c03882431d06024424a81a10d7d0c4e03384e50aea10fc289857d05e616441898fc88b2300041db83ad062a06b457f8989155e061c573457d800213842e884b31c0a00045908b11155e2c7459180330b95069e0388243034d1396033843f0a2612dc27245758ada019c21f851309c217442d983b3076e01c412180911cca112a2b6c0670a26138415482a7092913861db87c309c20ecc2e685c106a2369415c84f0812302441a8821889d700042b684eb167115b60008233045a2cda289c43f00ce144a295c68d0d1614ac32685a10979144e5928681163113ae119822916990c9e564800115622ae41d983b7156a0d3c112832685e700042758b3916860bcc57444eb95f60bc417a8aec89830d344ff42df80de3974058424d84862fd2106c5c31655065e1c48c1080cf)) (q (ReplayFast.packedGroup 6 0x1c8e252852c8e3b0e2c2b9461b84c2366430d41cd8a72073238cc3c11b751c5e29e8dae86670ef419940678a1a1eda000c00100cd1c5629c8d18883700fc20d418d846e06322c1c5830685091e12387188b9f11142e7471180022d2214ec3c5053905f61e5817c8db301d4796433386b60cca066c3e501991b5e1e3878284bf0ecc12f42e7873e0b9a141c00105051b460008f14847f000411f415b8cd6056c0dd81b9086a00bc01586bb8842120a33fc4a30a16171a2cdc5490b35183e73d80050cd517966dc8550844f078c64e81e1191e0a6461882c7059a04540898bd3181a3354113805d1876212467082710c4233922d9c3c10a762aac1f981071ab901ae03582b70206005401180d5061101ae081868b002a008c035830901aa17fc6c081b7090215346d8406b820601ac147c309002a008c16180d480d7040c7b2828f00d6187c2d9428f82063b3c16881e503c20f6c2ff828e8b830f047dc45b38bfa15dc00e8eab0bc9165606388608b2714c46a7458186ce213a2b2c3c10af900e606e80388347068c1cd456386fa35922b0c3cf0a5e3ee417a89d888db078c0f281e71626327458a8c5883e30f3c1f987610eae14bc4ec86371f7204b44368ee703e213d4435841d09850e261c8846c86c7190431d8564869b0d8c1f841f189ee3b9a054c34f112a02a44458443024734a43ac40a9869e225444c856103c6079c0f883e50712048c0b383570c9e02a41a687590fb63e921c4c34f112a19d444c41f1869e225444c85610a62158c1a78895113215840f8853b0a621fa41e081d70712058c7dc8e010072047428280610fb9158e339867f0ded158629887e90782075c07d8f050f9a1f5c3ec8d590eae1b3c7188fc1111e222c1a6882d0a760c440e5855700c204742b0434d83c6079c1f281770b660d32105c3e504150d3e73e834e85e318dc17844178a660f041f9841713b1138628b8558896f06743ad446983ce078472344178c6e1d6c2e0831a869f105c2bf85770cc6078c0f3846906b20dcc1a9834f0292009c1d383e508da20b44478d2d1aae1762236c1e703c23d1a234c4690c1e2372234c57f0aee198c1e0856f03c600540f381e10a66183c18a85c302c618dc31f812d0186223c18d831d070a0e9c42983571b861f442ee81b4882f105c1fa87590eb61f6c37d8d2d11ba1aec2f78ed6882f0d9c45588a10777195472643ab83c607840da43898a761e9a1a3c1e303ce07841c38fa3074e3d1a18bcd971c610c5636883f0862314ec282852f0aa10bc60968d5e85df14e43554277818e06f2131c51d1915095e2988ea284ab14bc1fc41f18c7e20b20f7c657115505fe2288a0082f7201c31f87f2804f078c00e802703ce05ec43a817e836b3f0c1a38c97044e321a0cec6fb0f9e1382049c65f066901ae00a802319f60352016c7391ce9007e08180150046007c016806b033a024c06a8bfd04aa19f4603409380d6040c0f181e701260d346fa83e51eca09da049c1e1005a078c0358257033a088c00f801d064207bc5fc8bfb17fa2eb42c982f1006607cc38887170e361b5c71280931802302c23484e7180a10e46ed419d80d600b400f8263033a0f941f181031eca0e9c0da84b70206005401181f1002a008c06a8bfd0622301213bc103002a008c0f8c0d5156506d60818f65002a079c0f08023062a03545fc8bfd17de2fcc17781f0833b098c035802d0446007c08181e3002a079c0f0802306420d3c1a680d517f22fec5fe819d096e12cc5f98bff17ee165449a87110e2e1c6c3b68e25082e300421c84e6833b007c08180150046098c06a8acd03ca2b3c016806b03ce078c1a683bb17fa2fec0f08bf9180a06745f982ef032a09dc0da83118d0209546034277901a202c3248c431045067618884b91bfe2ffc0ce80410b2a2eb422b89ad1c55098e08180150046007c06a8c0883e320b406e887880d7040c00a80230642007c0168385071a03540354123901a18fc411406b83c62fec0f08bf904460054013814717e600f403582f51812094c1288c07175a16b402e820f0e3a1c8c6cf86d70246126c5ff84b3180901ae0f18bfb03c22fe4111825304a2301c5d685890b5a01746b4402d803e040c0f18015003a0784011802d109201ac1ac80d517f22fec1138819175a20a441880aa80d7098c424402d803e07940f3827703de2b3c566802d10a20f741dd83d507a207c2016c01f00d607bc5fe8acd159e09dc08185770ade15fc0f383eb05a20f8c016831707b22efc42d431786e6213213bc06b003e040c131c01500460354106422597b21894658420d83c607845fc8bfb044a2ff2035c01f0206078c00a801d03c207bc5fc8bfb00d608a41138c07175a11b42da8c0117fe1b64601406b803e07bc5668acf00d60d642bb856f0afe079c42583e3005a08341ea8851181a1604357853110ad0836035884b07c6007c0f78acf06b208341c187eb10a1083600f81ef03e3213442d856f0afe193431f8c0883df040c00a802301a901ae00f8103002a008c14880d5159e2b3442082d0803f031c00f40399aba0fd200fc06b0f7e212401c83850712217c43283bd03de07c40e98829003e078c0f28e2c83e301ac3df884900720e24432838510be0ef41f687591ab207c47508eaf10d907c642e8ee3105107be1f283e31052217406e8f868073) (ReplayFast.packedGroup 6 0x99419c8218807700ec5e88001197611dc66f832500762f4423b8cdf000232ec3b987bd00ae088c11b822f046a174c6578c9b191a017c5978b311822306414882a9050a0c146738de30c1a177c671405f884e331a029c47700a6337a02bc7af0daa000465d847719be161c2eb85ab0b52331c6738001197600ec5e8803508ee337c2458c2f011a334a01dc05f08ee337c02b8c9b000232ec741832d19ce302c01d844a80bf017c6638057193611dc66f8001197602c46468233195e0cb460580b519b639b404540b580ae326c23b8cdf016232341198caf048e314c7418ce700be331c2d58001197611543b38dd3067a38cc6338c2f033e1afa058c05f198e015c64d8047000232ec19687a51816022e617806519a5017e02b8c9b0f8613142e682af00e2078c0008cbb08ee337c2c38243065a39c471e8c11185e0c8407c805f19b6022c62984550ede1b240588047191a371c6578d9d18ce01843d540b180e2078c126802b02de0246171812a8117011470f802b024a13b202fc32d0486304407c82a5052238f419085cd1ce230bc3e184c500e2078c23b8cdf034e138c6298c67023a018402f8caf09e20624171815d00561bbc02387131b8e323202fc32d181602e40008cbb0076100c59780d90516323408181d90d81015e23b8cdf00be3234023808b044608b465780b519d602446638073016206ac02b4091800232ec02f8c8d08ee337c0458ed319c60414605858d0ece374c1118047045a32bc3e88c670b5a0cf466d8e6d0121041602f8c8d08ee337c045822d195e02d467584bb00ad022e02f8c8d011602de7698ce28117017c646847719be16b40008cbb0b0e175c3d78d9f0b1a302c0458cc70496045c5d7408b800232ec23b8c8919bd017e23b8cdf0b5a000465d822900be1ebc74640638252339a02fcd9f00020c0a01ece8319cd0006000847719bd000600084b919d600f402bc67b19b500f625a8001807a00046578477061e337a000c47719be0004029c5ab026e331a000c03d08ee337c6298b2f1662015c64d824100c62f4402f8031191a014c2d28c13000208fc3ba8201198e01dc03d8c0b04fa11346178c67092a04140c3808a80bf015c64d818b08ee337c01e824100c62f4411a8c5300be02dc377418b80ae326c120803d00c62f4423b8cdf046a314c37987af016f1c4c05b4063809211c40d58bf480bf10e4120844d198e396c71e87c31c32319a02bc057191a11dc66f822900be1624629806319d6319438987af0bad018e259803c80bf00f423b8cdf00c62f44024825100bd018e23b806319bd02de63284b319d5015e01e847719be014c124805700be2f44031c45f19a5017e21c81ab016201cc6698445198d015e02982491c361694100803d08ee337c02b822f17a211c47c6828a80af014c2d2824904022cbc10186d107ee1dd46058c3d19d600f423b8cdf18a6015c5e88471058e0a2a02bc58500be1ed402b405f830a061c1cd834118cd00f623b8cdf19b6018c65780b708ee337c02f8cc700c632bc09b8cdb007a2f4462980310b1208d40c58c9b00ba126c26f86d50da60524389871b035e07cc10782e506420e641ff8cee831711dc66f803d17a208d42c4805f198e018c657813718a6336c23080311cb609046338c1100b60a9c2ba8c38826f16b42d48c9b19ce01fc1208dc480c711dc1fe8cde80bf314c66d803d17a211dc66f846100be018c65782370ee20a32031c47719be314c66d803d17a2018c05bcc8d00a630f424f406386b2017c2d58423032611840188589046a023c36a86d319de1c4c6e983ff03e63ae419e82e5098e137c64d8241068a0e5a01eccdb08ee337c62980490b0632342c485d100c6331c2d58681195e33bc128846707fe1dcc3bb877b0e260c7c3928137007a319c0cf8e570736326c19082291c4900f601e81d9023a01a42648e4f0db60c8405b839b072e029c17281f504ce031406a8c0a826f336c2c18c8d0ba2018c663847719be1a04657825108ce1ddc18f87730dd233bc1ff8c53007a01243e88c67098e13bc08e80690316393c54a8a09026e08a4199446788ee337c2d58049067a319c36e81150123334c2e78c2e80c7336c2c18c8d08ee337c024846700e62cbc5988681195e094405780910206045408b84990b8a30bc6058c9b00c6339a2e8c47719be116c669458388ee337c66d87bf016a127e33d8cea893319ac3e1408b8116339a23bc62519dd10962a2852c861f12cc33e8cea861b122c61743038b6232ea0bfc5a90446114474687af1b3e161c0bf85b1006a32341258bd083b7088c21281db19d60c34636830f060632bc38f845d846e2f420edc5a90b0e100c31c879103b619a464d442598ae31ac675830b0cfa32ba209c5a908a2161c20985df0ece1dac6e987b90f0210942f684990a5e117201fce8319ce32bc1218233191a011c7698ce307fa11c465d8cd30cfa33ac62b8903061e0c0c629871f007e099c6e58d9b0b050ff63408cda81b301c4023823e808332ec2c3840319b6088c2e88439165e2cc4340867b19de32bc67580b5191a0764020822919361f7461784771b3a38f460c8cd318ce0c841fe8061030a069462985b10f5604743b3876b0ede13e436386ed0f02036424f44778ba211da3eece710b9a11da3dfc681195d1ede00b8c528a4b14946e18da108e5))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c4248259059e21441df80230066213c12d803b8c0e124a019c0251dba0052012c033004a1d62019c015059a0b3c42882c7188e2122012c015004a18941668827057e212c163884904b20b3c42883bf1ab21f6c3a585410d56182477e862d0b5e1f9c0f181d703c200cc2ec826f01c20a6406f812118f6325c2c487910f1a1b140f686c2804b00541668827059e214415f884b058e21241138c470eb21f6c7174023804a005407880d7058e0b340118849104e00ce7438c46804b005416782cd10a2008e00a8115003f078c0f08056803b35642894015803a0b1415e803d008215ec2bb856f03c600542bf802300760094035801f01aa00cc03185951e363b42031cacd00c60fdc1064033803e078c414882b006620ca035c2c505960af442d884b104e212412c83cd01ba007c0e3884e8077007416282cb007a15dc2bf801f0076213c332805f8cae000201dc03d003a0b1400f83e1036e0af40f180150046035403185951da2082458a8d8507f63e5a019c0c704122fea00ec03300fe078c00e81e1193a323c01d88510abe08a467086210b6a120201dc07f006600f41618865002a008c02f403380d600ec297807f008207841e18c8f006627642b08fb90c6e02a40968468806700ec035807f007a00cc16881e3002a00740f0802301aa30342d987fd018e20a42af81f107ce3a6c0554033807a01fc0f0803b00d6323c0f18c9d00821584054803306b2105a019c22307ea32c43b0825104a61d5c5e98ce1006616b42c481f30e261ebc37984971e3100ee03f803b007a22f4045887103d2007c44a88a706b60b54775875b011a215c15c8c0f110502360f0869e811700ec45e807f00d600f416181e9112a0f0c42b836f07da1d6c3e786fb03c21b5c647407f8076010435b40719ab217d2035c03d008200ec471808b00d6335424b807f11a2184c15180711d423d92045c8e311861894311808b11ba023424b8eab11a1023627c81e303c233d47908ccb06b20d9c1b9837f10b633e44558899104606841a3408b8c46187c31281e303c201fc64a8ccf19063344790885b05720b0c4448877053209c43668c4680ff125c14088d080e315dc2bf866503de0002035c5770afe237433180698caa000201dc041069e33fc409803d00d201ac01d8de9116e11d441a406b9026005400e80ad115e02142838bc880d3204c01e8577002a007428a8509015a22bc21b8085178a38243128bc7088a2f2a032cc7f1a59018e567883d0419017e06a8ad6807b010401e82cb058a1fb43f7805f00c61fcc0f587f30ade15fc0f0864d02f60ddc685406380be00f416587ed03c6005400e81e107a2018c3128389015608c2031c03d07a2017c16587ed057a1fc420083dd0fea0824236405f807a0b1400a802301aa1fbc16587ed057a1fc40f183f707f60ffc02f81eb0fe60e0c3fa820900c62d7c6c24063958609c4568405f83c21c445a38d84807b010402f87f1056e0ae43f687ef0ff2201c0f18015003a0784011837d07ea1d6c37d87cf01aa3b5c76382710bce323c79a86250079017e3fc82910082201c1e183f30eb61bec3e7805f05a23ea46b7812d0c6e11a40bd405f8586010440383c307e61d6c3e78d15002a008c06a848480bb14bc2e54041851e010202ccd590fb617646918efc80a7128c28484ec80833b3c029806b0fda078c00a801d03c20104055844e80a707940f3805307aa0fdc19f40538bf6014a02bc1b50c4a157a029c06b0ff20d640358803009b14c41e083f50eb61bec0e0804781860c22020c06b0ff201ac3f681e103c601ac0f38ef10fe60dbc112403f8a0a380201ec0af036900ee2878e0a804f195469684ff0d0d006603080b90d8100060008cbb08ee337c00c845119a500660008cbb08ee337c01e8bd119a6006436a8d9f08fd00660208caf08ee000401e803b08f6334c65d8bd1006a006466f808d031a30bc633802700ba326c2e682a71e8600fc0bf8ce6804f11dc01d8001007a11ec23e8bd1008232bc65d8cdf031a319c27180350032334c0468c2f011e08140c281911816009c3db404188ee000401e8cbb17a200d466f80410f5e367c20c404188ee00040298cbb00323a3466f403f80b20c3201ec019000232ec23b8cdf0b0e025c23b8cdf0b5a16a401e8c9a80330064671803f00822f4201fc03f1936088c23b8cdf165e2cc411b8235195e015c64640418032338c01f8c9b0076088c23b8cdf000232ec0388047191a08cc657804108d606ac6638cd30f3e302c19d80650ece30bc6e982a71caa02ec0348c66808f006405b403f88ee337c117822917a23b4c6464019844600ec0008cbb08ee337c2c38019193608bc114822d17a232346578041008e06ac235879d198e334c61785cf00ca1dcc6058d9f050e380c20d830b18a5006601d8001197611dc66f8019191a08d45e880411d0611ac6738cc70826334a00cc03b007e088c0008cbb08ee337c2c38b2f0032371467385a90bbe036411f8bd1009a302c2c687670ed61db46e987bb0f720d0c2f6826703b6017a01fc47719be32bc01f845c8033088c23b8cdf000232ec5978b310032003c03b807100fe30bc5e88cc7046e32bc609808b050e09f4605849500c61632045cc1303fa080417f85670ad20a8410d82650671015e2cf82891c3607fc008800f060a0bfc3d482a10ae2) (q (ReplayFast.packedGroup 6 0x14742a0853d108623647ca880503d2225c1b987e502c6011c472412980a200f445f812910b20df409b81410eb20fd20a0c051108606143ed86a91a5a193c32b88d91152086c6da413780a200f445f812910b20df41e087a707ea05243ac87db0d5234b43278dab11b104a6028803d117e100c09488a90572221409b8805028214cc4728f7b0d16225c1028eaf11b10506028803d117e0f040f2413780a200f445f83c103d21de41f9889710861d6475781670fb62364354854b07d104a6028803d117e0d9c32b8d670d5100f6028813700a200f44548407081204a441081411df2210c2a0823e807b01440948821028200f40fa87cd0a1a0e2c76a8143112e35fc47283d50d622eea0a0c03d0282014446c8129104207140da84f509fa052446780a703660e2c0f388a88283014409bc5331d9e2392094c03d00a23b6c421812903222362094c051007a100c094853311ca1a2c102412980a200f476d88430a82102420381f50ea2064c37c87e30292054464288a903de225a054c409080e062201ec051100a04dc01e882103d2225c099814100a207a444b8133078e14cc472868b080a19ac46c818709fe11d4454812910861e1405486fb04ee21ca0a0c40303722c6c5728421028d00f602881370a662394345803d11b21434191852902d900f602881370a6623940a088a91ef6225c1e38655080a2fc4421817f1a5a33cc27a84fd0fbe035c46786fb1d56149424784930bc210b401e414180a204dc28e8c7503c21f840ac8d95034d04de028823311b2101c20481410ea61be40bb8821026e1e1412081a7908601441f0854d1b6e35ac0a481a711510906203840900a205043a986f91cf221cc291870f1dc60ad4442423380a2101c20481410ea61be40bb88210a461c3c77c88431dc639e444282b510e505de02881e90465050602885350a8214f442188d91df2128c41081e9112e321409986fd04420de40cd88cf0a1610ac2748d110c9e05240bb8141115107d602881f51db6210a11fc6570ea23dfa11ec3c102b214fc3d342358a1a05b2119cc85112d07d6204840703e9005e25182a308e6005c6e14231886a3842117c4f911bd0806204840718ee0802116c7df04531aac3038280844f18dc18c42258cd61a340028eab00ae142c20e8430843705dc0b78808840b19ac00a81bb03722c6c0768204811b0f8404641fd81d63a420f8c3e50b7507b629783171b1d076e0ed852c80eb195403a41db894e022a0c3c53d0cbe05540d3835f05aa1d220b5c209066d049e20484070a7a1d4a03ac3790d090146028807503b610140b58187116213f40bf407580a2101403a818700a2049c6f988d2824f14f420484070a6607b203ac4fd02fe0712028ccff030e39f40b588b903e220fc09388df000a20741f0854700ea388c0db8f5911220f4407b8dc90db235e401584ad07060b7402841f19b9239f40b588b90806145c40e81f10a66237c3598f99096632f20f8c5410812101c3a7852303261f7c381814902a23214451889103df3e0456f41ed8e9e2ada0edce7d02d6061c45888b909fa07120dac409080e14f43c381b4838b102420284070a7a19543c741899f5214cc35c40538c9e014a0b5c16b1cfa07f46e48189038a151c0f8855d103a1abc1bf84eb11bd062673e816b03fa20fc0c481ee82d7061c0b5883b0a8e156427a81db03d905ae0c38dc902d6145c40b420f8f9e1bec7d482f11add0836357876480a7150c029416d8cd6128c0dd81b9041a05b421a8d10841b018c015842109790816210802a8403064c0ffc4cb1df907f627e81da83eb15043a941f3864200920f8c4f50a2207c42a38d6b0ae600040ed8657114507c60ed883e83df17ec46f416b89ea061c0b581ed8a1223220b5c53f02d6093c77041e78812101c29e8c7718e9079620484071cc20fca0c4c5330311078e27f81da83c314f46968789036900962b9802483b7102420286551a5a14f468041d99d56179c1958dc283af0f0c0e3c37f1ac902d60c68696807b1074755803d0c063c2405a41b58812101432a84d8834f1024202865f09b1064e20484070a461c3c0e44191880a13fc0bf8409080e14fc27f874f0f0a05aa0c6c5e71d55041e20484070a461c3c38181cb020e07020c5c0a7023106262a08409080e3bcc29141878a2a37220bfc1291b2a1f84696417b8a4e1d620b5c409080a054c268415b83d22532016c259077e00b20a0cc85048a0cd209bc40708121d3a094c51f0a3a19542674125877a04cc2f9410586ce0db41b0898681f301e43e040f58f9e1bec2998ec704e2060a06cc1671d3e06b407380eb00c5033613683b481771ec453d4015802a056a00bc015002d026600a8098816f00540b540b5802a08f2017c015005d02c600a825e8157005421f40a9802a033204bc015081d023e00a83b2811b00541d8408b802a0eb203fc01501e901ae00a8ebc80c700540a04057802a0c9a020c01505e500f600a82de80570054015403383d62f52012c6590001008e0f582fc803f047401b8018802b005416782bf003e0c24012888910fe14cc5d885ca803f008c00a8117003d00960128023002a078c0f08c9d191e089c1148ce90c3a3382012c0150c46168c31283ab0047005416782c7059a212442883bf004a008c3ac83ef1dba1602011c0250a9a005416682bf1096) (ReplayFast.packedGroup 6 0x3960ec8a94817f0f043bc40a994ce27ac0f48a7f1b523b8a04dc5051d0901ee1c180a8807b3b8c06e825919e6193c14d401f85ba3da2005ce39043201ec6d340098016002448485391292026c005803d12960024484868b003e24f428e8535036e3ac41bf892f0b860f640968f790c92074c07a83e505ba34943e48d61063a0a0c05f409b91ee33dc07a403d803e192c49e401f8012242476f800b0a722522005c01f00162524357800912121a2c2a381b70bfa156c256869c803f252c00f893d001625240048909026e23dc67b80e5126d007e005894900123b7c484400b8016007c358893d030e14c42a8809b001224242a6803d122e3ddc4978f070eb21f6c6938d6b126d061e1e0800912121e5c3d087db0d9e349c35483f11dca3c1c49b864f06b223dc473892e82ff17fc2a6868b036e36046d88480807b0c240618d7d0305002e4a5801f0a9e144c3ed86b70012242401e8d270f3224dc37d87cf17e2002a00fc187129633ec0bf893d122e061c4a583cb0a6217f46dd8eab003d05fe0c3817e83130b741c18ddc830f0024484854d0a261f6c35586071cbe124c0c4893d00ba061c2f380f90c4d06260048909007a31cc3cc89370df61f3c6b5800b9f5235bc47b86370015061e0c6805c82830764197401f8a02250a004c007030e24f40a081891296346c4a4801f124615043ff8531078217046dd83f30eb21d6c6ac87db0df6176476686ab0382047407080df052e00dc0bd80088313007c49185410ffe061c49e8dad1dea0f0c3ac875b1ab21f6c2ec8ecd0d521aac07085af052e18240bd8739024218b40038d6f1d8e041c2c582da830f0b140a0c01f1246150448b8259028224f41df8c470eb235643ed874b02f6176476686ab0242035c07080df0c0e001c62387610eae1d6c37d83bf0ffe3bec4a485c10a6217e472781c10dde032435e4141828205fe767894a8283050448b417b9ab21f6c137874a829b0b2c3be4141879a007c49182590a82144c6ac87db0e961764354826f1d9a1aac16981490c9e24dc06b860707ba1244570819706ad02a61e882dd1a1202a2093c2dd070a084a072c3c318e635447e040cd8bb20394766401f819a24bc1e3801f12920af449e817b07e5041e00383c707e61d6c37d853313b2172c76b8fa90bbe02e4749836281f7178c34f401f819a24bc1e382910ffe14c415e893d07e61d643ad8d590df61764766801f1a6103d649b805f8ae6017a066c541020e245c07a8949019a252c07d893d188e13043ac40fb87b20f7c35980fb08010336083891705ca1ffc06682bd1279033600385330796150462385cb13b21d642f585e9019a35643ed874b0bb21aa4355812104de18ac2d782da81eb14c40838917079603d43b286b1127a380428085fd1d56250a07ac2b90a9e252c07a82bd0d6d03d62988107122e0f2c15e893d188e38042e089d90eb613d4096863701ea130c3be8c8e820f0a443ff82b5127a0f041f987590eb6356437d85d91d9a041c00f85271291007e003801f1a91041e76b8f77129503ee1c8838311ee3b0449b40e5800e18fc0308f591afe03ec3eb811d026a35340ae8ed71c2e1bba054c7070fbe3bf42ec80518c9e052456f403d8a6614e42a8850103b2250a01dc3dd0706087a005c12d02660c6449740099cee393a003c03d0a62002c00480070812101c29c8ea900a205343ef87070f32154c01d8127030a02a40a08e2f04023b342ec8efd0292193c0bf8d27114605741ee838b1ef60d44378889105a61b7c1e38755020e0a5c072417f8812101c01e8ea90fbe05040bbc70702db38bc5db8ecc828302a4093803b007a14c420484070a720534028870302823be4033882f0a02375c41d812d1d4d05060548127007a14e42988409080e3aa43cc814d09ea014438187df1c621404693883f1192228c6898d6b11220f1c29240a9824e00ec01e85390a621024203814d0ea21f5c0288703028202a477c822f079e17c20a0c03d0a7214c420484071d5205343a887d70e0e1f7c7178ecd1dfa181c06b8c15025208ba054c127007a14e42988409080e1d443eb814d108a14040548d6f107604b431b8f10825319c46b74127824e00f42988409080e14e40a68501102e3aa43cc8e31045a2072093c03d0a7214c420484070a0a053201dc03b024e00f429c85310812101c754814d0e0e1f7c41b8e2f04023b343038141117100ee01d8edd007a14e42988409080e3aa43cc855300a21c0c09387fb092e3a2445888670c023aaa093c03d0a7214c420484071d5205343ad87df025100ee01d803d0a7214c420484071d5205343ad87df024e04a61e08fa50cf20fc2093c03d0a7214c420484071d521e642a987df113a1fec0f38497117208a4458403b807a14e420484071d521f7c2a680f100761aaa028c03d0a62102420385390a4500f6028803d117e04a4410812711ca04de299837f09ca2b1a093c051007a22fc09488211dca049c28e8051007a22fc09488210eb21f6c3558607026e225c092c371008e049209bc051026e07a440281598a9a03c424941278d16014409b81b7007a22fc09488211d62225c7bc860510e6311c3ac866b024e236209bc0511086150401e88bf025220841e0813711b20dfc77283930eb2181c6ac8ecd0283035c60a413780a204a40f188208253014401e88bf0252))) (q (q (ReplayFast.packedGroup 6 0xe3406c42db85ba3d1a168c53d1f2a2a6a15ac3c10ac50ace6088ca0827f02540154139827204fc015423d86ce08f2158c37d13f9077e0ee81df0e950abe1b08d1680cb18fc1e480648553268c0438966854f035c6ef42a5879e169a151c35b005b0b5401642a19ebe3c1a14dcbdf1a590a664cd8eaf1f25014e0a4805300bd02fe32b80be852f11f42df847884270474109428b85163212147c51f09a50a3637b87550cb61974142416b86d21c243a3816a851704cc5ee4289841231ea143c5370c650a1636181f485070b9c607427d8ae601a2137c759188d048e0918fc0807f0f04298803e819b35fc3e68d590199099637d817680470de41e2802284bf3bdc4eb425b8a763bda129c36902d50936280850512ad0926282850112f90076348801c83e713140f942478d1a1c8a094c1e1025109161e083148127055404942418a620f042f241778fbe05da11fc42b0a9235643ed81cb0392035c0a48f2f1cde181c35684f2846b3a8452841e1858a0782119c3dd121d06563ed82ee80df01bc0398d1082e7152411a409182e602420c0c181176a2f040ca8bc8845f369471c8d1d1cfd08b6140800484531f4c34c421f82863a9a105c3870415080621080d3091107860f080178a16128c00b85c683df1adc59941e183c217fc1ed86a50c8e078e32180b1816210cc047827e83c3153c00286b71e4d07466ac87db1d9a3d5471741cf837212a2082c1cf020a0dfc1b98984839f04144c8837914d906d616e8356834f19ac6e1800483270ef45d940ad815a2cec03681ce825301c471d805e81ab01c4358805f80e217ec02f40bd86fe0dcc4c5405f80e217f40948a9b090a12040278193036a184c15b8df901aa124405e805f07c6069c15841b5801227ac0f48a7f077a1e8c533419380e204a40048a9b02fe29046a7851d0325025e3188096834f3aac3e1419380e217f4242854d0902013c6fc84930c0e1cdc355412980e204a40aec5fd090a030c206412980e200242fe853902ba28d474281290901057629885fd02fe12044ef8129074203740f141298a02107454a410f8e5a0ef412c82eb181d036e0ae800d863e003205fc29f088502a632b8a848033162c00c4071815201c405f81a700122a9c06d82bd14863a2437c8d5914d217d44f68bf10325036e03881b5154d02fe03881a701b602fc1e986b51776064a05fc0db00e2069c0048a9d03c2043c4f68541017d043e67b819281b70b1406d4107878e070206dc071153a01c41e08aa70a6218041f9875b0df63c3c0e0407180e202a667f81a680e3002403880a911ae043c4f581e914fe15046d687591ab21f6c76686a90d56036c2d78106821f02a403881a7001207a453f854d1ad62a3c1ad84ea81530794038401980320d0a038c071057a02a2072c1ef040102a603881a700122a6c0548a3501ca355453940e583a6277c29d814318861c1431b84971e222a52054c2b700e3069c072810f00e2002408780a880e3002416280711392286c29d8f2b1d0a179c2808eab14c101c6297853900e2125c09481d913c904a62978128821f043c5f8805e821f0024162810f07161c7410f410f80120b141f082cb03a2383c65883a90c2a15cc000810f0ce6310a0e8c3e1036e0024311822902ce3a7c2428b6903a108a62b9821f800214e40878c430ce23a12087c657145901c62a987050f2e01c44de40e580122a6c52d852f021e277c06e83a10a020392087c009021e28d454d8f2b0bce3aac29c8a95026f125c382410f9536153429c83cf0c023aac09b810e825317d406e8cf30e0e0e843e781288437195c7f141a7843608a454e8187134e069c10f89ed0a8213043ac8c4707ea290c1bd82b31421087e0e981a7843629a400481a713da0374117821f134d069e117821b14d2061c00488db134e3b941bf87590eb60f0411687db0df61cb42be8ac7037a069c28e812f14860e4c35482591ac600b430586090cae194413986c30b1e07d2117c21b04522a72116c0c3018e12143008a4284532b2c0c3421f86fe3e1a10dc64b003900663dc8204800f001c00c4213800e1b82006c00700190816003878a8403001c3c841f5800e1e320f7c0070d8906463ad8ee4803b00740c381d91dbe1ad41628005001215142ad851303223cac2f38f230902079e255852c8323149c4de401d830e00240c889df003a296c15b8a351dfe149c37c401d803a3b8a0f1c2b714b506460048547036e069c51a8f2b0bce12142408eab009e06420d3c547036e180424284811d56034c0c8c41f000a076c391808f1df5061e0c381a6821f14bc2a98c930f321e6c30387cf0dca124c34b80d70bce3c3c087418783c606440c3899903cb14bc02ecdad03ce01720c3c1e3032200240c3867503c9079e3ad85e70df63c3c69841e5879e14e47b5852f0df61c0c3cc87d90aa2140c05a8a94830f026c1e7852f146a14e46dd8503030d078e0c881b5953a06d400441e1856e29a20dac5311a9e290c1e08c35092e18047558aa280bf017c54741918322069e55389a5001214cc0f48ced14fd026e29c809a8323064400481a7092e0b1429c81b51e563a142f381c59d56267a0dac3cf08c628ec0c68312834f14bc29c8553032f06743cc419183220b14521419380be2a420c8c9a70a0a14e47428008830f076451d4137892e2a5207ac5b30819) (ReplayFast.packedGroup 6 0x9040c382c50a5e0a1c3cc87cf0df613ec29b8fa91ade04b431b8319051e3a145718a14851f2b8c48e411f91de3a144b4409b811a03c448f897b023e026c50b828f02fe297a147c97b00be195428282c0823f141429c891f03c23a1450b408d81de0234094811f03c2076e5f8827c811b076c08f804301e224ac77c80091a5a1f7c3e7808d048f3b3c499408d9d8e179c04684210901076e0ed8ecf023e076c77c824683b7010c07885390a9a06dc14784f903b50a3e7428a20823f0a7c02180f1023e0b5c1478ecf12550b5e7678986851f3b3c04d8a20823f06dc2a7828f11e22454499811f030e152c116428f836e153c17682d7051d0bb60db854d0a0a14e42a782e30a5e15443cb87db1a5a08b40c342e39d0a28a216bc98f05a313e432a82c083b708b45394139836e076a075c3911b4e039c075811502710ace27c8cf0815315cc000865501510a7e13a8128853b022c722429981be1232147c225030d0a363e786fb079e3b5c7d48697018604b42f38590808703bc021411f89f6047a00cc5390a6215443cc87cf11fa0f3c18986950ed20062021c0430482091a021c54d036e05fc021411f84b20f2c2988ee711fa1bdc18987970f321e84304865f0bd61d2c37d8769051a047c0df41458a9a06dc0ec8145000a076a123c27500e109062a681b7045b19ac06f822c8437079452541958a0209020c5c573043600020b2c50509f225fa0aecf750a621b8c02e898281bf1844123808f00ae037a078c0f102b9057e27c899f03b2269a078c3c10329025e04b86a6805f3e54078854d0e02057c0b2848f005e124c0c58e8a832b153407884930c0e0fcc0ca875884eb13e4102c2751dcd069e0f2812882bb05740d341e584ea38c20d3c1a7040a07944994205840a069c2988d4f00ba28a213ac7970fb61c52131c4f900bd010e1ec86a306121a9c0098097008637e20d3cf75034d075635b85f6834f07540f28205036e14c41f5891b188e1d6c3b086fb0eae34c471880c3034e017a0eac1d507820fcc3ac87db04c61c5403842638a9a05a41e083f30eb21f6c1f48fa483ab0754102c1290a6e0f0429884f91b7507561e085310a9e0fcc6a7875b0ec21bec3ab8d3103aa061c2318ee683ab030c0db81a6839f14c438c40b7816e04ec01741998a1a3b52032c2cf00c9043e6418de30ad90196166806514ea00b41638e07021e179c158802d0d1e2a0a087c02d15063cf47b6406580ca03be0db80f10a9a091c2498619011e037e20f848080cb0afc16682c7005a040c06f8a371176297454f8a0503d603bc7b88533021e2a7c35b871100ca0bf2087c53313c2266c7148b0f08923d5a077c259078a179c30c86231bc609d4697872f0c12182c3ea80ee81bf0afc16682c7005a314406f89f3056227d412c802d14260fc43ac875b0e961cb43e782f705da35ba06fc02d058e314415f836f07e21d6c39680df148a29ac0f5825905ed03be2f38de30d26320c31d8641093a1e0410240df86de00b41638c5107e2361c3ad40db85f626fa068c00f028d00b6163802c8193190c6c0404781a21814242402d9eea0b3c0168a27008e28dc1de82cd05e627cc2b18a40805b3b3c016868b008e29d462381730eb23d4c53f402d859e011c06d80c9005a2a1c07782d10746043a016c04701b63d042fe82cd072e3dc417982bf0ae62f3c68681eb140600b44fa40c9857e032406d89e114ba096454383c505fd032615f804701b63d0406480db14aa0a844e540c9878a0fbc3ad87690eb235646b28185005a303c4ed82d70191036e0238f8f01b603bc06d80470d163abc0b982bf14cd036e06d837706e6043a06dc04701b6011c4f08259078a0b3450281eb0612030c13980df0e5504ee171813b0f8d043e1668a0481bf1f6c6968efd05de2a6a06dc18504b20c841e2868b1aca3bac3ac875b1ab21d2c3b482d7019205cc4f540c9878a3b3408785d901c2037c06480da82f31ce43a28d06824b0a7c1fa40598a92073c0174047859e01640238a3712e628bc5138f070cae1d641318eb0808f01640238a75131a1a2c14c81b71dda3632023c047024903be15f8a5c808f05e402c828f008e0dc4134404786e204cc02380ef07ce3abc7838a8f0eba3ab40ea8221151a05242838198808f0f1452a8eeb0eb6011c087428f857e0a720bcc05903f60e640bc805903f60e6414782cd04d20bc4501429994ea263453789d5077e1cea147c9930542256a02cc2cf057e016451b8a75024b0b34502899b06ea0e741784059859a3c341e08059024a0a3a02cc2cd073a3c34081828f07820fb43ac829900b226fa14cc3c107da1d6414c80599e161894653805919450a664d882f113a901667c38059031e0aca147c973131a0a647758eaf12b61d644d2816d9ab21f6c0b6428b82660664147828a824b0fc43ac87db1a5a3a840928a7e85330a644c6430393fa0b5450142ff8a8237b2147c28f0de90bf60b98a9a84d30efc13442f1826607ac1788c4a84d304cc20582d504d10bee0f589b084d309a43ad42f7910e17bc13942f38d1605ca074c0e901da00ac01786ba821f1bec08781bc853b264c4c082a3131909a639e86fb037a0bdc17d827104d20a72178cc6b18f90ac61b982b085df193c6f242eb8ae62f3c00042e780c606ba16fc1eb140504e609c81ac81b30f9430a40a5814a)) (q (ReplayFast.packedGroup 6 0x3b32009c019028600c4009805b07a20e4438f83b70085016e00c854f1f0a010e0b9815c8063010c018801303a6016c15e853105ca00640c289410fee047a02dc019028614c4486890507a20e4438f83b700b61e6477380ae808700640a180310026074c02183d107221c7c16e805d0a7601bc742809a815f05cc038409b84ae28c2037c53b0a5e15443cc80190722016e3e7805b1add01762bc81d30a62004c00c81430062010c1e883910e3e0b744db405b8c6e0a32021c53100b614ec0218e8505ca00640c28863023d016e2bc89b880873a1451c403180620fac2a78f85003205cc1314031840a01c40098019039e14d428684a300de087c75a80ae8027006400983910062153c7c2817280633dd4172801900260e4402f83870522153c35b857317a6000427c818519ba068c0d48c6918aa047402d84cd0062332471e8c9d066216dc2cc8210802700646b684f503a60af4021805d00261d9202ec0190a9e1adc65889ab00ba06b40a4853104f501760a1801880870af400c8f7b00320b741f184f503a6153c35b8bd31962050c286851900ba06b429c807d197a052466484410a6215443cb8d59008608ac11b8c9d19c2085c2cb85dc80bb12cc0fb40438aae26ba00cc01905ca0adc0784019808600647ba815f008613d404d8f75003208b42988501132e01744d140438086153c7ba8019045a1adc7c282e50a7614c42a887970fb62ccc078812707c60b746968ae106b219ac0f741279d46204408f899480873dd4021801912ba14bc29c8ea304fa15444a983d10f320b741c1818680331414124828106221e5c29786f70ca2194c327827b029605243cc88fd045a153c34886b71ee63b0417280f11f0a0b8411a83e3024e1bac0da8215042e015c67285df0032337459983110f321f3c29786f71ee611d417280f104aa18dc33782bf0f52338400e830708de368a11ac7cf0df628ac11a8ed704da3b1a140c24908ea0a0401f8248842b0f8c10a81b485030924116854f1eea3e7454e8b330c1d0926124822d04fb14bc29c85510f321bec02182e501e23dcc4dc8e89057e2412124c22d00863dd437189e2846b16bc3e78d6f0c521f3c1e78ec71ade1da43a5858b0bbe0a12119c613050108b617282bd01e1086e11280708427129402b41f78efa12d418d41f58efa12020f7c21d133106fe262827c834f0f2c29881be83173b5c0c1891a830f34244ae414d87a208ca078c275029a03c476782cf00e105360a682251e520ee40098115002905362a481e1102a08b208fc3cf0a760e8413d85511b320182078c11f029a03c47ba853100ba14c41e08e011e7a31740e081218186370a078c11f029a00ec45a85311eea2a741e780f10dee23f409086530ca2182400c412184b214ec2a8827b1d461bdc47e83130f2e194c32886090bd61d2c0fa81210d8505d612c8dde82af152411683b902e50536046811f13be14c41e083f30eb61bec3e78d3101863dd44f68bb10d2d047e7ba854f0a9207bc11640f183b20aca033c5491c8500ee033853101e2293c10d8531011a019c4e0853b0076076428684a314920a9428087c481e314c40f2806714960bcc01d406781e20b3c033852f034e023401d806701e2047c1c883d10d2205340ab84f90a0201c410f8a1882af0f3c0a1853b0a5e15443cb87991ab21f3c684869505ba18dc3b18156829b047c1c883d10d2205d427a84f90a0201c40a6821f124105360a18391188618dc798814d098505d61e6853b0a5e15443cc86fb0f9e34240e0869705a609b439c415d89f201c208fc2cf02ba14e447f8e851886140431b8f25138d03c6033852f00ba00ec078850102ea087c52c40f190fa023401d806701e214ec29781850aa21e6437d83cf04f60e84030c061042606fa078c52f00ba2712033c03b011a03c408f8067059e061c493853b0a623a140f28129143d06260fb82da80cf019c7bd818a82af14ec5f08e8514363c0450a411f939a019c13a89c881e300ec04680f1023e055c0c3c4f90a0229a473d8a6482af019c0ba84f91ef602fc52940518a76356419485570396058c2e1815700a1047e4e684f900ce2722078c0f11eea09d453440f180760234078853b023e073c52f417589f2296a08fc067007503c603389cc807700ec0788a4b007625dc0468475138103c601d89770a0a02344e0853102c9014601b800680770234078803b12a214c47678983023e3a8c13d86f700a225e201dc5051d9e14c40ba853b1f3e15443cb87991ab21f6c37d87cf0076295c43d8ecd0bb238bc77e8ed71f5235bc76380b9029e052c2ef86510ca600dc31e80e482eb14c428283d1139a14e457185510312270a0b2c8fd176e0e820aec2c5136503c6046815d01e1047e0ec824881e327144bd8f7514be065c188409b883a05d4218864500ae1202046c09b005e0234078809b023e291c77c814597e2062a08fc11f07c23be41c882cb1182062a08fc91f0a623dd452f8539023e069c50b411f836e310c742863709ea153406f81450925026e04d8edb011a03c4523897b023e05947ba8a5e82cb25ec298816514b5047e29885051d4608d204dc08d0136047c4bb8ecf149e14bc1208a4b02cb065c143411f8a9e3b3c12081870a6e047c493898309f63a141628a1e823f153c7678241030e14dc1478165058a047a147c54f1d9e) (ReplayFast.packedGroup 6 0x14e402885310aa21e643d086fb0d9e098403f804702e101fe29885390aa21e6437d82610f421b3c4768c4711e501e6048807e80b311d44824047988e011c1f94051856e001a023c3bd12d500be1bc819a802b015c09c8128800f001c0db8015005e3b6c767821a805f005400381b701de089402f4015802a01440034015808e001c0db8015044a00bc4bf4015800e011c04684c5002a3b3c09f8047028a001a00ac0070a9a011c0db8079002a016203cc00702ba011c0d1808c80b300bc4b4859312f5014630d808c808f011c29c80071dee0232027c975026e268a023c04f0206011c00381b7044a09d47678070809f011c00381b71db614c411280b6808f14e4003808d0a9a011c0288059077a3c1c3ac875b0fb61f3c355860700f214bc2e585e7092602d42408485000a013c0764079800e0234783875b0df614e42988d4f1f5e041c24b80c31b8612144d1860512dd0166023810300a2001c0db806f133a01640ce87990aaa07644cb406f8a9a06dc0bf8f4505d2025a028c047020606d2023c007011a06dc006804700a209d40ac8607039a0166112899880a3001c046800d008e06dc479813b0bf208940a04047801a14e4003808d008e0ef402881590c0e0dcc1c94051800e023429888fb02fe0c2447680c304b205f40b1404791e6267413a80591331005630080df1d560804722800501d9003609c81b4800f001c00680f1002a09d4023401595de0052023c03b13a50056003800d027214c40f2803b12b1001e00680f1000e0054297866d0a7600ec12d819d0f3215442818118802b04e4078803b04ea206c066898a800f00340788007007e09d4023825b002a2a02023c2750a763b3c2fe804700b228d4755806e800f09d409c8007134e005673d8225000a06e400a400784ea04e40818ecf008e01644b8898b000e266201dc22503720ee400ac0e90029003601d81b501e20034297805107d614e40b28187025200740ec817b00f2321474489b480f314e437c87db0d56181c03c417b82f604dc4ab418785a200320b2c5390a5e23a448082610df61e640ec85510a06241a028c00d0a5e06d4078803b0a720144168812900be059427a84a303b20a943ad87991b5a154c24b89dc80a323a448084af120900360da80f1007614e40068ecf04be2572006c03b036a03c40288539053e003402f818702cb3a140e789b8801b014429881651a9e00320b2c9550c36273a028c531121a23a44808ecf1d62241201dc165036a065401d805100e204a411280791666185c791403b807614ec77b8982832b07040b2853b0bea1c343f186ab0c0e06540388079844a305413f81bb00f204020cac195038314c40da80f102ca07040ec853b0c6a06743e240518a62067402841c18a6223ec499866d04c2099403841b5853e015a028c53b00a1059629d816504ea04a402b8ecf036a03d401d8ef712f506d601d8ef711dd059614f82751d9e14ec02f8ead02ca17d438687e30d56181c0d6cf45182906a602b89970a0205c20b2c0570a6218d40b241a39d5e247a0cac5f50e1a1f8c6964187802e09320bdc057129d05c602b8e8512d904660ec8a7880330064478408f811e04620b0c25917b5057e5b4825c818331c43ac4067813a045406040598d160c24033805881e703cc2cd415d9dba06fa09fc97f03da260a09dc3c70f3205c43d04139858e015a08ec1eb0239007e1c3801e81db153409c406781da019a093c03b149903c617280f0824310746eb8107025a030c0908f110b3a121a066cd3b0199048628c8f1108e6129432640578a62048402b81e5024d015e7678056824f055c0384121859e015a08fc1eb06ee343a019c377006503861e281eb01c104761bb823a8233305402f40e78b36017a070c35d05f10306060813f0231032e2868d82818b058409d40518fbe1c1c3cc80510aa1015e02b8275018902de0f28008801b03d41e08531186a0fcc24b875b016e26ea003c53b078214c470085c107e6003400340c582ae017a05bc6fb016d016e757805e80af015c29c853102ae016c03781d91d5a079454e406f8a620acc2a887970f321f6c37d819d0306030c1848d2d1539015e15f811d00de029c20e85191b863aac0fc84790196015c25280c480df055c1e08531030a047c79e8e011a62030c1848485059a179c070806f001a1724521406f8782004c512806f150103861e08f3d0a7613dc07380e1001a0dbc4f840e18782004c53e806f01c1047e0ab853b007609d4530837303290476017811f02ae14e413a811d13c9047e053841d0a320a5c2e0812d1d56084c239411d8a02073a018cd5903be00c2073c3c10f4e132c09240078eb21d6c09a81311ab21bec2ab81cb1a621da400340e19452076451140c58a3211cc2178062816f0484698405594e208fc539405183fe1762006c051078214c429d8c471e7a1d642e081c11ab21f6c0ef8135026203142ab81cb0d52132c070800d1c9d014615183c1032601443ac402f80aa00bc0db822500e23b3c02f40a583a6023202ac4c503b500ae74f81fd02ce029407380b702763df40158063013a0152057cc751aa2064a04dcea100bd004e17280f1057e004a037c52f0a7609bc2dc805d9ab2072c0ef806080270ae4009405b83ca28d2028c53101ea01440ee817a808701842ec40139eea004a018c5d9000e)))) (q (q (ReplayFast.packedGroup 6 0x3a8474e80ab013205a477c81b102560e5c04f808a815703f407b816905cd026604c81691d3a02ac0d740999d3a020409e8f950cc203dc0458099013e3be41728007006202ec10b81dd03de3d8c2ea875f0e5208e41038209041607da0ccc35b077a064c6488cab0eb20a546384191841e0642094c721019904763c4871681c337ac1cf8d6480470af401140918796373413c4023859e07bc16281ed059604a41e580c7012207940188127026606f437e8ecf0e7e008c0f0409183de00c40f782c503da031c1658129024e07ac1bb8f6f071607640488ecf03c1024616a837703da07ac1e581ef0a6618fc07082290e82179c3948eab023a0242023c1331b26011a0c4c1ef025207940418031024e04cc1ba80d998962f046228d5a81633d640188126809b2fc40ec404785aa04cc7ad40238c7e008a009c2b903c9001e009800704260d9c01881f6800f004c108800701e20dcc0188176800f004c1ac804d008e001c1b980b1058605fa058c3c1018e311c3ac875b0fb61bec69681bd00be04b40cc404d802600c41be80f506b22fc40cd804d027e311c3ac87db03a234b42a48008809b0f5c0c4401383ba004c018804c803f0b7400f80d88027004c116821280270ae4108819703ba00c40b2801301620844119cbf1032d02c607481dd03463b8c383870d0f9e1f8c6bf818b1b02032469686470162017a009c0e903ba04dc0638259002605f4383853303163d1474f8ee3034508461bf837902ca0844116c03103b908460c282cd0421010e3ef87e319e61bec386804284570dac0e2421f81d208240e2421d8262046c08c823d020d001e00382b08437001c18140db800e036a016c0070059056e003815a8177001c05d4217800e1eb210ac0070f65063e003818e8427001c7a041fb800e07ea108c0071e1908160038f3e8403001c45241ff800e256a0fec00712e507e6003880083ef001c49c41ef800e24920f6c007143907a600389ca83cb001c4c041e1800e29aa0efc00711010776003893e83b7001c25041d9800e29520e7c00714dd07360038a8c838b001c54341c1800e2a4a0dfc007154106e60038a9a836b001c55341ad800e279a0d4c00713b5069e00389d48347001c4f0419b800e242a0cbc0071335065600388ba8317001c54f4187800e2a5a0bfc007144d05ee003893082ef001c4c64171800e29fa0b2c00714e9058e0038a8282bb001c40f4159800e264a0a2c0071351050600389a0827f001c48c413b800e28ba09cc007148904de0038a36826b001c4b24131800e283a097c00713f904a600389f48247001c4f9411b800e26c208cc0071405041e0038a04820b001c50940f5800e244a079c007141503c600388f881df001c4a640ed800e299a074c00714b902f600389ee816f001c55240b5800e2332052c0071289025e0038a7a8123001c531407f800e28f203cc3cb04ed01560038a9f00fe01542848a9c80ab001c03c89e300aa267454f8c6f14be195469687e10e023b743a381491512094c1668a0680f301e423a899c811b0de4145407f800e372454f4079800e33fc54f4055800e015454f4075800e0baa034c00714fe27547068a6e80cb33fc02bc00700c901562a384e080a3001c51b8eef14e9013e0038f66809b001c1588a7506ee2812023c00712620dcc49f403f9e761a52018c00703d100761b08410802b001c00a4019800e2f3a00ac2df145d004e3968282801b37c403a4007800e01440094007800e003415d800d000e006400a801d023609d43718a72803b001c00a800d04ea006409c898713160f04562812313090066003800d002a04e413a80f313a6262c01f8a72801b001c0e980190a7200c409b804d008e0fac006804f003a005400380550466274202ac01900623a2437d804d008e0fac006804f02ee0072018c04d00620064028801503b2288c0cb86e6809f14e401880190a62014400a866d09f63a140274031809a006429c8051001a00544b581371e5606344c44019809a0f3c34885310a72014402383eb001a005400382910032245402a801d03b224b4281855106261e5c3cc85e70df6062c0d380c3006e04b40978ae3090e00c4494842102ca01e474c4055802a013400680190a62001c33681d302c9013629c8051008e003400a804d00aa3b3c28282e280ab3b3c4c7404d808e00541234047801a005429c8051008e013402b8015000e28847428e89026e074c27d86f900aa273a02bc0f50b26013e05289b4809b261c2c9896a808f003400a80190dc624aa00ac015057e001a00ac015008e01a429c850509f214040948071009a076431f8635188625ba026c8fb002e013a00ac015057a001a00ac057002a04e404681050099015e00a8047027214147568501132d0056023808d00ae00541de8539020a0e4c30381bf025206b402f4057811a14e4023805700fd02360468139008e17f401d81c4811b01a4023808d09f2017c7508ead0c6a03d4126408d8a7201fe27c81290a0a3ab40d488f280d3011c00ac4f90029011e0238007057614c429c85510f321bec1308069008e3a8c09c8991020a0872034c047000e0aec0038291008e040c29c8531078e15443cb87990df6041c6eb8135026200c413087a10d9e04e40348275158a266405e821c80d33c1c4aa405780ae07842b980690029011e00382bd001a) (q (ReplayFast.packedGroup 6 0x241c07880cd01de0fac1fa87590fb631d407040bf81e202fc06640f1806e24b407783d701ca251c1e182dd070e3d82077c03711ea03bc01b80e5128e064405c40ef806e03944a383c307d6071c02f403781ca02e473e803701de0b3450440ef806e19541668e4d141903962fd80b98172029407280c7017615940a08eaf02ae06fa072c0b9017601fc07280b707b63abc0df86a71d02078a072c0b90fca02ea05cc2c700fe00b405b84b7188d014e2a08d590fb617643548d2d00a501761078d2d00bd00de1be83eb056a017c55188c701de27941e183f10eb21f6c71785411ab2072c3d3875b0f9e1bec7d485331d8e35bc3f28ed70b1618e401b812500ba053c0a580b90ca6177c07240ef9dba02c2076ccf7016103360e68e7d016315cc00086551515026e3338b72809b04ac02681e903be04a2026c1ef0c7e0f2405881e50a66026c77c80ed007e013204dc7e501d101be018802680d306c400e404381ba008a00ec0270062010c0d381a9005e0f1c6bf87e50f9a068c00e80228087009c01880430402073c094802e808f143425181730a5612fa021c2ab004e00bc06e80d70062362c6bf81270b3601a2013c1f9008e066c013804303ed009e01384c500de013c023819b03f2026c0bd80cd01de03c409f83d502f61c2c07d80f481e30b14037402780de013c023819b001205340bd872101de0f5435086370336047c23a80f107160b2c1628027027d053608f807b0eca03ba08fce0d03ed026e037804f029901be023806f0335013e023819b009e01be00381dd078201bc6b2800880df0774003816d07e1013e023819b009e05ec0fc86b1025203ba027c04f03ee011c0cd86b100f603ba027c04703360c840fc8043805e14cc1e782151d8232040218d20808f013c00f81dd0782001c0238e510caa026a027c01f03ba0f04003806e804f099c0bd80f506ee34e408f401f803e05ec01387df0f9e35fc76780ee803f0af40f780270fc21d1c00f835907220e0c1c780f103ee03d41048f9102d1007e01387df0f9e007c1e883e108021ac416580ef02b614cc1e782270d29007e1e883e1009e1004027801e804f34b40b4401f857a0b2c31180f502b63a8400f800901e20e0401385d51d5602920adc0f503de07dc10a800b0f2609042b9404f808e04b41c1838f0616085402786a90a660f3c3ef86fb0f9e070c76383ff01ea07dc15e82c503de002c09f820904e233f204cc03103ba07dc078836507860264437819a813300c40fb81dd01e20d941e186911f0601d61208070805f00bc027809900ea004e0188ecf032e05640bb835b05aa0ef42fe810307da1d643ad839919521ce40ad81fd018e0a8c13580131edd056e7678197077a0b0c15b801d031105461e383c102c90386045805e818309cc638872a80eb0264345817300e9026602781030132030406cc15b02c503060c580c1017a06dc75782250369030615081c081330b2c02780c1009e026416281c102c6195c16a810502720f1406c81e104b205e206cc2bd013304140e0818b013204e40608163077a0d343ac818b077a007415b81e08183040c0ad409984ce04140e0836b0206056c0b1839703d6031c7b7404f809e0264077802f028a062c0e080c103160f047ca81b5059a08146b240c1817e02f204cc04f059e03ba027cecf005a07dc0ee8007042a0f0405f804f0335024e6b2805e805f054404980e1005a00bc0cd802d03ba0f040fb836500df077410a804f9ca2011e29e8168805f013c070802d012605440188099005e01bc0d3402f808e00bc0ec813a805f011c0c9875d04420dc401685650266030c2fe8f35005e0742023c031038a04dc0b282d5078a031c099804700a20ae40b580e881330614018802d013207140b2835f02660b0c1ca80d9020d0266018820b030a00c4016837105860adc1ca8f4f0312081c67d861f00ea066412081a8809f03840498151009e06140188399006200b416182b70312082c03a82410352026408d404f81c200b40498151030a00c40fd8399037a06140fd8031073207440428bc101660ae41218c91042204dc0bf813b03da013c1f68293018108460188211038a059407482d5079604cc0b5421180620764105c1b1034d0766063856483a3061c05d81cd04d201fa0dec1bd1782042465141bd81ae00b40de830117ad06f621c82230bb6092c1218ca718fa32442c485ad0bae1ebc6cf85b1083a327a0d8c24100e903860498151017a07040c58365048203840da409382a23b3c04980bc82d7031c12c82ac812707040b58163058a04e415e81e11f161d140498241036905ae167815a82d30904004415182d23b3c0e0815101de00c40de4151805a0b2408281c102a20af40f08dc10cae05aa0b4c1b1005a05a20dec73502c506c676081b1038a06140fb8031039e0dc45aa41b1836206f476081c503ee00c40e78075081605b60b68758837b00b435b81b18d6205a676081c082570b9402b40fd8722015a06cc08301b101961c3806481ef15ac21e40e781ce0de41bb813481cf04bc1c0817680b70ae4018805b0316051415b813902c60dc4082839d010607ac5e0869b18f9016e0c581030062058c02d80bd000e3e1c75780d701cd016e1f1818b1d36016a055c0970c7e02da04cc22f1e99022e286808b0a961382045ce9d01ee03f40318e9b075e) (ReplayFast.packedGroup 6 0x146a019c0410596019409a805305960b1409180c7008200f40198533004609640c6809080cb019402082e5058a0b2c16781eb03fa020c033801b1c3a2f4a033c2c5008207f40418133176a0b1416582cf00cd019601e804107920b9401182c505960b3c7be8c8300ca2ef4033c3011b8602ca02bc0c700ad0196085806500ae048a032c08303fa015e6198f491dfd014e0998134808f021c01f813480830b3c0378041002e05da020c03d00460b1416582cf00de04bc0bf8eff04b21be46ac87331dc6069c1f0854d17e2358415381ce807b3b3c16780d9058a3b3c09c83c5059604140f580230082031c61987311a9a1cac6ac802f0306147478b803c808304e40828023028a031c1e58017026607ac0b08078806b0b341678057005a0b1c01a81170b42011c0a1803b019e019c09e80c500820062023c117022a0b3c01681030d6e33546188c0d090a18846708053031e32f4664841d08423eda01ac2cf005a1adc0818cd517a600d40528061010a32f46708465199100d620e80b5197a1dfc01a8d9f016101061028107040a08aa01dc00303563722001c03b17e200ec1c3838b0082029c05080470346019402f80270caa000407b820319e6035c06e800301d20adc0284065833e19fa023c03b070e0e2c02080a706b2067c0a8867f0125010601d838700820694023404180760e2c020805f070e06ac0458065020e015432a8cd70002020607b85bc80cb05441ac8d648083019401dc069004e03f40348027058e01a401382bf00d2009c04a809d014e00ec0cf81a506b2020405b81c5026e03a410f805504721c9c399817501ae010479981a28083045c02040b786b20f0401784b707e101a60818068807706ac0cf80b7072e0d6408382170e0200ec08281a5043a128c6b98244816f01a401681050a660e44097863f058a048c08c83f90f9a1f6c05b8c81023502de77c8c75026102d621c81da816310e420a400d88ae0032055c4590019021e043800c814b114c006409788a20032045c4fd00190226226800c810b111c006407f888a003203dc43b0019018622f800c80bb116c00640558baa0032029c45101c5013e02a8940809b0b940904043879e018200dc01b01a100fe042800c807b2fc405e403b805a01ba01bc04d03c1005e00b8031007600c401e817f006e069c120817105363daa01ec031006e069c77f86f90fb609046968170806f005c01b80230a8200c478b87070df63b5c77f80c3074a05fa01bc017006200ea00bc03102a200f40d3803f020605940038f3702e2005c0068037056e05fa01fc1030062059400381271f5a0fc201ec031020605940348eed1d4205c201bc0310796031c0428103034e00dc003816507e23cdc3af81710dca043406b80dd0b36049a01bc031006e00ee7678162806f00c40d38085018e010c6a54033801a02141338031030a040c0998033176a35c45d6403382be2fcc69b8e3e80131954004401980320752015c0890019007e0bf8eaf026d007626b852109a9003601b801d030e372401b801d001a29c40c3801f041a2a6200fc01d006e007c51981870a122a54015893b05363bfa00fc01d006e061c2848a951a5a007401b81871a362a640ce87de801b00dc00e8187001a13d428b8509132e2a5429e8655011a05240aa8153019a2b4c4ee400d803a00dc0068a991ca6061a006c63f003a00dc01d8a990d16061c00f81b70a8e0034251852c801b007401b8a95003e00f44cb84ff0caa14f4019800d14e100f601b801d01da061a019c01d006e00ec54c864919b2007401b803b15322a5432a853d030e007c2a384f50a2e265c05881f300020f946db814909ce0d2c1a4808d14e219246628cad19320e043e5401f803a00dc0c389dd0066145c284801f132d00ee01b801d030e00ec73e8a94807737bc6b7402b807600ac058403b806e007473e81868057007401b81870056265c28b8033806e00746e481868057007401b8edd13ba00ec00fc4751529007600e8e090d6a007600f801d0282025c7ac8ecf016d007e167806e803b33fc00e802b059e029403780bb018e007c05b8eff0dfe1bf4397873f015600cc16580f2803f1a441ea8bbb005d007600f801d0d6600b4034401d803e1ad401e82cf003900f600f86b5005e14cc1e782c5019a3be40df803f0c6e02ac1c882cb0c4607d4798402b858a01fa00fc38b07ba1ad4162807f0796007c75081ad005602dc016804f007a008a015c0b500f604a404b401f8d6a06fc35a82c500fe0f2c1c583dd003e02dc016804f004600f45f881ac803f014c0d68167003e03ac037401f8d220b1403f80ab188600ac00f405380f61c8404b40378c9603940458a6500ba35ec1f987590fb600dc77e81d313d100de072808b14ca02e401b83eb00ba35ec1f987590fb634b402f8657019a03fc02989e8811700dc1f580e5128e01746bd83f30eb21f6c696805f1ab23b8c4f4808b0cae3a84066408b81ca00dc1f5894700ba28fc6bd83f30eb21f6c696805f1ab23b8c4f4808b13460dfc728851d1a9d017605f80e500ba034c4f4854107820382069c1b7000a02e430083c107e61d643ad87db0df6121421280c301a634c428e86ab0c0e129c14e405d87860fcc01b80b907d61d643ad87db00b903863bc82b714c902fe05f803701ca1f944a340bf81e203341b38037017e))) (q (q (ReplayFast.packedGroup 6 0x8600f803500723a8403883e51b6e052401b802309ea002c08e8d2c803b00bc01a803900060b2c027801911f60f041bf8026802f00d41908039005e00940384003803e000c01b401193c6054c00e8ee08017002c01a84230032007c247806d1f7a0124008400b8016108c00b401b8a660f3c29f86550e4234b467987df0fc61bec3b4870d0086072200cc0210059002e312800a802f005c022808500c2330a00bccbf00663332008c011002d003e039800f002f0974241400d809202b2004c2dd0f8601f47d14003806a0084003800d002e000c0008009007e021c32a89628007005c0018021001a00d40598007010200a40308056802f007c010800d006a02cc0018bc3002e2f2c04b8028802f189400b4005955a2f0c0108007001a2f1c01e8097179603e4018806501bd000e006800b000a12ac01080350166001c06a8019003600ac5568002805700ac01d808705520eec4af403b91d60ad4479402b805600fc01d4045979601fc5e240418caa266201ec05b00f602945e2400f80e6003a01dceed1221000e2128002807317ec00140378ab2000a018cefb000500be73e8002805b372400140239bfa000a010c5170005007e2a2800280371abc00140198d6a000a00bc55d0005004e32a8076801f000c0028dc9001e120c00881111d163bea008c003090604446d9400f8006003c08a8db2801f000c2a2807300d6079a006c5150005002e7048002800f1424001c0370016040c0018031002600f4003839d001e004400b800d15660b0c6b8400d800600c40078013001a040c01e8007073a00440a382b90041005e0018007006209441ce4011989e006c08181090216306c5f982c31bf1003e0018031000e0e74009803d02060034008800f0032007c0518c4f176a042400b8c1a803f000c009800d0062001c1ce8019007a00fc00dc25117690066022804b001e00440818ab3002f0ae408040078006004c01e8103000e312c00b804b008a2ff45e0810b1945005e0018031020600340038013007a312c00d81511bfe318400b867f00be054c0e381a2802f040c01f8676801b000c0188103000e005c01783990d22090400c4003806201a40818003000e0e3403786250c46329c6518eab00c2017403f800d17823294650809f06aa3a5c0d083528007040c0038003003e008c09787e5005e041400b80c91b02046c3238f871d5e035c0474023803e008c00b864b005d008e00f800302a2040c003802307da1a442ff8d810eba00bc31b86cb1d560034020805e8047040c003874300460e5a00fc0030206001c0838165003e00bc1cb86910a6635fc3eb8d4d009a021c01c401f82ca065400b81a30252062c2ff8d810c6e3aac00680550372022c029400380760e5c0018017003e0654083816500a2068c7be8129177a062c7568086803f040c01d839702a2001c1f6875b0df6011c0318139003e17f402f8eab0059018e081803b072e054400383ed0eb61bec0018079025a032c04940479dfe018a01dc0470075018e3f2817e808f040c003809b02a22c5c33580928077040c00380511efa31f201cc10717820adc789821f1921004e00a803903fe005c009802f02b2040c0cb809902ee02bc03a4039807205140ae8031025205da01cc54102063b3c7ba8007032e00e40f28ead05720e74023402d9cfa0036016800d007600d400a80070e8500b6006803b005a00540038b1706450036286808302de001425182310a9206bc03181bb09620032041c16f094608c40d9838b0d6e0c8c0d781bb00c501be0038cb080770e3401d40279aca01c200ec24f0039005e00a806f006a009c1f280171d42017c29e84ff0caa340c046406f846600d40378ea100be2fc4757817680ef14f46a986a880cf15cc0048000808f009c05980471781019626e8e8e80b72f0c0428cb280af029465c4035806a151470486230c3e1214089849280a719546968c790d0500ce0448bc6805300cc5e3400d997a33740068bd28047008c02983c107e6192c3ac805b1ab23b8c0144053878202f40ce8e4a8083022c02a8688807b04cc00b4037806a009a019cccd015632d2014c037024d008e163806e802b00541678acb004d0056565800b85960b1402082e5002a00a40118f7d0716002c3ca402380820b9416282cb1efa0b2c1628023007a01040058015057a0b3c1728033043201dc5b48e95021d00ce0198289027500ce1e48056802b002c014803d00820f2401182c50596048c12c801517e2046406380c0802b0b2c01e8029058a048c08d802301ba0964005804107920af4167863f002a0e2c029401585ca046410d83610e99002e014804105ca008c16282cb0016048c01980db00ca0e2c00a821b181e1f7c6904065859600f400582c50246010401980db0046037412c82bd059e014e0918533018e05f416c403380460b2c162800b02460964014803d00820f245f880150a66031c63886f90f9a070c17a83f8801700a4020803d00463b3c16282bd05960b3c0198ef900e2014c5f8863f05ca0ddc005801504121964699862f0f25014e299802307160abc00a403385960b1402080db007a0f240118ee30e0e1bec3e787828053010417282c505960b3c01983ff0c4a188c7be8f2300a600a46b8848480a70b94073813503fa07ac75580551a0900a60738eab01660014014818109b6) (ReplayFast.packedGroup 3 0x1c0018004801b00d400f80150072007400980250032009c01b8023000e13d401f807100162ed432a8011189a00340074027803e007401b8023000e12d4002c03f0009009600f8037006a007c7ac8039000e01c4011800b003a00fc00980150012195423a8001004a273c0f884e70041009600f80070046000c0024009803e00dc00380a88007007c16e8003070a008c01b8007001610a41d380090041004e0178035007201c41e08012800b002c0108019001e0012010c01f163e0a6200ec01f006a007401b800700cd007600f80350042006400182cb003a00e401b800700e200940eb801b11d1009601a805911e5)) (q (ReplayFast.packedGroup 1 0x5400b80390032000c4c88023133a00dc00380710016010400d80210002255427381f08007007c01c8013002a00740048025001a04cc53b80370046) (ReplayFast.packedGroup 0 0xf80350026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24969 : (runProg 6 (evenMask 217) (s24969,get4 s24969 0) p24969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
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
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h14 h16 h31 h60 h63 h64 h80 h88 h102 h103 h106 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u120 (R u103 (R u102 Z2059 102) 103) 120)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s24969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4029,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,Z5357,Z932,Z932⟩,⟨(R Z1655 u80 80),(R (R Z6937 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u120 (R u102 Z2776 102) 120)⟩,⟨⟨Z141,Z4401,Z141,Z141⟩,⟨(R u88 Z1125 88),Z5641,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R Z7402 u16 16) u80 80),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,(R u60 Z3072 60)⟩,⟨⟨Z347,Z4771,Z347,Z347⟩,⟨Z1336,Z6244,Z1336,Z1336⟩,⟨(R u60 Z2259 60),Z7513,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3456⟩,⟨⟨Z563,Z4974,Z563,Z563⟩,⟨(R u60 Z1433 60),Z6564,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u113 Z2521 113),Z3691⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4103,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z988,Z5432,Z988,Z988⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z7071 u16 16) u80 80),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨Z182,Z4490,Z182,Z182⟩,⟨(R u88 Z1175 88),Z5774,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R Z2056 u38 38) u56 56),(R (R Z7435 u16 16) u80 80),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u1 Z420 1),Z4816,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1360,(R (R Z6316 u16 16) u80 80),Z1360,Z1360⟩,⟨(R u45 Z2302 45),Z7546,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3503⟩,⟨⟨Z600,Z5016,Z600,Z600⟩,⟨(R u29 Z1470 29),Z6648,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2556 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4232,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1020 88),Z5494,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1822,Z7093,Z1822,Z1822⟩,Z2964⟩,⟨⟨(R Z244 u101 101),Z4536,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u88 Z1238 88),Z6004,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z7454 u16 16) u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3321⟩,⟨⟨(R u106 Z500 106),Z4857,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1392,Z6388,Z1392,Z1392⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7735,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3568⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5222,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z6782 u16 16) u80 80),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2605 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4322,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z5545,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R (R Z7296 u16 16) u80 80),Z1838,Z1838⟩,Z3041⟩,⟨⟨Z317,Z4688,Z317,Z317⟩,⟨(R u93 Z1287 93),Z6128,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2223,Z2223⟩,Z3392⟩,⟨⟨Z541,Z4942,Z541,Z541⟩,⟨(R u60 Z1417 60),Z6496,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 Z2490 49),Z3618⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5263,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z6833,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2708 113),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4055,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,Z5376,Z941,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6943 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z2802 63)⟩,⟨⟨Z161,Z4414,Z161,Z161⟩,⟨(R u88 Z1134 88),Z5661,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z7407 u16 16) u80 80),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z360,Z4778,Z360,Z360⟩,⟨Z1346,Z6272,Z1346,Z1346⟩,⟨(R u106 Z2269 106),Z7518,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3463⟩,⟨⟨Z568,Z4981,Z568,Z568⟩,⟨Z1444,Z6580,Z1444,Z1444⟩,(R u49 Z2526 49),Z3722⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4194,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z993,Z5441,Z993,Z993⟩,⟨Z1789,(R (R Z7076 u16 16) u80 80),Z1789,Z1789⟩,(R u49 Z2895 49)⟩,⟨⟨Z187,Z4495,Z187,Z187⟩,⟨(R u88 Z1181 88),Z5964,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z2122 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4826,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R (R Z6330 u16 16) u80 80),Z1370,Z1370⟩,⟨(R u109 Z2321 109),Z7550,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3512⟩,⟨⟨Z607,Z5049,Z607,Z607⟩,⟨(R u93 Z1485 93),Z6704,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2576 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4254,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1026 88),Z5511,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1826,(R (R Z7188 u16 16) u80 80),Z1826,Z1826⟩,(R u106 Z2991 106)⟩,⟨⟨(R u14 Z264 14),Z4567,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u88 Z1244 88),Z6024,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2198,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2198,Z2198⟩,Z3328⟩,⟨⟨Z512,Z4889,Z512,Z512⟩,⟨Z1396,(R Z6400 u64 64),Z1396,Z1396⟩,(R u109 (R u103 Z2419 103) 109),Z3578⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z5229,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u29 Z1507 29),(R (R Z6786 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2615 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4328,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1101,Z5575,Z1101,Z1101⟩,⟨Z1852,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1852,Z1852⟩,(R Z3049 u124 124)⟩,⟨⟨(R u103 Z330 103),Z4734,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1310,Z6180,Z1310,Z1310⟩,⟨Z2236,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2236,Z2236⟩,Z3413⟩,⟨⟨Z545,Z4952,Z545,Z545⟩,⟨Z1421,Z6510,Z1421,Z1421⟩,(R u113 Z2507 113),Z3633⟩,⟨⟨Z883,Z5275,Z883,Z883⟩,⟨(R Z1604 u127 127),(R Z6848 u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2743,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4073,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,Z5406,Z962,Z962⟩,⟨Z1712,Z6948,Z1712,Z1712⟩,(R u120 (R u103 Z2819 103) 120)⟩,⟨⟨Z166,Z4447,Z166,Z166⟩,⟨Z1148,Z5696,Z1148,Z1148⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R Z7412 u16 16) u80 80),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,Z3158⟩,⟨⟨Z380,Z4788,Z380,Z380⟩,⟨Z1352,(R (R Z6296 u16 16) u80 80),Z1352,Z1352⟩,⟨Z2275,Z7522,Z2275,Z2275⟩,Z3488⟩,⟨⟨Z579,Z4991,Z579,Z579⟩,⟨Z1451,Z6596,Z1451,Z1451⟩,(R u49 Z2530 49),Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4204,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,Z5452,Z1003,Z1003⟩,⟨Z1799,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1799,Z1799⟩,(R u113 Z2927 113)⟩,⟨⟨Z191,Z4515,Z191,Z191⟩,⟨Z1200,Z5976,Z1200,Z1200⟩,⟨(R u106 Z2171 106),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u14 Z465 14),Z4833,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1380,(R (R Z6344 u16 16) u80 80),Z1380,Z1380⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7582,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3533⟩,⟨⟨(R Z614 u80 80),Z5203,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1490 93),Z6735,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2587 49),Z3795⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4270,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1032 88),Z5521,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1830,(R (R Z7195 u16 16) u80 80),Z1830,Z1830⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u102 Z289 102),Z4582,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u88 Z1248 88),Z6050,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2211,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2211,Z2211⟩,Z3341⟩,⟨⟨Z518,Z4923,Z518,Z518⟩,⟨Z1409,Z6416,Z1409,Z1409⟩,(R (R Z2458 u16 16) u64 64),Z3594⟩,⟨⟨(R Z773 u80 80),Z5237,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2628,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4350,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,Z5598,Z1114,Z1114⟩,⟨Z1859,Z7311,Z1859,Z1859⟩,(R u60 Z3055 60)⟩,⟨⟨(R u103 Z335 103),Z4738,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1322,(R Z6204 u104 104),Z1322,Z1322⟩,⟨Z2240,Z7490,Z2240,Z2240⟩,Z3425⟩,⟨⟨Z550,Z4960,Z550,Z550⟩,⟨Z1425,Z6528,Z1425,Z1425⟩,(R u113 Z2511 113),Z3642⟩,⟨⟨Z906,Z5317,Z906,Z906⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z6888,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,(R (R Z2758 u38 38) u56 56),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4084,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z983,Z5421,Z983,Z983⟩,⟨(R Z1736 u42 42),Z6953,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u120 (R u88 Z2870 88) 120)⟩,⟨⟨Z176,Z4462,Z176,Z176⟩,⟨Z1167,Z5715,Z1167,Z1167⟩,⟨(R (R (R Z2051 u38 38) u39 39) u56 56),(R (R Z7420 u16 16) u80 80),(R (R (R Z2051 u38 38) u39 39) u56 56),(R (R (R Z2051 u38 38) u39 39) u56 56)⟩,(R Z3183 u61 61)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4808,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1356,(R (R Z6308 u16 16) u80 80),Z1356,Z1356⟩,⟨(R u106 Z2283 106),Z7533,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3496⟩,⟨⟨(R Z588 u16 16),Z5006,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1462 u124 124),(R Z6620 u104 104),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2551 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4213,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1014 u24 24),Z5462,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1818,Z7086,Z1818,Z1818⟩,(R u60 Z2947 60)⟩,⟨⟨(R u1 Z195 1),Z4531,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5988,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u106 Z2182 106),(R (R Z7447 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3317⟩,⟨⟨Z488,Z4844,Z488,Z488⟩,⟨Z1388,Z6360,Z1388,Z1388⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7731 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3559⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5211,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z6766,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2591 49),Z3813⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4295,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z5532,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z7206,Z1834,Z1834⟩,(R u60 Z3009 60)⟩,⟨⟨Z302,Z4675,Z302,Z302⟩,⟨(R u29 Z1267 29),Z6096,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2215,(R (R Z7471 u16 16) u80 80),Z2215,Z2215⟩,Z3359⟩,⟨⟨Z531,Z4931,Z531,Z531⟩,⟨Z1413,Z6436,Z1413,Z1413⟩,(R (R (R Z2483 u80 80) u104 104) u110 110),Z3614⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5247,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),Z6800,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u120 Z2660 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4370,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1119 u24 24),Z5611,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1866 u104 104),Z7323,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u103 Z342 103),Z4746,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1329,Z6220,Z1329,Z1329⟩,⟨(R u60 Z2248 60),Z7495,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3451⟩,⟨⟨Z559,Z4967,Z559,Z559⟩,⟨(R u60 Z1429 60),Z6544,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2516 113),Z3649⟩,⟨⟨Z924,Z5342,Z924,Z924⟩,⟨(R u88 Z1641 88),(R (R Z6932 u16 16) u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u120 (R u102 Z2772 102) 120),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4030,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z933,Z5358,Z933,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u102 Z2777 102)⟩,⟨⟨Z158,Z4402,Z158,Z158⟩,⟨Z1128,Z5645,Z1128,Z1128⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z353,Z4772,Z353,Z353⟩,⟨Z1342,Z6252,Z1342,Z1342⟩,⟨Z2260,Z7515,Z2260,Z2260⟩,Z3458⟩,⟨⟨Z564,Z4977,Z564,Z564⟩,⟨Z1440,(R Z6568 u64 64),Z1440,Z1440⟩,(R u49 Z2523 49),Z3716⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4114,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,Z5433,Z989,Z989⟩,⟨Z1765,(R (R Z7073 u16 16) u80 80),Z1765,Z1765⟩,(R u120 (R u88 Z2881 88) 120)⟩,⟨⟨Z183,Z4491,Z183,Z183⟩,⟨(R u88 Z1177 88),Z5777,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u65 Z434 65),Z4820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1362,Z1362⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7547,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3505⟩,⟨⟨Z601,Z5019,Z601,Z601⟩,⟨(R u29 Z1477 29),Z6664,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2557 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4235,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1021 88),Z5497,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1823,Z7096,Z1823,Z1823⟩,(R u106 Z2978 106)⟩,⟨⟨Z247,Z4546,Z247,Z247⟩,⟨(R u120 (R u88 Z1240 88) 120),Z6006,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z7455 u16 16) u80 80),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3323⟩,⟨⟨(R u106 Z501 106),Z4862,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1393,Z6392,Z1393,Z1393⟩,⟨(R u109 Z2409 109),(R Z7741 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3572⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5223,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1504 29),(R (R Z6783 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2612 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4325,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z5546,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1846,(R (R Z7298 u16 16) u80 80),Z1846,Z1846⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z322 u39 39),Z4702,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1292 93),Z6136,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2224,(R (R Z7481 u16 16) u80 80),Z2224,Z2224⟩,Z3393⟩,⟨⟨Z542,Z4946,Z542,Z542⟩,⟨Z1418,Z6500,Z1418,Z1418⟩,(R u49 Z2491 49),Z3619⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5266,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z6839,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2714 113),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4062,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,Z5377,Z954,Z954⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6944 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z2805 63)⟩,⟨⟨Z163,Z4422,Z163,Z163⟩,⟨(R u88 Z1135 88),Z5666,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 Z2022 103),(R (R Z7408 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z366,Z4779,Z366,Z366⟩,⟨Z1347,Z6284,Z1347,Z1347⟩,⟨(R u106 Z2270 106),Z7519,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3464⟩,⟨⟨Z569,Z4985,Z569,Z569⟩,⟨Z1445,Z6584,Z1445,Z1445⟩,(R u49 Z2527 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4198,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z997,Z5443,Z997,Z997⟩,⟨(R u103 Z1796 103),(R (R Z7077 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2902 49)⟩,⟨⟨Z188,Z4506,Z188,Z188⟩,⟨Z1186,Z5968,Z1186,Z1186⟩,⟨(R u106 Z2164 106),(R (R Z7440 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z455,Z4827,Z455,Z455⟩,⟨Z1374,(R (R Z6336 u16 16) u80 80),Z1374,Z1374⟩,⟨(R u109 Z2323 109),Z7554,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3527⟩,⟨⟨Z611,Z5196,Z611,Z611⟩,⟨(R u93 Z1486 93),(R Z6712 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2578 49),Z3774⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4258,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1027 88),Z5515,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1827,(R (R Z7191 u16 16) u80 80),Z1827,Z1827⟩,(R u106 Z2992 106)⟩,⟨⟨(R u102 Z277 102),Z4568,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z6036,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2199,(R (R (R Z7461 u16 16) u80 80) u104 104),Z2199,Z2199⟩,Z3333⟩,⟨⟨Z513,Z4892,Z513,Z513⟩,⟨Z1406,Z6406,Z1406,Z1406⟩,(R u109 Z2421 109),Z3589⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z5230,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z6787 u16 16) u80 80),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2616 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4330,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1102,Z5579,Z1102,Z1102⟩,⟨Z1853,Z7307,Z1853,Z1853⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z331,Z4735,Z331,Z331⟩,⟨Z1315,Z6184,Z1315,Z1315⟩,⟨Z2237,(R (R Z7486 u16 16) u80 80),Z2237,Z2237⟩,Z3417⟩,⟨⟨Z546,Z4953,Z546,Z546⟩,⟨(R u60 Z1422 60),Z6512,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u113 Z2508 113),Z3635⟩,⟨⟨Z894,Z5298,Z894,Z894⟩,⟨Z1606,Z6849,Z1606,Z1606⟩,Z2752,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z5410,Z967,Z967⟩,⟨(R (R Z1733 u38 38) u42 42),Z6949,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R u120 (R u103 Z2823 103) 120)⟩,⟨⟨Z167,Z4448,Z167,Z167⟩,⟨Z1160,Z5700,Z1160,Z1160⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R Z7414 u16 16) u80 80),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u88 Z382 88),Z4794,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1353,(R (R Z6298 u16 16) u80 80),Z1353,Z1353⟩,⟨Z2277,Z7524,Z2277,Z2277⟩,Z3489⟩,⟨⟨Z580,Z4997,Z580,Z580⟩,⟨Z1453,(R Z6600 u64 64),Z1453,Z1453⟩,(R u49 Z2531 49),Z3741⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4206,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,Z5454,Z1004,Z1004⟩,⟨(R u103 Z1808 103),Z7082,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2933 113)⟩,⟨⟨Z192,Z4516,Z192,Z192⟩,⟨(R u88 Z1228 88),Z5978,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2176 106),(R (R Z7444 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3306⟩,⟨⟨(R u14 Z471 14),Z4836,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1382 u31 31),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7585,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3536⟩,⟨⟨(R Z616 u80 80),Z5208,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1492 93),Z6742,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2588 49),Z3799⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4290,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1033 88),Z5526,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1831,(R (R Z7200 u16 16) u80 80),Z1831,Z1831⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u102 Z292 102),Z4583,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1254,Z6052,Z1254,Z1254⟩,⟨Z2212,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2212,Z2212⟩,Z3351⟩,⟨⟨Z519,Z4925,Z519,Z519⟩,⟨Z1410,Z6424,Z1410,Z1410⟩,(R (R Z2459 u16 16) u64 64),Z3595⟩,⟨⟨(R Z774 u80 80),Z5241,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1528 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u60 Z2637 60),Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4351,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1116 u24 24),Z5602,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1860,Z7313,Z1860,Z1860⟩,(R u60 Z3056 60)⟩,⟨⟨(R u103 Z336 103),Z4740,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1323,Z6208,Z1323,Z1323⟩,⟨Z2241,Z7491,Z2241,Z2241⟩,Z3427⟩,⟨⟨Z554,Z4961,Z554,Z554⟩,⟨(R u60 Z1426 60),(R Z6532 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2512 113),Z3644⟩,⟨⟨Z907,Z5322,Z907,Z907⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z6902 u16 16) u80 80),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,(R (R Z2760 u38 38) u56 56),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,Z5425,Z984,Z984⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z7038 u16 16) u80 80),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u120 Z2871 120)⟩,⟨⟨Z177,Z4464,Z177,Z177⟩,⟨(R (R Z1169 u24 24) u31 31),Z5738,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R Z7421 u16 16) u80 80),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,Z3202⟩,⟨⟨Z406,Z4811,Z406,Z406⟩,⟨Z1357,(R (R Z6310 u16 16) u80 80),Z1357,Z1357⟩,⟨(R Z2293 u124 124),Z7536,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3498⟩,⟨⟨(R Z591 u16 16),Z5007,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1464 u124 124),(R Z6624 u104 104),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2552 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4215,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1015 u24 24),Z5467,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1819,Z7088,Z1819,Z1819⟩,Z2953⟩,⟨⟨(R u65 Z221 65),Z4533,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1235 88),Z5992,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z7451 u16 16) u80 80),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3318⟩,⟨⟨(R u106 Z489 106),Z4849,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1389,Z6366,Z1389,Z1389⟩,⟨(R u45 Z2386 45),(R Z7732 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3561⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5212,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z6770,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2602 113),Z3818⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4306,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1057 29),Z5536,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1835,Z7208,Z1835,Z1835⟩,(R u63 Z3011 63)⟩,⟨⟨Z305,Z4685,Z305,Z305⟩,⟨Z1278,(R (R Z6110 u16 16) u80 80),Z1278,Z1278⟩,⟨Z2219,(R (R Z7472 u16 16) u80 80),Z2219,Z2219⟩,Z3382⟩,⟨⟨Z533,Z4932,Z533,Z533⟩,⟨Z1414,Z6440,Z1414,Z1414⟩,(R (R Z2484 u80 80) u110 110),Z3615⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5253,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),Z6807,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u120 Z2673 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4373,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1121 u24 24),Z5612,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1867 u104 104),(R (R Z7398 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u60 Z3066 60)⟩,⟨⟨Z343,Z4749,Z343,Z343⟩,⟨Z1330,Z6224,Z1330,Z1330⟩,⟨Z2249,Z7499,Z2249,Z2249⟩,Z3452⟩,⟨⟨Z560,Z4968,Z560,Z560⟩,⟨Z1430,Z6548,Z1430,Z1430⟩,(R u113 Z2517 113),Z3651⟩,⟨⟨Z926,Z5346,Z926,Z926⟩,⟨(R u88 Z1643 88),(R (R Z6933 u16 16) u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u120 Z2773 120),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4031,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,Z5368,Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6939 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u102 Z2780 102)⟩,⟨⟨Z159,Z4403,Z159,Z159⟩,⟨(R u88 Z1132 88),Z5657,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R Z7404 u16 16) u80 80),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z354,Z4773,Z354,Z354⟩,⟨Z1344,Z6256,Z1344,Z1344⟩,⟨(R u60 Z2261 60),Z7516,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3460⟩,⟨⟨Z565,Z4979,Z565,Z565⟩,⟨Z1441,(R Z6572 u104 104),Z1441,Z1441⟩,(R u49 Z2524 49),Z3718⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4116,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z991,Z5437,Z991,Z991⟩,⟨(R Z1786 u39 39),(R (R (R Z7074 u16 16) u80 80) u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u120 (R u88 Z2884 88) 120)⟩,⟨⟨Z184,Z4493,Z184,Z184⟩,⟨(R u88 Z1179 88),Z5781,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z7437 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u65 Z441 65),Z4821,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,(R (R Z6324 u16 16) u80 80),Z1368,Z1368⟩,⟨(R u109 Z2318 109),Z7548,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3506⟩,⟨⟨Z605,Z5042,Z605,Z605⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z6668,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,(R u113 Z2558 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4247,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1022 88),Z5501,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1824,(R Z7099 u104 104),Z1824,Z1824⟩,(R u106 Z2982 106)⟩,⟨⟨(R u14 Z255 14),Z4548,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z6008,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2189,(R (R Z7458 u16 16) u80 80),Z2189,Z2189⟩,Z3325⟩,⟨⟨(R u106 Z505 106),Z4863,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1394,Z6396,Z1394,Z1394⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7742 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3574⟩,⟨⟨Z724,Z5224,Z724,Z724⟩,⟨(R u29 Z1505 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2613 113),Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4326,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1091,Z5549,Z1091,Z1091⟩,⟨Z1847,(R (R (R Z7299 u16 16) u80 80) u104 104),Z1847,Z1847⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z323 u39 39),Z4703,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1307,(R (R Z6174 u16 16) u80 80),Z1307,Z1307⟩,⟨Z2225,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2225,Z2225⟩,Z3395⟩,⟨⟨Z543,Z4947,Z543,Z543⟩,⟨Z1419,(R Z6504 u104 104),Z1419,Z1419⟩,(R u49 Z2505 49),Z3620⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5271,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),(R Z6840 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2731 u101 101),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4070,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z959,Z5380,Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z164,Z4428,Z164,Z164⟩,⟨Z1140,Z5667,Z1140,Z1140⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R Z7409 u16 16) u80 80),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4782,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1348,Z6288,Z1348,Z1348⟩,⟨(R u106 Z2272 106),Z7520,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3465⟩,⟨⟨Z573,Z4986,Z573,Z573⟩,⟨Z1447,Z6588,Z1447,Z1447⟩,(R u49 Z2528 49),Z3735⟩⟩,⟨⟨⟨Z35,Z4202,Z35,Z35⟩,⟨Z998,Z5448,Z998,Z998⟩,⟨(R u103 Z1797 103),(R (R Z7078 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u49 Z2908 49)⟩,⟨⟨Z189,Z4508,Z189,Z189⟩,⟨Z1187,(R (R Z5970 u16 16) u80 80),Z1187,Z1187⟩,⟨(R u106 Z2165 106),(R (R Z7441 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩,⟨⟨Z459,Z4828,Z459,Z459⟩,⟨Z1375,(R (R Z6340 u16 16) u80 80),Z1375,Z1375⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),Z7555,(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩,Z3528⟩,⟨⟨(R Z612 u80 80),Z5197,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2579 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4262,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1028 88),Z5516,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1828,(R (R Z7193 u16 16) u80 80),Z1828,Z1828⟩,(R Z2994 u124 124)⟩,⟨⟨(R u102 Z283 102),Z4569,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u120 (R u88 Z1246 88) 120),(R (R Z6042 u16 16) u80 80),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z2209,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2209,Z2209⟩,Z3337⟩,⟨⟨Z516,Z4896,Z516,Z516⟩,⟨Z1407,Z6408,Z1407,Z1407⟩,(R u109 (R u103 Z2423 103) 109),Z3591⟩,⟨⟨(R Z771 u80 80),Z5233,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2617 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4346,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1105,Z5587,Z1105,Z1105⟩,⟨Z1854,Z7309,Z1854,Z1854⟩,(R Z3051 u127 127)⟩,⟨⟨(R u103 Z333 103),Z4736,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1316,Z6192,Z1316,Z1316⟩,⟨Z2238,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2238,Z2238⟩,Z3422⟩,⟨⟨Z547,Z4955,Z547,Z547⟩,⟨(R u60 Z1423 60),Z6516,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2509 113),Z3639⟩,⟨⟨Z900,Z5301,Z900,Z900⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R Z6856 u104 104),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,(R (R Z2755 u38 38) u56 56),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4080,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,Z5419,Z979,Z979⟩,⟨(R (R Z1734 u38 38) u42 42),Z6950,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u120 Z2867 120)⟩,⟨⟨Z172,Z4450,Z172,Z172⟩,⟨Z1161,Z5711,Z1161,Z1161⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u88 Z385 88),Z4800,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1354,(R (R Z6300 u16 16) u80 80),Z1354,Z1354⟩,⟨(R u106 Z2279 106),Z7529,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3491⟩,⟨⟨Z581,Z5000,Z581,Z581⟩,⟨Z1460,(R Z6604 u104 104),Z1460,Z1460⟩,(R u49 Z2532 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4210,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,Z5458,Z1005,Z1005⟩,⟨(R u103 Z1809 103),Z7084,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2942⟩,⟨⟨Z193,Z4529,Z193,Z193⟩,⟨(R u88 Z1229 88),Z5980,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u106 Z2177 106),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u120 Z3310 120)⟩,⟨⟨(R u14 Z476 14),Z4839,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1383 u31 31),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2382,Z7586,Z2382,Z2382⟩,Z3540⟩,⟨⟨(R Z617 u80 80),Z5209,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2589 49),Z3800⟩⟩,⟨⟨⟨Z87,Z4292,Z87,Z87⟩,⟨(R u88 Z1034 88),Z5527,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1832,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1832,Z1832⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R Z294 u78 78),Z4584,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1255 29),Z6060,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2213,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z2213,Z2213⟩,Z3352⟩,⟨⟨Z522,Z4926,Z522,Z522⟩,⟨Z1411,Z6426,Z1411,Z1411⟩,(R (R Z2460 u16 16) u64 64),Z3596⟩,⟨⟨Z776,Z5242,Z776,Z776⟩,⟨(R u93 Z1530 93),Z6793,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u60 Z2648 60),Z3877⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4352,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1117 u24 24),Z5603,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1864,Z7314,Z1864,Z1864⟩,(R u60 Z3060 60)⟩,⟨⟨Z340,Z4741,Z340,Z340⟩,⟨Z1327,Z6212,Z1327,Z1327⟩,⟨Z2242,Z7492,Z2242,Z2242⟩,Z3432⟩,⟨⟨Z555,Z4964,Z555,Z555⟩,⟨Z1427,Z6536,Z1427,Z1427⟩,(R u113 Z2513 113),Z3645⟩,⟨⟨Z908,Z5335,Z908,Z908⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z6903,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,(R u120 (R u102 Z2763 102) 120),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,Z5426,Z985,Z985⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z7068 u16 16) u80 80),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨Z178,Z4471,Z178,Z178⟩,⟨(R (R Z1170 u24 24) u31 31),Z5741,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R (R (R Z2054 u38 38) u39 39) u56 56),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R (R Z2054 u38 38) u39 39) u56 56),(R (R (R Z2054 u38 38) u39 39) u56 56)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u1 Z408 1),Z4814,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,(R (R Z6312 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u45 Z2297 45),Z7537,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3500⟩,⟨⟨Z593,Z5010,Z593,Z593⟩,⟨(R Z1465 u124 124),Z6632,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2553 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4216,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1016 88),Z5468,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1820,Z7089,Z1820,Z1820⟩,(R u60 Z2957 60)⟩,⟨⟨(R u65 Z226 65),Z4534,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5996,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3319⟩,⟨⟨(R u106 Z495 106),Z4853,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1390,Z6368,Z1390,Z1390⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7733 u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3564⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5216,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2603 113),Z3820⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4314,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z5537,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,Z7209,Z1836,Z1836⟩,(R u63 Z3016 63)⟩,⟨⟨Z308,Z4686,Z308,Z308⟩,⟨(R u93 Z1281 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2220,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2220,Z2220⟩,Z3384⟩,⟨⟨Z536,Z4935,Z536,Z536⟩,⟨Z1415,Z6444,Z1415,Z1415⟩,(R (R (R Z2485 u80 80) u104 104) u110 110),Z3616⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5258,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),Z6809,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2678 u124 124),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4377,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1122 88),Z5615,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1870 u104 104),(R (R Z7400 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u103 Z344 103),Z4768,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1333,Z6228,Z1333,Z1333⟩,⟨(R u60 Z2250 60),(R Z7500 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3454⟩,⟨⟨Z561,Z4969,Z561,Z561⟩,⟨(R u60 Z1431 60),Z6552,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u113 Z2518 113),Z3689⟩,⟨⟨Z930,Z5347,Z930,Z930⟩,⟨Z1645,(R (R Z6935 u16 16) u80 80),Z1645,Z1645⟩,(R u120 (R u102 Z2774 102) 120),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4042,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,Z5371,Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6940 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2787⟩,⟨⟨Z160,Z4404,Z160,Z160⟩,⟨(R u88 Z1133 88),Z5658,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R Z7405 u16 16) u80 80),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z357,Z4774,Z357,Z357⟩,⟨Z1345,Z6260,Z1345,Z1345⟩,⟨(R u60 Z2262 60),Z7517,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3462⟩,⟨⟨Z567,Z4980,Z567,Z567⟩,⟨Z1442,Z6576,Z1442,Z1442⟩,(R u49 Z2525 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4190,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z5438,Z992,Z992⟩,⟨(R Z1788 u39 39),(R (R Z7075 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u120 (R Z2887 u104 104) 120)⟩,⟨⟨Z185,Z4494,Z185,Z185⟩,⟨(R u88 Z1180 88),Z5855,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7438 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4824,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R (R Z6328 u16 16) u80 80),Z1369,Z1369⟩,⟨(R u109 Z2320 109),Z7549,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3508⟩,⟨⟨Z606,Z5045,Z606,Z606⟩,⟨(R u93 Z1484 93),Z6692,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2575,Z3771⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4248,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5510,Z1023,Z1023⟩,⟨Z1825,Z7126,Z1825,Z1825⟩,(R u106 Z2989 106)⟩,⟨⟨(R u14 Z261 14),Z4565,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u120 (R u88 Z1243 88) 120),Z6020,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2197,(R (R Z7459 u16 16) u80 80),Z2197,Z2197⟩,Z3327⟩,⟨⟨(R Z506 u78 78),Z4866,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1395,(R Z6398 u64 64),Z1395,Z1395⟩,⟨(R u109 Z2412 109),(R Z7769 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3575⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z5225,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2614 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4327,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,Z5572,Z1095,Z1095⟩,⟨Z1848,(R (R Z7305 u16 16) u80 80),Z1848,Z1848⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z328,Z4704,Z328,Z328⟩,⟨Z1309,(R (R Z6176 u16 16) u80 80),Z1309,Z1309⟩,⟨Z2235,(R (R Z7484 u16 16) u80 80),Z2235,Z2235⟩,Z3397⟩,⟨⟨Z544,Z4950,Z544,Z544⟩,⟨(R u60 Z1420 60),Z6508,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2506 113),Z3632⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5272,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z6841,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2734,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4072,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,Z5403,Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6946,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u120 (R u103 Z2816 103) 120)⟩,⟨⟨Z165,Z4446,Z165,Z165⟩,⟨Z1146,Z5693,Z1146,Z1146⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4787,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1351,(R (R Z6294 u16 16) u80 80),Z1351,Z1351⟩,⟨Z2273,(R Z7521 u64 64),Z2273,Z2273⟩,Z3467⟩,⟨⟨Z574,Z4989,Z574,Z574⟩,⟨Z1450,Z6592,Z1450,Z1450⟩,(R u49 Z2529 49),Z3737⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4203,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,Z5449,Z999,Z999⟩,⟨(R u103 Z1798 103),(R (R Z7080 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z190,Z4514,Z190,Z190⟩,⟨Z1192,(R (R Z5972 u16 16) u80 80),Z1192,Z1192⟩,⟨(R u106 Z2170 106),(R (R Z7442 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u14 Z460 14),Z4832,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1376,(R (R Z6342 u16 16) u80 80),Z1376,Z1376⟩,⟨(R u45 Z2332 45),(R Z7563 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3531⟩,⟨⟨(R Z613 u80 80),Z5198,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2586 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4266,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,Z5519,Z1029,Z1029⟩,⟨Z1829,(R (R (R Z7194 u16 16) u80 80) u104 104),Z1829,Z1829⟩,Z2999⟩,⟨⟨(R u102 Z286 102),Z4571,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u120 (R u88 Z1247 88) 120),(R (R Z6044 u16 16) u80 80),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z2210,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2210,Z2210⟩,Z3339⟩,⟨⟨Z517,Z4922,Z517,Z517⟩,⟨Z1408,Z6412,Z1408,Z1408⟩,Z2435,Z3593⟩,⟨⟨(R Z772 u80 80),Z5236,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z6789 u16 16) u80 80),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,Z2626,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4349,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1113,Z5593,Z1113,Z1113⟩,⟨Z1858,Z7310,Z1858,Z1858⟩,(R u60 Z3054 60)⟩,⟨⟨Z334,Z4737,Z334,Z334⟩,⟨Z1321,Z6200,Z1321,Z1321⟩,⟨Z2239,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2239,Z2239⟩,Z3424⟩,⟨⟨Z548,Z4956,Z548,Z548⟩,⟨Z1424,Z6524,Z1424,Z1424⟩,(R u113 Z2510 113),Z3641⟩,⟨⟨Z904,Z5305,Z904,Z904⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R Z6886 u16 16) u80 80),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,(R (R Z2757 u38 38) u56 56),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4083,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,Z5420,Z980,Z980⟩,⟨(R Z1735 u38 38),Z6952,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u120 Z2868 120)⟩,⟨⟨Z175,Z4451,Z175,Z175⟩,⟨Z1164,Z5712,Z1164,Z1164⟩,⟨Z2048,(R (R Z7417 u16 16) u80 80),Z2048,Z2048⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u88 Z391 88),Z4807,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1355,(R (R Z6306 u16 16) u80 80),Z1355,Z1355⟩,⟨(R u106 Z2281 106),Z7532,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3495⟩,⟨⟨Z585,Z5002,Z585,Z585⟩,⟨(R Z1461 u124 124),(R Z6608 u104 104),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u113 Z2550 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4211,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,Z5459,Z1009,Z1009⟩,⟨Z1815,Z7085,Z1815,Z1815⟩,Z2946⟩,⟨⟨Z194,Z4530,Z194,Z194⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5986,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u106 Z2178 106),(R (R Z7446 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R Z483 u42 42),Z4843,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1385 u31 31),Z6352,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u45 Z2383 45),(R Z7587 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3542⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5210,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2590 49),Z3810⟩⟩,⟨⟨⟨Z88,Z4294,Z88,Z88⟩,⟨Z1039,Z5530,Z1039,Z1039⟩,⟨Z1833,Z7205,Z1833,Z1833⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z300,Z4673,Z300,Z300⟩,⟨(R u29 Z1260 29),Z6068,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2214,(R (R Z7468 u16 16) u80 80),Z2214,Z2214⟩,Z3357⟩,⟨⟨Z524,Z4927,Z524,Z524⟩,⟨Z1412,Z6428,Z1412,Z1412⟩,(R (R Z2461 u16 16) u64 64),Z3613⟩,⟨⟨Z830,Z5245,Z830,Z830⟩,⟨(R u93 Z1531 93),Z6795,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2651 u56 56),Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4362,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1118 u24 24),Z5606,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1865 u104 104),Z7318,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u103 Z341 103),Z4745,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1328,Z6216,Z1328,Z1328⟩,⟨Z2247,Z7494,Z2247,Z2247⟩,Z3434⟩,⟨⟨Z557,Z4966,Z557,Z557⟩,⟨(R u60 Z1428 60),(R Z6540 u104 104),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2514 113),Z3647⟩,⟨⟨Z920,Z5340,Z920,Z920⟩,⟨(R u88 Z1637 88),Z6907,(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u120 Z2764 120),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4101,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,Z5429,Z986,Z986⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z7069 u16 16) u80 80),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u120 (R u88 Z2875 88) 120)⟩,⟨⟨Z181,Z4476,Z181,Z181⟩,⟨(R (R Z1172 u24 24) u31 31),Z5745,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z7434 u16 16) u80 80),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z3206⟩,⟨⟨(R u1 Z414 1),Z4815,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1359,(R (R Z6314 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u45 Z2298 45),(R Z7538 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3501⟩,⟨⟨Z599,Z5015,Z599,Z599⟩,⟨(R u29 Z1469 29),Z6644,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2555 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4231,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1017,Z5471,Z1017,Z1017⟩,⟨Z1821,Z7092,Z1821,Z1821⟩,(R u60 Z2959 60)⟩,⟨⟨(R u65 Z232 65),Z4535,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u120 (R u88 Z1237 88) 120),(R Z6000 u104 104),(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R (R Z7453 u16 16) u80 80) u104 104),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3320⟩,⟨⟨Z499,Z4854,Z499,Z499⟩,⟨Z1391,Z6384,Z1391,Z1391⟩,⟨(R u45 Z2395 45),Z7734,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3566⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5217,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2604 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4318,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z5540,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,(R (R Z7293 u16 16) u80 80),Z1837,Z1837⟩,(R u63 Z3018 63)⟩,⟨⟨Z314,Z4687,Z314,Z314⟩,⟨(R u93 Z1286 93),Z6120,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2222,(R (R Z7477 u16 16) u80 80),Z2222,Z2222⟩,Z3385⟩,⟨⟨Z539,Z4941,Z539,Z539⟩,⟨Z1416,(R Z6448 u64 64),Z1416,Z1416⟩,(R (R (R Z2487 u80 80) u104 104) u110 110),Z3617⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5262,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),Z6812,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2682 49),Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4378,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1124 88),Z5638,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u102 Z1969 102),(R (R Z7401 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u103 Z346 103),Z4770,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1335,(R (R Z6236 u16 16) u80 80),Z1335,Z1335⟩,⟨(R u60 Z2252 60),Z7512,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3455⟩,⟨⟨Z562,Z4973,Z562,Z562⟩,⟨(R u60 Z1432 60),Z6560,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2519 113),Z3690⟩,⟨⟨Z931,Z5353,Z931,Z931⟩,⟨(R u88 Z1650 88),(R (R Z6936 u16 16) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u120 Z2775 120),Z4025⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24969 ok24969)
