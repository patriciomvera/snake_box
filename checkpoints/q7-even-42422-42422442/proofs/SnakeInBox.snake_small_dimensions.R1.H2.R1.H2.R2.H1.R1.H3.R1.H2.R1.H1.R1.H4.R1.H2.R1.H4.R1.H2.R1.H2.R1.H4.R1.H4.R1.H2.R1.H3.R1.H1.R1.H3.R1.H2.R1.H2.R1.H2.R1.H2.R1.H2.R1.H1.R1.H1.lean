import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s44720 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 7969822190145161576596) (lf 6346364587667236257808) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1581121) (lf 837768493180338228) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 140748226986004) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (node (lf 8412526040113556504708) (lf 711652306021744664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 950356287525617672) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 140750643003460) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 107212987154460) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879637135) (lf 774706000279355420) (lf 11879637135) (lf 11879637135)) (node (lf 131405666967695) (lf 14966784056) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986913337) (lf 107763548586026) (lf 7986913337) (lf 7986913337))) (node (node (lf 46732801122323) (lf 918841538447507508) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702322573477) (lf 7527082316872943042590) (lf 134702322573477) (lf 134702322573477)) (node (lf 729173) (lf 81373255860236) (lf 729173) (lf 729173)) (node (lf 3162383) (lf 2097360) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1279038238836817932) (lf 927820693310242832) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 614467) (lf 954862083492184116) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 129752305074196) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 711647910458277904) (lf 9597722763) (lf 9597722763)) (node (lf 3825606665) (lf 7526983234382605828120) (lf 3825606665) (lf 3825606665)) (node (lf 8560262142083443769480) (lf 116009215361044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960527) (lf 6789167521225479897124) (lf 7449960527) (lf 7449960527))) (node (node (lf 7600770206283894702214) (lf 116559171977244) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 401453) (lf 954857684640038940) (lf 401453) (lf 401453)) (node (lf 114912791167120) (lf 16376389748) (lf 114912791167120) (lf 114912791167120)) (node (lf 17114816747) (lf 11811668016) (lf 17114816747) (lf 17114816747))) (node (node (lf 117110136316053) (lf 954865386523361338) (lf 117110136316053) (lf 117110136316053)) (node (lf 12013854871) (lf 864777996316704798) (lf 12013854871) (lf 12013854871)) (node (lf 1007691) (lf 1153014972490792972) (lf 1007691) (lf 1007691)) (node (lf 3522841) (lf 140753461969006) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 999887088878043286) (lf 7084324422609508073488) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 125908377215173) (lf 927843784262795322) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 11141382182) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957921293) (lf 89619862126608) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633913990596238000266) (lf 7600869289869380583448) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336231399437) (lf 14966980768) (lf 42336231399437) (lf 42336231399437)) (node (lf 24696963120) (lf 13959987236) (lf 24696963120) (lf 24696963120))) (node (node (lf 114908697059465) (lf 918821190502735902) (lf 114908697059465) (lf 114908697059465)) (node (lf 11289920812058490978322) (lf 1144016568389681180) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8117540287063797563540) (lf 78074452492296) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753864851676) (lf 11945885746) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 10268893319) (lf 954868679756505152) (lf 10268893319) (lf 10268893319)) (node (lf 532537) (lf 7527082324569524437036) (lf 532537) (lf 532537)) (node (lf 2056395) (lf 127557308612620) (lf 2056395) (lf 2056395)) (lf 3326245))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (node (lf 352291) (lf 9371783738148436525072) (lf 352291) (lf 352291)) (node (lf 13893181639) (lf 1144019866924875840) (lf 13893181639) (lf 13893181639)) (node (lf 7449976939) (lf 114361558630456) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 878304192119652376) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 9371810764144247308312) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1004403883113906214) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662517) (lf 1044936279760240678) (lf 16443662517) (lf 16443662517))) (node (node (lf 7674638247921714299016) (lf 954857689941966892) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 29140480991253) (lf 1144027563506122780) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777863) (lf 96766150443016) (lf 1777863) (lf 1777863)) (node (lf 17249059008) (lf 140751448506424) (lf 17249059008) (lf 17249059008))) (node (node (lf 84122774184073) (lf 1144026463994478627) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124557991190806554) (lf 900814489917128748) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1040479) (lf 1044931880103051278) (lf 1040479) (lf 1040479)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 1204357) (lf 1204357)) (node (lf 1269787) (lf 7526956208386795044880) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669808) (lf 7600923348458071916596) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892547) (lf 93468420816916) (lf 1892547) (lf 1892547))) (node (node (lf 684626317392527492) (lf 3383707) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1892519) (lf 864774695634042904) (lf 1892519) (lf 1892519)) (node (lf 128107132035269) (lf 14161084424) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315497005) (lf 17181573280) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956871) (lf 107214463729692) (lf 9731956871) (lf 9731956871)) (node (lf 16040419495) (lf 900806791724777500) (lf 16040419495) (lf 16040419495)) (node (lf 8191291231262545068174) (lf 1728574) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 206716105588792) (lf 134151828045866) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 46732801155093) (lf 107214464090164) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 9371756724247253647390) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288921) (lf 792721504743063564) (lf 6510288921) (lf 6510288921)) (node (lf 3408145) (lf 130857722298476) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 1409392645) (lf 1409392645)) (node (lf 10478164980977407000588) (lf 6346391609265000529936) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 7527136375461634375738) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 140751448211476) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403045515) (lf 878300893047848976) (lf 10403045515) (lf 10403045515)) (node (lf 10994520700901422022666) (lf 9371657641756916432920) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7181279307) (lf 122605479116820) (lf 7181279307) (lf 7181279307)) (node (lf 140203773485263) (lf 792723698531827748) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175854089) (lf 139646432731164) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477585) (lf 864790088797028380) (lf 4362477585) (lf 4362477585)) (node (lf 1728707) (lf 134155384815678) (lf 1728707) (lf 1728707)) (node (lf 17249034485) (lf 129754184122416) (lf 17249034485) (lf 17249034485))) (node (node (lf 954862087250813074) (lf 1144016568389681187) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135252279705750) (lf 9371846796239801221150) (lf 135252279705750) (lf 135252279705750)) (node (lf 1827037) (lf 1153018271025725452) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 140753462165614) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88521357598865) (lf 6862999522521609830416) (lf 88521357598865) (lf 88521357598865)) (node (lf 117111747289221) (lf 7527172407557188288576) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 11409817642) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 1144021517400522768) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416811) (lf 7084387477402337886232) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124496039062568972) (lf 1004393987374891044) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16846332147) (lf 17181212708) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417976457) (lf 954849988058832926) (lf 88520417976457) (lf 88520417976457)) (node (lf 16308936883) (lf 954868679756480540) (lf 16308936883) (lf 16308936883)) (node (lf 729159) (lf 10738532360) (lf 729159) (lf 729159)) (node (lf 14093884496544902398014) (lf 9003074055346641010738) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671546503) (lf 105559559266368) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 9371756731943835041836) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 140753058758668) (lf 1810525) (lf 1810525)) (lf 3162411))) (node (node (node (lf 1140924423) (lf 3482023) (lf 1140924423) (lf 1140924423)) (node (lf 1400995) (lf 7822284257551779889168) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 1144024264971386952) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 13154648132) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891648401546) (lf 878307490654584856) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304007577765) (lf 900803494800850968) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 14966669354) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443416757) (lf 17181229094) (lf 16443416757) (lf 16443416757))) (node (node (lf 1204243) (lf 94564442988588) (lf 1204243) (lf 1204243)) (node (lf 64325255864357) (lf 6641602572536254922782) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023635) (lf 1044936277746974728) (lf 2023635) (lf 2023635)) (node (lf 3252619) (lf 1900606) (lf 3252619) (lf 3252619))) (node (node (lf 101715094462601) (lf 113262784675918) (lf 101715094462601) (lf 101715094462601)) (node (lf 137451504287914) (lf 9371864818334892130348) (lf 137451504287914) (lf 137451504287914)) (node (lf 1826975) (lf 15570419726) (lf 1826975) (lf 1826975)) (lf 3244351)))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (node (lf 3959660571) (lf 9371630615761105649680) (lf 3959660571) (lf 3959660571)) (node (lf 141300197695649) (lf 900818887963639860) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925283) (lf 97866467393556) (lf 1925283) (lf 1925283))) (node (node (lf 900803498022609030) (lf 3506559) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3825524773) (lf 954846689523630104) (lf 3825524773) (lf 3825524773)) (node (lf 128106595131529) (lf 127558315212808) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 17181769888) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13892722831) (lf 107214866432028) (lf 13892722831) (lf 13892722831)) (node (lf 130853696258214) (lf 86867861291036) (lf 130853696258214) (lf 130853696258214)) (node (lf 114912858317001) (lf 1827024) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523833403) (lf 1099005863836680234) (lf 8523833403) (lf 8523833403))) (node (node (lf 83417800140907063963435012) (lf 1144021519816441908) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296319124) (lf 7600896314765679738910) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564368585) (lf 127554087387148) (lf 14564368585) (lf 14564368585)) (node (lf 3178773) (lf 17181868148) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 7379409277394614468624) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55531042086981) (lf 9371810782835944980538) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 792723705108496420) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 878304191582781456) (lf 13624500363) (lf 13624500363)) (node (lf 12550774955) (lf 7379472332187444281368) (lf 12550774955) (lf 12550774955)) (node (lf 99740291179273090748661770) (lf 116010289201200) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718439) (lf 97867541135396) (lf 17114718439) (lf 17114718439))) (node (node (lf 1225005488064806924) (lf 878296495940796446) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 12953460909) (lf 98962489376796) (lf 12953460909) (lf 12953460909)) (node (lf 64327135043605) (lf 129756533751916) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985309) (lf 140749300023344) (lf 17248985309) (lf 17248985309))) (node (node (lf 1237015) (lf 900825489529700416) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 7822347315643144585246) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 9395748876) (lf 1810587) (lf 1810587)) (lf 3408159))) (node (node (node (lf 2617368583) (lf 3162467) (lf 2617368583) (lf 2617368583)) (node (lf 864779649745617040) (lf 810727104206766096) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412634141899923931268) (lf 9371846814931498893376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 127555161292848) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017453136196747268) (lf 107212584484888) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 7822257240352062128152) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 14966620196) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007157) (lf 140753058955300) (lf 2007157) (lf 2007157))) (node (node (lf 114909770817677) (lf 1144003926154002462) (lf 114909770817677) (lf 114909770817677)) (node (lf 16308986035) (lf 954873077803057180) (lf 16308986035) (lf 16308986035)) (node (lf 679959) (lf 140748226887688) (lf 679959) (lf 679959)) (node (lf 141304358985975) (lf 15570763832) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 13745439023113) (lf 927851487487967304) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 9371783753541599313964) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 10738581518) (lf 6241820749) (lf 6241820749)) (lf 3309867))) (node (node (node (lf 1677860873) (lf 3252619) (lf 1677860873) (lf 1677860873)) (node (lf 88255274414894044026257412) (lf 900799096754339856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 1144026463994642508) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 15973220462) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204107) (lf 954852741401444376) (lf 17043571204107) (lf 17043571204107)) (node (lf 1062946280693907620) (lf 918817893310365720) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854107422429315212) (lf 14966718512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974963) (lf 6789194546121779052586) (lf 974963) (lf 974963))) (node (node (lf 12013707411) (lf 837768497676632116) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741530148) (lf 7527046288075924013086) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1826967) (lf 129751499767816) (lf 1826967) (lf 1826967)) (node (lf 3350935) (lf 13960249412) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 1144030862041055267) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126002723126591642) (lf 954857685445673004) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 193520556818524) (lf 140753058775054) (lf 193520556818524) (lf 193520556818524)) (lf 3375425)))) (node (node (node (node (lf 1335435) (lf 3342667) (lf 1335435) (lf 1335435)) (node (lf 12550660251) (lf 837748699420655632) (lf 12550660251) (lf 12550660251)) (node (lf 140750441873568) (lf 9371864822732938641460) (lf 140750441873568) (lf 140750441873568)) (node (lf 8929278100447367282850) (lf 8707691946493453205524) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885787659) (lf 79169333723152) (lf 2885787659) (lf 2885787659)) (node (lf 3825524745) (lf 6641539518842936737816) (lf 3825524745) (lf 3825524745)) (node (lf 8560262142083443769540) (lf 116012436520972) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906480301) (lf 91270471270436) (lf 15906480301) (lf 15906480301))) (node (node (lf 10671480967) (lf 109964249595932) (lf 10671480967) (lf 10671480967)) (node (lf 130853293572238) (lf 864785690750451740) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912791199944) (lf 15839420524) (lf 114912791199944) (lf 114912791199944)) (node (lf 2056435) (lf 936849889374437424) (lf 2056435) (lf 2056435))) (node (node (lf 117108257235091) (lf 878307492936286266) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416606359) (lf 7379562407478526738462) (lf 12416606359) (lf 12416606359)) (node (lf 761931) (lf 90169349013516) (lf 761931) (lf 761931)) (node (lf 3408153) (lf 140753059217476) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 88521357615255) (lf 711647912404434960) (lf 88521357615255) (lf 88521357615255)) (node (lf 97926681115943859833552900) (lf 7822338323837052616762) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 127554355986468) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957888523) (lf 927848735286345744) (lf 24740957888523) (lf 24740957888523)) (node (lf 129205167038635) (lf 9371720692151699734552) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 1826976) (lf 15772278987) (lf 15772278987)) (node (lf 7449976881) (lf 8707691955289546227748) (lf 7449976881) (lf 7449976881))) (node (node (lf 88520417992845) (lf 878304192522305566) (lf 88520417992845) (lf 88520417992845)) (node (lf 105564995944592) (lf 918836583665713180) (lf 105564995944592) (lf 105564995944592)) (node (lf 134704738771141) (lf 140753461166163) (lf 134704738771141) (lf 134704738771141)) (node (lf 140754267570412) (lf 1062977067220303920) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 2080563219) (lf 918841539252813888) (lf 2080563219) (lf 2080563219)) (node (lf 3825639449) (lf 1144001175227203614) (lf 3825639449) (lf 3825639449)) (node (lf 1826971) (lf 129751768203276) (lf 1826971) (lf 1826971)) (lf 3522847))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 864779649745617040) (lf 7527109330774125920272) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5302198343) (lf 7822347334334842257472) (lf 5302198343) (lf 5302198343)) (node (lf 128108541542600) (lf 11946688562) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552835723) (lf 878300893584719896) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068532859376786292772) (lf 7527136356769936703512) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323589) (lf 1062965521542905892) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852564533) (lf 1044931881713664038) (lf 7852564533) (lf 7852564533))) (node (node (lf 114910844559497) (lf 878300894926897196) (lf 114910844559497) (lf 114910844559497)) (node (lf 1482805) (lf 112156629106716) (lf 1482805) (lf 1482805)) (node (lf 974871) (lf 91268592222216) (lf 974871) (lf 974871)) (node (lf 1153061709118554334) (lf 936856486981173304) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 10330573011789929414664) (lf 927853686511222860) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11585104751532957909034) (lf 7822284272944942678060) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810645) (lf 90169483231246) (lf 1810645) (lf 1810645)) (lf 3309875))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 810742502000967812) (lf 927820694518611984) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1477229061188665352) (lf 1144030862041153620) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16040943787) (lf 15570567230) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789794823) (lf 1143997876691820568) (lf 43432789794823) (lf 43432789794823)) (node (lf 1062946280693858444) (lf 9371873814539030609944) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12322848423038629232654) (lf 140751649767472) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2023667) (lf 9002812842170206535722) (lf 2023667) (lf 2023667))) (node (node (lf 1220629) (lf 864790095440904244) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 9371720695450234617886) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002143725928598) (lf 720654015100207116) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3178765) (lf 1900752) (lf 3178765) (lf 3178765))) (node (node (lf 119309428072601) (lf 139648916504672) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823216705567) (lf 7379535397975390371892) (lf 69823216705567) (lf 69823216705567)) (node (lf 106994141370981130044981282) (lf 87970862841876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7969822186296669536392) (lf 6641512492847125954576) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356228145) (lf 9371783757939645825076) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876131) (lf 90169885884436) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499205) (lf 3219847) (lf 110510650499205) (lf 110510650499205)) (node (lf 1368103) (lf 774702701744455704) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 1004399483054063624) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742797) (lf 15570960544) (lf 7315742797) (lf 7315742797))) (node (node (lf 9731956875) (lf 94568939094044) (lf 9731956875) (lf 9731956875)) (node (lf 16040468647) (lf 810734797835190300) (lf 16040468647) (lf 16040468647)) (node (lf 131405532717199) (lf 122607895035960) (lf 131405532717199) (lf 131405532717199)) (node (lf 206716105818200) (lf 13960036394) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 15944596496389) (lf 927848737702264884) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322573461) (lf 7600869293167915466782) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385241) (lf 936830095748923404) (lf 5973385241) (lf 5973385241)) (node (lf 3211535) (lf 15839592556) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3408207) (lf 1089541) (lf 1089541)) (node (lf 10478164980977407000588) (lf 954842291477118992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 9371900851529957670964) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 130851816718356) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403029131) (lf 878288798419763216) (lf 10403029131) (lf 10403029131)) (node (lf 1333096278577676296) (lf 7600770210677578252312) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 8560262142083443753096) (lf 950356288330924052) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8523735143) (lf 93469494558756) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 116561319460892) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 94564442800156) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912656949392) (lf 2097363) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114816699) (lf 107763951239216) (lf 17114816699) (lf 17114816699))) (node (node (lf 117110136283269) (lf 954870335869190202) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577355943) (lf 9371810767442782191646) (lf 16577355943) (lf 16577355943)) (node (lf 614427) (lf 96766418878476) (lf 614427) (lf 614427)) (node (lf 3375389) (lf 140753864622196) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 999887088878043278) (lf 7822194185559232315408) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 117111478853765) (lf 954865382027067450) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 114360350670886) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143965709) (lf 79171280199696) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 7822230218754297856024) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 15570985120) (lf 59928551661581) (lf 59928551661581)) (node (lf 24696946736) (lf 15570599972) (lf 24696946736) (lf 24696946736))) (node (node (lf 97317584773263) (lf 927848736225869854) (lf 97317584773263) (lf 97317584773263)) (node (lf 92487031319405306755432466) (lf 900825483422728220) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9003002018649834406036) (lf 738678308946083848) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089087) (lf 129754318340146) (lf 2089087) (lf 2089087))) (node (node (lf 1253527) (lf 954870336271843392) (lf 1253527) (lf 1253527)) (node (lf 4362543129) (lf 7600869300864496861228) (lf 4362543129) (lf 4362543129)) (node (lf 1663131) (lf 1062963870664851468) (lf 1663131) (lf 1663131)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3408241) (lf 13356032135) (lf 13356032135)) (node (lf 417827) (lf 7379562399781945344016) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 9371864833728054919240) (lf 15503794375) (lf 15503794375)) (node (lf 7315742795) (lf 127555698163768) (lf 7315742795) (lf 7315742795))) (node (node (lf 774698310208405636) (lf 864774695634100248) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125925) (lf 7527172385566955733016) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 14161330214) (lf 130306960629957) (lf 130306960629957)) (node (lf 134706483601589) (lf 13960003622) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7674638256168252850316) (lf 954870334929666092) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64324987412517) (lf 116554675683356) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023641) (lf 1044931879700398088) (lf 2023641) (lf 2023641)) (node (lf 3162371) (lf 1071984267011932216) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 1144026463994478659) (lf 101715094462613) (lf 101715094462613)) (node (lf 102816351084699) (lf 9371846803936382615596) (lf 102816351084699) (lf 102816351084699)) (node (lf 778271) (lf 8781442890692871716878) (lf 778271) (lf 778271)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (node (lf 2080612379) (lf 7600743184681767469072) (lf 2080612379) (lf 2080612379)) (node (lf 175926222979120) (lf 7822284277342989189172) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892515) (lf 9002776801278559600660) (lf 1892515) (lf 1892515))) (node (node (lf 7379382255801213173892) (lf 3408255) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503515783) (lf 900803493189877784) (lf 15503515783) (lf 15503515783)) (node (lf 114912455598217) (lf 14966390792) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429720636300764741676) (lf 129757942644844) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 113809185431687) (lf 102258473984028) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040419471) (lf 918821190502694940) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297806) (lf 14161576004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 206715971371064) (lf 17181261866) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 29139004465157) (lf 1144013269854748707) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322458773) (lf 7084387480700872769566) (lf 134702322458773) (lf 134702322458773)) (node (lf 729161) (lf 10738565132) (lf 729161) (lf 729161)) (node (lf 3440913) (lf 134156257230956) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 2483134469) (lf 2483134469)) (node (lf 1279072873654419468) (lf 6641539514444890226704) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 46734412161093) (lf 7600923351756606799930) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 140753058824212) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 837748699420712976) (lf 11476787339) (lf 11476787339)) (node (lf 10994736881380184383522) (lf 6641602569237720039448) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 5167996939) (lf 116009483894820) (lf 5167996939) (lf 5167996939)) (node (lf 17114718443) (lf 936845490522554404) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175837705) (lf 139648916504604) (lf 26939175837705) (lf 26939175837705)) (node (lf 532529) (lf 918833285130780700) (lf 532529) (lf 532529)) (node (lf 1990867) (lf 116012436979780) (lf 1990867) (lf 1990867)) (node (lf 17249034477) (lf 134152230699056) (lf 17249034477) (lf 17249034477))) (node (node (lf 7822230218758660702340) (lf 1144016568389754938) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107986675349635222) (lf 7822338308443889827870) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1810643) (lf 97865930522636) (lf 1810643) (lf 1810643)) (lf 3490077))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 106113677910169) (lf 7084360451406527102992) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377182341) (lf 7600959383852160712768) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 828759099197292592) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000833945388945089052676) (lf 83565232750616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 7379535382582227583000) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285601153036) (lf 1004399484933111844) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443662515) (lf 140748494716964) (lf 16443662515) (lf 16443662515))) (node (node (lf 97316510998665) (lf 954870333990141982) (lf 97316510998665) (lf 97316510998665)) (node (lf 102816485367955) (lf 105559559241756) (lf 102816485367955) (lf 102816485367955)) (node (lf 974937) (lf 114359947821064) (lf 974937) (lf 974937)) (node (lf 14093884496544365527102) (lf 12348538936) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1302679) (lf 107215269396544) (lf 1302679) (lf 1302679)) (node (lf 12953526425) (lf 7084387488397454164012) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 1153055654421626892) (lf 6510321749) (lf 6510321749)) (lf 3195179))) (node (node (node (lf 4899020807) (lf 3506545) (lf 4899020807) (lf 4899020807)) (node (lf 1466531) (lf 864770299735310352) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 7822347340931912024140) (lf 15503777927) (lf 15503777927)) (node (lf 7181262891) (lf 1704096) (lf 7181262891) (lf 7181262891))) (node (node (lf 918828891447050372) (lf 900827138058944536) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577741) (lf 9371846792941266337816) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 950360688256548912) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 134705544077493) (lf 127557308825638) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3422724115) (lf 107213927219244) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864341) (lf 6862963501421172195358) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728663) (lf 1153022668803866632) (lf 1728663) (lf 1728663)) (node (lf 3285391) (lf 15838576702) (lf 3285391) (lf 3285391))) (node (node (lf 88520954912905) (lf 1144027568137027662) (lf 88520954912905) (lf 88520954912905)) (node (lf 137451504287898) (lf 7822347323339725979692) (lf 137451504287898) (lf 137451504287898)) (node (lf 1585320401457348696) (lf 129751902421006) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277119)))) (node (node (node (node (lf 1335431) (lf 3539273) (lf 1335431) (lf 1335431)) (node (lf 3959676955) (lf 711647907975233552) (lf 3959676955) (lf 3959676955)) (node (lf 141300197630113) (lf 9371846808334429126708) (lf 141300197630113) (lf 141300197630113)) (node (lf 1990851) (lf 8707664924895688933396) (lf 1990851) (lf 1990851))) (node (node (lf 900803498022609028) (lf 3539327) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 2617548809) (lf 83569326391320) (lf 2617548809) (lf 2617548809)) (node (lf 128107668971721) (lf 140752454746120) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676941) (lf 140753327358060) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671480971) (lf 105564055535644) (lf 10671480971) (lf 10671480971)) (node (lf 1071953479747289230) (lf 1144001175226662940) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912858316945) (lf 1900755) (lf 114912858316945) (lf 114912858316945)) (node (lf 8255332411) (lf 97868346441776) (lf 8255332411) (lf 8255332411))) (node (node (lf 83418980732527781374738436) (lf 864793387331960867) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098977826827436180) (lf 7822257243650597011486) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564368537) (lf 1062937482385784844) (lf 14564368537) (lf 14564368537)) (node (lf 3227925) (lf 140753461166142) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 7526983229984559317008) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115943860034904130) (lf 7822320309438543102010) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 828752502127525924) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 864780748316999696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 7600833261072361553944) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 122607358967856) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 101166076067876) (lf 16040911055) (lf 16040911055))) (node (node (lf 1225005488064806920) (lf 878300893987373086) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 11879686289) (lf 1144013269854748700) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632900) (lf 130857453862995) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248919773) (lf 1044942877501194288) (lf 17248919773) (lf 17248919773))) (node (node (lf 1677910035) (lf 900825483422752832) (lf 1677910035) (lf 1677910035)) (node (lf 4362543157) (lf 927828391100006430) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 107761535320076) (lf 1827027) (lf 1827027)) (lf 3440927))) (node (node (node (lf 9597689991) (lf 3228003) (lf 9597689991) (lf 9597689991)) (node (lf 88521290481808) (lf 9371756716550672252944) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412670170696942895236) (lf 7822338327135587500096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108541542600) (lf 1071953479075741744) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017453136398098436) (lf 878288798956634136) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926672416805) (lf 837753100017549336) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 122606552858660) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852679253) (lf 93469628776486) (lf 7852679253) (lf 7852679253))) (node (node (lf 114910844559501) (lf 1144021518340046878) (lf 114910844559501) (lf 114910844559501)) (node (lf 16308920467) (lf 109957605818396) (lf 16308920467) (lf 16308920467)) (node (lf 778263) (lf 90169080578056) (lf 778263) (lf 778263)) (node (lf 141304358985967) (lf 129754720993336) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 31337759301641) (lf 954873085252239432) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638576115755) (lf 7379562415175108132908) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820701) (lf 114359947870222) (lf 6241820701) (lf 6241820701)) (lf 3326251))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517413499013) (lf 9371846788543219826704) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477229061188665412) (lf 954876377143345230) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 15906726059) (lf 16375873652) (lf 15906726059) (lf 15906726059))) (node (node (lf 17043571204103) (lf 954870333587488792) (lf 17043571204103) (lf 17043571204103)) (node (lf 8707655931444491223180) (lf 9371864807339775852568) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 116010288398384) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1040503) (lf 96768432144426) (lf 1040503) (lf 1040503))) (node (node (lf 12013723795) (lf 837768491234181172) (lf 12013723795) (lf 12013723795)) (node (lf 11363716797751741530132) (lf 7600833264370896437278) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2023623) (lf 17180983304) (lf 2023623) (lf 2023623)) (node (lf 3514795) (lf 15570862148) (lf 3514795) (lf 3514795))) (node (node (lf 119307280490633) (lf 1144030864524427348) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356244511) (lf 9371900847131911159852) (lf 35738356244511) (lf 35738356244511)) (node (lf 193520556818520) (lf 738678309751390228) (lf 193520556818520) (lf 193520556818520)) (lf 3408193)))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 12550627475) (lf 864770297587531792) (lf 12550627475) (lf 12550627475)) (node (lf 140750441808032) (lf 7822347327737772490804) (lf 140750441808032) (lf 140750441808032)) (node (lf 1876069) (lf 9932619796) (lf 1876069) (lf 1876069))) (node (node (lf 5033271307) (lf 107212047613968) (lf 5033271307) (lf 5033271307)) (node (lf 3825606693) (lf 6862900447727854010392) (lf 3825606693) (lf 3825606693)) (node (lf 7969930299079227113608) (lf 140751649472524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1067481769849749676) (lf 936839992964333604) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 113810124955783) (lf 112161125400604) (lf 113810124955783) (lf 113810124955783)) (node (lf 1450033) (lf 900814488306286620) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 15839518828) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056427) (lf 1044936280431329328) (lf 2056427) (lf 2056427))) (node (node (lf 117110136283283) (lf 900827140340645946) (lf 117110136283283) (lf 117110136283283)) (node (lf 16577405107) (lf 7527136360068471586846) (lf 16577405107) (lf 16577405107)) (node (lf 1007709) (lf 91268860657676) (lf 1007709) (lf 1007709)) (node (lf 3424537) (lf 129757943038060) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (node (lf 88521357615247) (lf 9371657637358869921808) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111747322053) (lf 918836585008037946) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 1098968479770247204) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932939) (lf 954852740864573456) (lf 42333143932939) (lf 42333143932939)) (node (lf 129204227498123) (lf 6862999526919656341528) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893197963) (lf 14161281086) (lf 13893197963) (lf 13893197963)) (node (lf 24696963180) (lf 1153022670682914852) (lf 24696963180) (lf 24696963180))) (node (node (lf 97316511015053) (lf 864780749256523806) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 927843783054671900) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 720652915320127496) (lf 134704738771093) (lf 134704738771093)) (node (lf 140754267570396) (lf 140753059053616) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 2080563207) (lf 927848738507571264) (lf 2080563207) (lf 2080563207)) (node (lf 466997) (lf 6862999537914772619308) (lf 466997) (lf 466997)) (node (lf 1728715) (lf 134149814779916) (lf 1728715) (lf 1728715)) (lf 3178789))) (node (node (node (lf 10134610055) (lf 3309933) (lf 10134610055) (lf 10134610055)) (node (lf 105563922038928) (lf 7600896307069098344464) (lf 105563922038928) (lf 105563922038928)) (node (lf 6912811079) (lf 927847082797678656) (lf 6912811079) (lf 6912811079)) (node (lf 15638249672) (lf 127555295510578) (lf 15638249672) (lf 15638249672))) (node (node (lf 95117487743109) (lf 837753097467224088) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292645) (lf 7600923333064909127704) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 1071972720797663268) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852433461) (lf 1153018272770555942) (lf 7852433461) (lf 7852433461))) (node (node (lf 114910844690577) (lf 864785697394393132) (lf 114910844690577) (lf 114910844690577)) (node (lf 31339638579237) (lf 1144026463994478620) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038938879508502) (lf 1044926382142177288) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1153061708850118878) (lf 1044942878038065208) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10330573028832560988180) (lf 954875282128011340) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11585104751532957909018) (lf 864785692898099244) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810637) (lf 93468018163726) (lf 1810637) (lf 1810637)) (lf 3391797))) (node (node (node (lf 84122371432583) (lf 3473785) (lf 84122371432583) (lf 84122371432583)) (node (lf 1026919682631049378) (lf 954842292282884112) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1477229061188648968) (lf 122606285029384) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16846250155) (lf 17181179966) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961376916589078724614) (lf 1143997876692082712) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11879669927) (lf 954846690329395224) (lf 11879669927) (lf 11879669927)) (node (lf 12322920488879339945998) (lf 140752455073840) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17114783975) (lf 101166478721066) (lf 17114783975) (lf 17114783975))) (node (node (lf 15944596496403) (lf 864790088998453300) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973740181) (lf 6862999530218191224862) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 78074720927756) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 15839395948) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007049) (lf 139651063988320) (lf 119309428007049) (lf 119309428007049)) (node (lf 1432179870104240158) (lf 7527109350565335220276) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1892581) (lf 114359947919380) (lf 1892581) (lf 1892581)) (lf 3522881))))) (node (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 7969822190145161576584) (lf 6862873421732043227152) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 175926223028280) (lf 7379562419573154644020) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925351) (lf 6567806583544469602324) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 1324114368157466630) (lf 810731499300290584) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128106595147913) (lf 950360685572194312) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742765) (lf 129756332032108) (lf 7315742765) (lf 7315742765))) (node (node (lf 113809185431691) (lf 107213926793244) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040468623) (lf 837756396002066460) (lf 16040468623) (lf 16040468623)) (node (lf 131405532684431) (lf 122609506648120) (lf 131405532684431) (lf 131405532684431)) (node (lf 206716105818168) (lf 15570649130) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 29139004497941) (lf 954870335466537012) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 7822230222052832739358) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 1153002877862707212) (lf 6510288969) (lf 6510288969)) (node (lf 3293455) (lf 15973810286) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3440975) (lf 872488965) (lf 872488965)) (node (lf 1279072873654468628) (lf 79171279880208) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630403) (lf 1144013269855109172) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 134150351650836) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 878296495001272336) (lf 11476770955) (lf 11476770955)) (node (lf 1333096279248764936) (lf 7822131139562495524888) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 1663051) (lf 14161182740) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 6789194542823244169252) (lf 7449927759) (lf 7449927759))) (node (node (lf 9346855575561) (lf 10939531292) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477613) (lf 1144008871808172060) (lf 4362477613) (lf 4362477613)) (node (lf 696403) (lf 2097375) (lf 696403) (lf 696403)) (node (lf 16846315707) (lf 13960085552) (lf 16846315707) (lf 16846315707))) (node (node (lf 810731505810817156) (lf 102265520914490) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101167016493206) (lf 7822320294045380313118) (lf 101167016493206) (lf 101167016493206)) (node (lf 1007643) (lf 936845488911941644) (lf 1007643) (lf 1007643)) (node (lf 3391773) (lf 1099008067020685420) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 999887088878010510) (lf 774698307187736592) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 125907571875973) (lf 9371900854828492554298) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257863) (lf 127554490204198) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217707533) (lf 107212048171024) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131685) (lf 810731502253277208) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285601153092) (lf 15571083424) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7852679219) (lf 129753378816036) (lf 7852679219) (lf 7852679219))) (node (node (lf 114909770817679) (lf 954849988058570782) (lf 114909770817679) (lf 114909770817679)) (node (lf 12550840499) (lf 918839882200645660) (lf 12550840499) (lf 12550840499)) (node (lf 9002984002601856041108) (lf 792721504474628104) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69827243728959) (lf 134152364916786) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 10671546515) (lf 105559559241763) (lf 10671546515) (lf 10671546515)) (node (lf 466969) (lf 7822230229749414133804) (lf 466969) (lf 466969)) (node (lf 2056347) (lf 140751448145932) (lf 2056347) (lf 2056347)) (lf 3424553))) (node (node (node (lf 7305658333200028598407) (lf 3441009) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351843) (lf 7527136352371890192400) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 954873078608461896) (lf 13490512007) (lf 13490512007)) (node (lf 7315742763) (lf 140749837697080) (lf 7315742763) (lf 7315742763))) (node (node (lf 918813498284261508) (lf 864780748853870616) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739125901) (lf 7600959361861928157208) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 14966636582) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443547861) (lf 15570616358) (lf 16443547861) (lf 16443547861))) (node (node (lf 7674638256168252850312) (lf 94564442800163) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64324987412501) (lf 1144030862041055260) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777815) (lf 1153018270757289992) (lf 1777815) (lf 1777815)) (node (lf 3195139) (lf 140753059119160) (lf 3195139) (lf 3195139))) (node (node (lf 88520954929289) (lf 1144026468625399884) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001260109995) (lf 7822338316140471222316) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 107761669537806) (lf 1827023) (lf 1827023)) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 1946378259) (lf 7822104113566684741648) (lf 1946378259) (lf 1946378259)) (node (lf 106115288670369) (lf 864790090944610356) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990891) (lf 6789194534027151147028) (lf 1990891) (lf 1990891))) (node (node (lf 900799099506311300) (lf 3441023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15503515783) (lf 918817891967795224) (lf 15503515783) (lf 15503515783)) (node (lf 128107668906181) (lf 122604673810440) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726093) (lf 130857454272622) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671497359) (lf 102265520603164) (lf 10671497359) (lf 10671497359)) (node (lf 16040386703) (lf 927828389891653660) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125265038) (lf 14966882372) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056315) (lf 127554757836842) (lf 2056315) (lf 2056315))) (node (node (lf 46731190509573) (lf 1144013272338382900) (lf 46731190509573) (lf 46731190509573)) (node (lf 828761849185206420) (lf 7379535385880762466334) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5973286937) (lf 882793497290637324) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 17181802604) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 1302559) (lf 6862900443329807499280) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 7822284280641524072506) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241477) (lf 9003074038853966594068) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 837759150552727568) (lf 13624270987) (lf 13624270987)) (node (lf 10994736873683535806474) (lf 6862963498122637312024) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7181295691) (lf 122606553661476) (lf 7181295691) (lf 7181295691)) (node (lf 16040943823) (lf 1044931881579446308) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035244958226898321416) (lf 139646432993308) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 401425) (lf 927840484519739420) (lf 401425) (lf 401425)) (node (lf 1728659) (lf 140751649931332) (lf 1728659) (lf 1728659)) (node (lf 16846332141) (lf 17181311024) (lf 16846332141) (lf 16846332141))) (node (node (lf 954862087049461892) (lf 1144021520219095098) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135252279607446) (lf 918821191845249054) (lf 135252279607446) (lf 135252279607446)) (node (lf 1810635) (lf 101164465455116) (lf 1810635) (lf 1810635)) (lf 3522845))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 106113677910161) (lf 7527082309176361648144) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172896167502018) (lf 7822320312737077985344) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 11812470832) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 89620398440472) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 7527109335172172431384) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285601103884) (lf 1004403882979688484) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846315699) (lf 127557308809252) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697043081) (lf 89620801650718) (lf 114908697043081) (lf 114908697043081)) (node (lf 133603213615283) (lf 1144019866924613660) (lf 133603213615283) (lf 133603213615283)) (node (lf 729111) (lf 127554087354376) (lf 729111) (lf 729111)) (node (lf 14093884494345342271550) (lf 107764488110136) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1237127) (lf 1144019869408149568) (lf 1237127) (lf 1237127)) (node (lf 106115288703129) (lf 7822257251347178405932) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321741) (lf 765699907113009166) (lf 6510321741) (lf 6510321741)) (lf 3244331))) (node (node (node (lf 1140924421) (lf 3539313) (lf 1140924421) (lf 1140924421)) (node (lf 1351717) (lf 9371810759746200797200) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 954875277631717452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 1900704) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401540) (lf 918841536568459288) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739076749) (lf 7600977376260437671960) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1004403883784994864) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1103514964915290292) (lf 140751448358950) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10134659219) (lf 1144021519279570988) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 7084324430306089467934) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827015) (lf 13959757832) (lf 1827015) (lf 1827015)) (node (lf 3293443) (lf 16375513150) (lf 3293443) (lf 3293443))) (node (node (lf 101715631349909) (lf 116559172075604) (lf 101715631349909) (lf 101715631349909)) (node (lf 137451504222362) (lf 927836087681400876) (lf 137451504222362) (lf 137451504222362)) (node (lf 1585320401457348696) (lf 17181032462) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326271)))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (node (lf 10671579283) (lf 774698303697944592) (lf 10671579283) (lf 10671579283)) (node (lf 106115221553312) (lf 7822338320538517733428) (lf 106115221553312) (lf 106115221553312)) (node (lf 1990819) (lf 101165002326036) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 878285499884830736) (lf 1138699) (lf 1138699)) (node (lf 3825606695) (lf 1143997876691763224) (lf 3825606695) (lf 3825606695)) (node (lf 128107132035209) (lf 14161117196) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676909) (lf 1099009161700474990) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124955787) (lf 107215269134364) (lf 113810124955787) (lf 113810124955787)) (node (lf 130853696258190) (lf 810742494416699420) (lf 130853696258190) (lf 130853696258190)) (node (lf 114912858284177) (lf 1900767) (lf 114912858284177) (lf 114912858284177)) (node (lf 8255266875) (lf 101166881374256) (lf 8255266875) (lf 8255266875))) (node (node (lf 83418980840614172431630340) (lf 864793393975787578) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098979476296204436) (lf 837756398552432670) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14564270233) (lf 1098966279404814348) (lf 14564270233) (lf 14564270233)) (node (lf 3277077) (lf 127557309071428) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 7600770206279531741200) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 900822186498523194) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 11007164452) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 864770297789153296) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 7822194189957278826520) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 116010826072120) (lf 15772262603) (lf 15772262603)) (node (lf 17114718415) (lf 936849888569131044) (lf 17114718415) (lf 17114718415))) (node (node (lf 1225005488064790536) (lf 837756396002107422) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 12953460881) (lf 864793387331960860) (lf 12953460881) (lf 12953460881)) (node (lf 102762089264516544363790356) (lf 17181769951) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443613405) (lf 127557308907568) (lf 16443613405) (lf 16443613405))) (node (node (lf 2080579607) (lf 900827140743299136) (lf 2080579607) (lf 2080579607)) (node (lf 35737953542169) (lf 954849988864278558) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 13959790604) (lf 1827019) (lf 1827019)) (lf 3473695))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (node (lf 105563922088088) (lf 7084387473004291375120) (lf 105563922088088) (lf 105563922088088)) (node (lf 8412670172895966150788) (lf 918839883542921280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638249700) (lf 140749300826160) (lf 15638249700) (lf 15638249700))) (node (node (lf 95117487743115) (lf 810731499300347928) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926672416781) (lf 9371783742546483036184) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 122609506484260) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679221) (lf 96768163708966) (lf 7852679221) (lf 7852679221))) (node (node (lf 97317584773257) (lf 810742494416699427) (lf 97317584773257) (lf 97317584773257)) (node (lf 133603213598867) (lf 1144024264971190300) (lf 133603213598867) (lf 133603213598867)) (node (lf 974919) (lf 1044925282630533128) (lf 974919) (lf 974919)) (node (lf 141304358953199) (lf 134152767569976) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 31337759285257) (lf 109964249792584) (lf 31337759285257) (lf 31337759285257)) (node (lf 67624193450027) (lf 7527136367765052981292) (lf 67624193450027) (lf 67624193450027)) (node (lf 6241755165) (lf 127554087403534) (lf 6241755165) (lf 6241755165)) (lf 3391789))) (node (node (node (lf 4899086345) (lf 3408249) (lf 4899086345) (lf 4899086345)) (node (lf 125906229502117) (lf 918813495263854608) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101460469257547055112) (lf 9371900865823608832078) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16846282987) (lf 2097312) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789811215) (lf 89620398997528) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062946280693907596) (lf 7822347312344609701912) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 122609506582576) (lf 1695823) (lf 1695823)) (node (lf 974951) (lf 6789203553321033809962) (lf 974951) (lf 974951))) (node (node (lf 12013756563) (lf 878304193998700596) (lf 12013756563) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 7822194193255813709854) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1630359) (lf 127557308579848) (lf 1630359) (lf 1630359)) (node (lf 3547567) (lf 129755526299716) (lf 3547567) (lf 3547567))) (node (node (lf 101715631349897) (lf 1144030862041055299) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956091) (lf 1144008871808598060) (lf 69823350956091) (lf 69823350956091)) (node (lf 876645) (lf 828750302298963988) (lf 876645) (lf 876645)) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3490125) (lf 1335443) (lf 1335443)) (node (lf 12550627467) (lf 900799095143366672) (lf 12550627467) (lf 12550627467)) (node (lf 1153027619828400288) (lf 927840485727911988) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7852630117) (lf 13959856148) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885804043) (lf 711647908310794256) (lf 2885804043) (lf 2885804043)) (node (lf 3288637449) (lf 7084261376612771282968) (lf 3288637449) (lf 3288637449)) (node (lf 8560226109437932765320) (lf 122606285078542) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 1044926384021225508) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 112163272884252) (lf 13892706439) (lf 13892706439)) (node (lf 4362477613) (lf 918828887084204060) (lf 4362477613) (lf 4362477613)) (node (lf 941365585509941392) (lf 15973638254) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056379) (lf 8707691961886615994416) (lf 2056379) (lf 2056379))) (node (node (lf 99516071190661) (lf 918841538850160698) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416508055) (lf 7600923336363444011038) (lf 12416508055) (lf 12416508055)) (node (lf 761883) (lf 93467883945996) (lf 761883) (lf 761883)) (node (lf 3473689) (lf 130857454665838) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 88521357582479) (lf 6641602564839673528336) (lf 88521357582479) (lf 88521357582479)) (node (lf 125907840344261) (lf 9371864826031473524794) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 140748495519780) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217674763) (lf 954870333050617872) (lf 42334217674763) (lf 42334217674763)) (node (lf 12550758539) (lf 7084360455804573614104) (lf 12550758539) (lf 12550758539)) (node (lf 8634004080183119200394) (lf 116011631378500) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 202317522370608) (lf 11006361636) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 114908697059469) (lf 878307491057238046) (lf 114908697059469) (lf 114908697059469)) (node (lf 63225878454323) (lf 954865381221548060) (lf 63225878454323) (lf 63225878454323)) (node (lf 134704470204565) (lf 76974940848136) (lf 134704470204565) (lf 134704470204565)) (node (lf 140754267504860) (lf 101167015591986) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10268893331) (lf 954868679756480547) (lf 10268893331) (lf 10268893331)) (node (lf 3825639449) (lf 7084360466799689891884) (lf 3825639449) (lf 3825639449)) (node (lf 2056403) (lf 17181016076) (lf 2056403) (lf 2056403)) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (node (lf 303139) (lf 7822257235954015617040) (lf 303139) (lf 303139)) (node (lf 4899528711) (lf 954868680561950784) (lf 4899528711) (lf 4899528711)) (node (lf 15638233288) (lf 12349341752) (lf 15638233288) (lf 15638233288))) (node (node (lf 112709673787525) (lf 837759151089598488) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292621) (lf 7822284261949826400280) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960662733) (lf 140752454975524) (lf 130306960662733) (lf 130306960662733)) (node (lf 13724904574675183108148) (lf 101166210285606) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6493974569610265067656) (lf 878307491996762156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 31339638579221) (lf 954876376337989660) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777875) (lf 1153012773199069192) (lf 1777875) (lf 1777875)) (node (lf 1148555360443678942) (lf 127557308973112) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10330573028832560988168) (lf 954875284275494988) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11585104751532957843482) (lf 9371810775139363586092) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 794719) (lf 96766553096206) (lf 794719) (lf 794719)) (lf 3424565))) (node (node (node (lf 110510650499207) (lf 3506553) (lf 110510650499207) (lf 110510650499207)) (node (lf 1026915284114751620) (lf 9371900831738748370960) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 950349690455752712) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772246187) (lf 114362363936836) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593089371192508422) (lf 1144021517937393688) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879669903) (lf 9371900836136794882072) (lf 11879669903) (lf 11879669903)) (node (lf 12322920488879339913230) (lf 14161428530) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2089207) (lf 8707691958588081111082) (lf 2089207) (lf 2089207))) (node (node (lf 29139004465171) (lf 878307492533633076) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025331) (lf 7084360459103108497438) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510288981) (lf 936826797213990924) (lf 6510288981) (lf 6510288981)) (node (lf 3293453) (lf 15973613678) (lf 3293453) (lf 3293453))) (node (node (lf 6789122479188201341064) (lf 684626310076760080) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1432213955031851066) (lf 7600896326860307644468) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1925349) (lf 127554087452692) (lf 1925349) (lf 1925349)) (lf 3547567))))) (node (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 7969822190145161560200) (lf 7084234350616960499728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 175926223028272) (lf 7527136372163099492404) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990887) (lf 6789167512429386874900) (lf 1990887) (lf 1990887))) (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 1368199) (lf 837753097467166744) (lf 1368199) (lf 1368199)) (node (lf 119311039013061) (lf 1004403881100640264) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693613) (lf 130855843659886) (lf 7315693613) (lf 7315693613))) (node (node (lf 87420906365063) (lf 98966985670684) (lf 87420906365063) (lf 87420906365063)) (node (lf 11476983951) (lf 864777994168942620) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297862) (lf 127558315606072) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1693418338862694456) (lf 129753781469226) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 46731190542357) (lf 98966986031156) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 810734800788160542) (lf 134702591025317) (lf 134702591025317)) (node (lf 794713) (lf 747685508469276684) (lf 794713) (lf 794713)) (node (lf 3375377) (lf 2097384) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 4630585349) (lf 4630585349)) (node (lf 1279072873654468620) (lf 1143993478645252112) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1663171) (lf 7379562422871689527354) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 17181081620) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 810737552788455440) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 711652310450946072) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 14966489108) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 96768029491236) (lf 8523735119) (lf 8523735119))) (node (node (lf 26939175854093) (lf 13087014940) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288702993) (lf 837768490630152220) (lf 3288702993) (lf 3288702993)) (node (lf 1745107) (lf 122608700391486) (lf 1745107) (lf 1745107)) (node (lf 16846250171) (lf 15570698288) (lf 16846250171) (lf 16846250171))) (node (node (lf 954846693886673028) (lf 107214866743354) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135252279705766) (lf 900806793335734302) (lf 135252279705766) (lf 135252279705766)) (node (lf 104576584825608356753915930) (lf 8707655913298387664908) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3440925) (lf 140753327947884) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 999886538786652302) (lf 9371720687753653223440) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377247941) (lf 1144016568389992506) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 140748629737510) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 1144003925214478352) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 9371756720948718764056) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249052438445024641036) (lf 134154579869812) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577896691) (lf 134151425392676) (lf 16577896691) (lf 16577896691))) (node (node (lf 114910844559503) (lf 954852741804097566) (lf 114910844559503) (lf 114910844559503)) (node (lf 12148170899) (lf 927847081589604380) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 828750301493657608) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902529118) (lf 17181327410) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237139) (lf 105564055797824) (lf 1237139) (lf 1237139)) (node (lf 12953526453) (lf 810742497369554988) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 1062977064804384780) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522857))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 1368227) (lf 7600923328666862616592) (lf 1368227) (lf 1368227)) (node (lf 15503843527) (lf 9371900862525073948744) (lf 15503843527) (lf 15503843527)) (node (lf 7449960523) (lf 1310782) (lf 7449960523) (lf 7449960523))) (node (node (lf 7527046280383705464964) (lf 864774695835664408) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 7822320290746845429784) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 14161362986) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443547829) (lf 129753513033766) (lf 16443547829) (lf 16443547829))) (node (node (lf 7674638256168252833928) (lf 94568939520044) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339638464533) (lf 139646433230876) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728711) (lf 101164197019656) (lf 1728711) (lf 1728711)) (node (lf 3227907) (lf 9003074058645175894072) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349911) (lf 954876383787122766) (lf 101715631349911) (lf 101715631349911)) (node (lf 102816283967642) (lf 918828888426643500) (lf 102816283967642) (lf 102816283967642)) (node (lf 2089183) (lf 13959806990) (lf 2089183) (lf 2089183)) (lf 3211583)))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 1138823) (lf 1138823)) (node (lf 1946378251) (lf 684626314640162832) (lf 1946378251) (lf 1946378251)) (node (lf 141300197695665) (lf 9371810779537410097204) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925315) (lf 96766955749396) (lf 1925315) (lf 1925315))) (node (node (lf 900803497552822404) (lf 3473791) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288653861) (lf 927825091356753944) (lf 3288653861) (lf 3288653861)) (node (lf 119310502109321) (lf 127557509906440) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726061) (lf 134155989155956) (lf 15906726061) (lf 15906726061))) (node (node (lf 113810124972175) (lf 102259078152220) (lf 113810124972175) (lf 113810124972175)) (node (lf 96768433111182) (lf 954849988058529820) (lf 96768433111182) (lf 96768433111182)) (node (lf 8781650092016033906830) (lf 1728720) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523833451) (lf 1044942877098541098) (lf 8523833451) (lf 8523833451))) (node (node (lf 46732801187861) (lf 1144013269854871604) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319140) (lf 7527109338470707314718) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 729113) (lf 114359947853836) (lf 729113) (lf 729113)) (node (lf 3522833) (lf 17181818990) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 34636696838159) (lf 7084261372214724771856) (lf 34636696838159) (lf 34636696838159)) (node (lf 46734143692805) (lf 864793389479493690) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241445) (lf 747687708834709540) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 837748700024881168) (lf 11476885643) (lf 11476885643)) (node (lf 10994736881380117200906) (lf 7084324427007554584600) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302214667) (lf 116009618112550) (lf 5302214667) (lf 5302214667)) (node (lf 140203773452495) (lf 1153018272636338212) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1224988445433233416) (lf 139651063988252) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362477585) (lf 954862082686615580) (lf 4362477585) (lf 4362477585)) (node (lf 1744981) (lf 15570985168) (lf 1744981) (lf 1744981)) (node (lf 17248985325) (lf 127555160490032) (lf 17248985325) (lf 17248985325))) (node (node (lf 954862087250813060) (lf 900825483422728227) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135251876954262) (lf 9371864810638310735902) (lf 135251876954262) (lf 135251876954262)) (node (lf 2056413) (lf 936849886958518284) (lf 2056413) (lf 2056413)) (lf 3359007))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 106113677861009) (lf 7822230214356251344912) (lf 106113677861009) (lf 106113677861009)) (node (lf 7822338331541218279556) (lf 900825485033406528) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 114361021759536) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136398098442) (lf 83567380234264) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926403964941) (lf 7600896311467144855576) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082885) (lf 14161313828) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224480056519836713138) (lf 140751448342564) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97317584773261) (lf 107212987695134) (lf 97317584773261) (lf 97317584773261)) (node (lf 12550824083) (lf 927851479636181020) (lf 12550824083) (lf 12550824083)) (node (lf 680007) (lf 1062937482117349384) (lf 680007) (lf 680007)) (node (lf 115457101795695841518534718) (lf 13960151096) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1253401) (lf 1144021520621748288) (lf 1253401) (lf 1253401)) (node (lf 105565532881048) (lf 837764095133827116) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510321693) (lf 792721504877281294) (lf 6510321693) (lf 6510321693)) (lf 3260715))) (node (node (node (lf 4899020805) (lf 3277173) (lf 4899020805) (lf 4899020805)) (node (lf 3557138469) (lf 7822320286348798918672) (lf 3557138469) (lf 3557138469)) (node (lf 1646665) (lf 9371900864724097204300) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 15839002732) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 927848735823216664) (lf 1171471) (lf 1171471)) (node (lf 792728653582860428) (lf 7822338305145354944536) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132620) (lf 14161412144) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023543) (lf 140753058971686) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 837768490630152227) (lf 10403094675) (lf 10403094675)) (node (lf 11363446580124630417428) (lf 7379472335485979164702) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2023647) (lf 15570370568) (lf 2023647) (lf 2023647)) (node (lf 3326211) (lf 2097214) (lf 3326211) (lf 3326211))) (node (node (lf 119307817394325) (lf 116561319559252) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126002723126591642) (lf 9371873825534146887724) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457348696) (lf 127557308629006) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3244363) (lf 1204363) (lf 1204363)) (node (lf 10671579275) (lf 810727101253779472) (lf 10671579275) (lf 10671579275)) (node (lf 140750441873584) (lf 918833286473154612) (lf 140750441873584) (lf 140750441873584)) (node (lf 1597603) (lf 1044936278552281108) (lf 1597603) (lf 1597603))) (node (node (lf 1006739467) (lf 89619861569552) (lf 1006739467) (lf 1006739467)) (node (lf 3288653833) (lf 6346391613663047041048) (lf 3288653833) (lf 3288653833)) (node (lf 128107668906121) (lf 14966423564) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307497500845) (lf 140753461575790) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13892706443) (lf 109962102112284) (lf 13892706443) (lf 13892706443)) (node (lf 130853696225422) (lf 837764092583575580) (lf 130853696225422) (lf 130853696225422)) (node (lf 114912724066449) (lf 15838576723) (lf 114912724066449) (lf 114912724066449)) (node (lf 2089211) (lf 7231952435987167510576) (lf 2089211) (lf 2089211))) (node (node (lf 99516071190675) (lf 864793387533336634) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416606375) (lf 9371783745845017919518) (lf 12416606375) (lf 12416606375)) (node (lf 119311240331416) (lf 140748226920460) (lf 119311240331416) (lf 119311240331416)) (node (lf 3375385) (lf 140751448604740) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 10551960982613777367054) (lf 7822131135164449013776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 9371846811632964010042) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 882795697656070180) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559947) (lf 878307490117713936) (lf 15944059559947) (lf 15944059559947)) (node (lf 102815948431499) (lf 774702705234247704) (lf 102815948431499) (lf 102815948431499)) (node (lf 13758980235) (lf 1728672) (lf 13758980235) (lf 13758980235)) (node (lf 1144045712696983758) (lf 1044936279626022948) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 79724190736521) (lf 837759151492251678) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766673) (lf 900822184887795740) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632852) (lf 140753327775852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058959936815324) (lf 140751448440880) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1677910023) (lf 918839888039215168) (lf 1677910023) (lf 1677910023)) (node (lf 4362543157) (lf 9371900839435329765406) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 15570403340) (lf 2056415) (lf 2056415)) (lf 3490079))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (node (lf 105563922088080) (lf 7379535378184181071888) (lf 105563922088080) (lf 105563922088080)) (node (lf 1630279) (lf 9371864829330008408128) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 828760198708920370) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112709673787531) (lf 810731500307120152) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403915789) (lf 7379562404179991855128) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 127558315442212) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852564565) (lf 936845490656772134) (lf 7852564565) (lf 7852564565))) (node (node (lf 114909770817673) (lf 810742495423397932) (lf 114909770817673) (lf 114909770817673)) (node (lf 8929061900174174208146) (lf 954875276826345500) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 581655) (lf 1153011673687425032) (lf 581655) (lf 581655)) (node (lf 1153061709118619870) (lf 17181376568) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10330428896601853558792) (lf 1144024269602144328) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11584834533905444192282) (lf 7600923344060025405484) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832804045) (lf 140748226936846) (lf 14832804045) (lf 14832804045)) (lf 3277107))) (node (node (node (lf 4899151881) (lf 3424633) (lf 4899151881) (lf 4899151881)) (node (lf 125906229436549) (lf 9371864802941729341456) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101460469257547055112) (lf 1144027563506270286) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040943819) (lf 13959954494) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789794827) (lf 107212585041944) (lf 43432789794827) (lf 43432789794827)) (node (lf 1062944631225090188) (lf 927825092565123096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920488879339946054) (lf 127558315540528) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17114783987) (lf 97867943788586) (lf 17114783987) (lf 17114783987))) (node (node (lf 7748434236364146507923) (lf 864790088797028387) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741415444) (lf 774706003769131038) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2023575) (lf 140753058725896) (lf 2023575) (lf 2023575)) (node (lf 3227913) (lf 17181474884) (lf 3227913) (lf 3227913))) (node (node (lf 119307817394313) (lf 1144030866671910996) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956063) (lf 7084387492795500675124) (lf 69823350956063) (lf 69823350956063)) (node (lf 876611) (lf 10738630676) (lf 876611) (lf 876611)) (lf 3473729)))) (node (node (node (node (lf 1597587) (lf 3539277) (lf 1597587) (lf 1597587)) (node (lf 837756402512576650) (lf 918813493921284112) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 565315) (lf 9371873829932193398836) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 15570468884) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033287691) (lf 734173610343907344) (lf 5033287691) (lf 5033287691)) (node (lf 3825508361) (lf 7379409281792660979736) (lf 3825508361) (lf 3825508361)) (node (lf 8560262138234951729288) (lf 14161133582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8523735147) (lf 1153012775078117412) (lf 8523735147) (lf 8523735147))) (node (node (lf 13892837519) (lf 113262784528412) (lf 13892837519) (lf 13892837519)) (node (lf 3288702993) (lf 927836086473162780) (lf 3288702993) (lf 3288702993)) (node (lf 114912791199888) (lf 16376291444) (lf 114912791199888) (lf 114912791199888)) (node (lf 17114816755) (lf 1153022671488221232) (lf 17114816755) (lf 17114816755))) (node (node (lf 117108257235077) (lf 927848738104918074) (lf 117108257235077) (lf 117108257235077)) (node (lf 16577405095) (lf 7822284265248361283614) (lf 16577405095) (lf 16577405095)) (node (lf 1007699) (lf 765688906628022284) (lf 1007699) (lf 1007699)) (node (lf 3490073) (lf 17181769936) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 8191075032088930599054) (lf 6862963493724590800912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 112713432342661) (lf 7822347331036307374138) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 828753601639153702) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944059559941) (lf 79171279937552) (lf 15944059559941) (lf 15944059559941)) (node (lf 15772115115) (lf 7527082313574408159256) (lf 15772115115) (lf 15772115115)) (node (lf 1679437) (lf 14161674400) (lf 1679437) (lf 1679437)) (node (lf 202317522370608) (lf 107763145932836) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 88520417992841) (lf 900827138461597726) (lf 88520417992841) (lf 88520417992841)) (node (lf 11289668610479358230546) (lf 102261024309276) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 9003002018649834406084) (lf 720654014831771656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 137455329968348) (lf 8707691962986127622194) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10671562903) (lf 954868685058244672) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 7379508371979579588652) (lf 4362543129) (lf 4362543129)) (node (lf 1728667) (lf 1153029266142167052) (lf 1728667) (lf 1728667)) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 319523) (lf 837748701971038224) (lf 319523) (lf 319523)) (node (lf 6912860231) (lf 9371900858127027437632) (lf 6912860231) (lf 6912860231)) (node (lf 1925227) (lf 101165807681592) (lf 1925227) (lf 1925227))) (node (node (lf 112711552868493) (lf 837753098071392280) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577771) (lf 864774697781821464) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301325) (lf 1004399485067329574) (lf 121510062301325) (lf 121510062301325)) (node (lf 16443662549) (lf 936849888703348774) (lf 16443662549) (lf 16443662549))) (node (node (lf 7674566190327676371080) (lf 927848737165393964) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325255864371) (lf 113256140750876) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827033) (lf 6789194527430081380360) (lf 1827033) (lf 1827033)) (node (lf 17249067201) (lf 1062963873617641528) (lf 17249067201) (lf 17249067201))) (node (node (lf 10330573028832560971784) (lf 112163273048140) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11585104749883086422042) (lf 7822320301741961707564) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 778319) (lf 936845489046159374) (lf 778319) (lf 778319)) (lf 3522869))) (node (node (node (lf 110511187370119) (lf 3539321) (lf 110511187370119) (lf 110511187370119)) (node (lf 1026919682161262724) (lf 1143993478645809168) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147973) (lf 1004392885984198664) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 127556503470148) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961593097067773902854) (lf 89620801110044) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16040468651) (lf 1143997876692320280) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644899552838074382) (lf 14161477688) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023655) (lf 9002839863767970807850) (lf 2023655) (lf 2023655))) (node (node (lf 46731190509587) (lf 900827139937992756) (lf 46731190509587) (lf 46731190509587)) (node (lf 99517816152213) (lf 7379508364282998194206) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 720657313635139596) (lf 5973385289) (lf 5973385289)) (node (lf 3326221) (lf 16376266868) (lf 3326221) (lf 3326221))) (node (node (lf 7969714099905612644488) (lf 5829855753602429288464) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1432213954964701214) (lf 7822257255745224917044) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1990885) (lf 1071944682177413140) (lf 1990885) (lf 1990885)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p44720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec436d9098a2a342ac4394837911220dc2ad514f8dee1bec30c514d8b26150a8a5c6d10e0d451e43c9146a293196c7315147908e17ba3fdc7fd0ff54516447882790d2209a8a1c7170ead450603981dca27f1ba42ec873aa27b0cbc205513b830e076a89cc5870b9e17ba89bc1a10a8544d62c58708a2633fac8985133868a0e42898c3eb07da0d44850512f8c8e195a896c0a7004144ae2aa8478a25306141125127866a105a892c62f04f5448e1008205006e44862f4912100a60912890c5e9217241b410a8020a23f16142f6511d82223f4a88dc5cf0bd54466086825aa22f1a7418a50cd8fe21fe4444884d0f5e212c8668232a22b17ac0da884f04661ee63fe87b8a227397473983691c6944462e2873aa21f173c2c485eb03b64436423910b90f21e6a845c8892115442638e873aa20f1fc43fc8889109a1ebc42582330b3a17ba83cd079046541d683a8886a20b17a47d9506f8bd241ba85dd0bb0f5d440e390871f0c31440601e81a5002e03aa87fc52b0e3e1b3a87ec5e70e461d7287dc10f0a1143de29390f6a1f3115c2bc50f78bae150a7a7cf4f06ce3b0287ac5270a8543ce21d853ea1e3144c25984eaa1df129427850ed816a089a875c227016a0572874c17903b5439e293853ea1cb213442550e384220892870c1db21bf089486ed0810f313f167e281da812706d484b40918122001404950db8bce1d5a86cc7af21af22243f88406a1ab1904869c6290cad43463ae90cf8d3a1b02866c54d0bdd432e1a29072a1933d1c7648e2706b607b47ab50c78d561ac430c50c586120f9a861c1871063149441850c1868a0f9a85fc0ef1f9213f41048557046142f61a283eaa16b178485a50bb9112210a845c5e1211542e62f490b78396090285ac5ef10862224845c7af110e422a859c217020208fa847c5830a4a423a858c405215f212c42687f8a15b210c855c889110d42a61a283a8a14f04941115093831e424a84fc5e9213d42964218fb0a1470a24850c2bf0c31427e0e58fb2a13b0a241d7509b8e92221c44487f1080942667f28536a12f178c1f98213046542564228fb0a127174c848c5250afa14dc7f28fb0a11f14dc0ed908d905e22143cc508b846615643a448318a6e20c443c90898f4e0892843c1c30401421607a81328f6f21343db50839fb20892840c8850f4941fe0338132a0fb1c1c83dc84b109a21f283cc40520ef1ebc83ac8890fe141ce0e190718dfa0ea2837c1bf1f6541b610b8240a0d7175c21d8540a0d30f0c2c781dc8c9f193c3268578a0cf1c8c832c6fd0ead418e01e80eaa0c30ad430c505f90fa1e7e426879ea0bb029407147ed87fa201c3f787eca0b70a2481350598c521a6a155c25d07a60b3415550578ce6029417282c081db02bc2e340e981d2001c07647eb8fd6217c3e750558c52414e3238654a0a317f43028654a09b09ac826504f8cd2412a826c17107064022825c09d0559412620f84c30871411e80887ba900b2104402504581d6410e26b84e70b8d410623184a0a07f05c481ec03d034940ee332868aa073190c30c503788ca008281ac09901a140ce20f8531086d40c604b8127019140be3228654a05b16442bc502b8c521952814c0450a7a06b2813c62b0ca9409610e821b0041408e35686188ec71d8c001502184360faa3b2c7650005407e438885888ab108c2728454a03b107c3118531087121be2c8854290bb138c26a85c68f4307743bac7750f411d062e084ee8e731ce42d7874090af108c22a46dd883e10e436e880310be21ba3e4c7c911021ffa3b8c77110b91f0e13280470c7609fa3b4c6410ca919c63b487c28a0b17e43b8885680bf109402f85050c9211b2155c665055519be33786710b8d406e30c8021051a186401086ff039a0eb280cc017056e0d5a3ebc099058e0aa23e5c8830f950cfe0b5833e8ed71dac3eb5017a0221de280ac423008e18ec22850138846011c31d8452a02322043e4500f8ce61a6a279c565075913b627985ad09d91df6420877ca01b1dec805c871100140263658356850b097c142500784ca011c31d827ca00b14c455a47bd90e21ef2801c621005e09c2800c67d01620b02429c76910a617e27ffc8890f5d3ff631686529ff718cc39b4ff98d960e043764ff79d860db470f4ff58c5e194a7f9c0b10b8d3fc63798709081221dc43c87f4901f21ec32ec869101d196e32e85fb0cb53fbe1478d549f9b17947e6448d814a0b74071447f891a11fc2bc4fed8cea1ada7f5c7270e4a186233bcfc1048e128e10b8020893b128c2b0849c8ceb19dc33a85c69fd316541014fe78b2a08127f2c8451fc722144174fe1842e02ca7efc2231fbb20c443c87a69fb7173c11185ed1fb31e9444288449faf129c2634fd58976143a414c5e70af21d442e347738ee620a22a9c5590aa61d227e9c5e508c212cc28885089fa31c747e7c2b107d93f36230850c9f971c7439f4fc98bce1bf4391875d1f8f0c2c1f64fc58f5e22243cb4fc38bc6084c388823507d31d243db884d1121081e33e85c683fb081c2b281fc87cf0fa42e283e69f83071410a82469f7f18ac3294fbd876e10127ddc68d0d2618627dcc32f1f6f030c0984fb58d1e1a5430c4fb3843209027d8c5dd0afa172c2f74faf848208540d24fad8bba16242f945eb8b1217aa053c0a3014e171a7d5c03d01c9) (q (ReplayFast.packedGroup 6 0x1b6c84752378ba6061c847523580ea04d28b6c5e322d948ce3f8840a8f5f178c20487f10fea222443c87af10ee08cc914c5590e11461684087f2a1af178c1fb832b245215342a590d7230948c6195922f90c21b02916c32b07821022915c80d10f21e2a914c3f706560f047f852278ba646da912c07723bd482639f838f0722010c90451978baa465a911c87910c947fe2e991fea44309941c75211885611ca8ecc043034d474e0c78224a37f176c2ec8bd508562f62418c38f24220e422f6c18f1061150e2a185ed0bce1c7437e875d06561a741e0918b881647643fb47a590f221dc38445438a8617b48e983c112d6259c1168bf507ee1e945e391bf156e0d148f9821b043a462a8dfc3f70de60f042f181b50b1e46fc8c2518b8792462c72f47a587ee1bcc1058fbd213641e43f987f50b3615340da888510f22adc3d2882f10ee08948ff870702f22fc4368914c8edb000c420876ca43f095c73d521d8b9e082c88ac5e3222948561a291f3043608748c351378dd244da8e9c54323a617b2906c1b503b5474e2f191d2a29b149c2ec914ca40f1bbc1d450cb80e207722f6c543045a2f6c2f68255240e1d8486585cf0b0e178c2f78845110a20bc425884d10fa48342f3871d0e121c2c37786d10eba1a742e785e30bde212c426886b0e3a482e8c786baa40f161c2e785430bc617bc422884b110a2134417887d241a481c379906717b9482631a827ca40f1c748f68702a0cf179c83345ed97b6161c2e785430bc61c749048a410bda48542f7884b108e213443c887d10d61e6c9058aaf0ec20ce42f3832d196239443618e4f0cb6120c3408493240e1c0c90dc6d10e7d486629281790a6d48565208339065a39522f6ca410b0e173c2a1820b0bc6176c5ea80c30bda483e42288850f4a089a904cbdb0b0e173c2a185e31cea17bc42188451096211c4448885109a21e43d787a5105e21f43cd920f24162abc90a80870ec2179c90480870b2a082c2f1870b0e121b442ac823101de070c7f381ff079205e45de822323fe02d45ec815f0a4e14fc23e9206a42f459c0ff52158a862f6c2c385cf0bc639d42f7884710f21e6c9058aaf241e2034425884d10fa2114442882f17a61d8432d921321970ec41dd90cb1779484e661870b0e12398c368855508e610a41e48bbd23fe2f642c9853ea423010c13e520f8a86161c2e785e30bde2114442882f241b16c42ec8bd923fe47cc5de520b836a0f148e352098762070c7f352078dde48160e18578a407021c2ca9201838607fa8ffc525031e1b6c29b51fd8f3621e442385eaa3f742043c4479d88f219743ce51c990ee21e48e451f98e121a9c8fbd1d910f51e3e3fe878ea3eb222441051f38e3a42f28f8c07100ea2ac28f5c03501c5077e8f586c083af077c2a681d6a3df1bcc38451ed8da21cea8f5d0ab10c147462ee91d0a3d316942cd8224a3cf0d9411251e583b6442c3fa51e38a4a16040c786db0ba614da879c52721e541ae293906aa3c3162c03a91df88b211e28eec5dd076647428edc32b081542be2ee9139215e3ef28ecc6c123af21a443345438a8646c45bb8b6d23ab17748e9c3c123a344e48e7c32b229547361a291b4a397110429f51c98fea102a8e3c1db03ba05e40c2818700ee2ef45ec8bd310df149c2ec86e910dd47160e58fb3843217a47d991c3a232091a89dc583227544de29385d9226d470618383aca377176c39e45438a862f745fa8b790782177489c884b109a1fe48cf840b0652043452345438bc21bcc8dd83c10a862ddc2c391bd2271150e37985e10e3a08641f583ed04d6467c84f834f068a446405583c10492150c19491c112d62f1c08c82fd19de008478a81ed03ea07e47078d61031e01d45f88be10bb2110c2a051c186520f0489c914b909621343fc840a8a8729144528a3d0b0e44e408c907d10960084521884d033e149c2ec859310fa452c2a151bf911221cc38451bb97b646ec5b651bd9096213443e8708a37708642e785870de6178438e85ef1096213443e83eb068a2ef48dcc3bb0e1146de0c38224a0f3178c83c51b5879241ca8d9c527226d41de1f981b5080a41dc84b51b1843246be7e4919ea35b0fe41f4c5e107d1460e2c79182a3574574383509b8bc2426a8d4c6190042469e373819d072146961f391a386120e92371d1a107221b8c3758618a343068c0cd8020a33f17a40e58219048d46760398478a2530844894519b8aea15cc1d451998bb21cfa8cbc0c30445465625985c6a327170c2785191833200828c7c6810e7d46361ca83970725462e8c38256a0fb161c7d886db20f946261e4825aa30f070c1e483a50752158c8ad82870406067401051858f5e221c11985a50e91460e0ed905f0e0d46060c785d30db620c28bfc6a71ce145f61a2917b87ce0e9e17d83a5874a15dc1d35179a2561c0a1f4c3e90465450e37e9142a2ef196c7365175838645ce2c98200a287179c3af9142a2e316bc2d883eaa2df1bcc1fa909aa2db08cc83b8408a1c3163c2e9818721c141d683a8406a2d7179c37e87170eb945a642288850f4a173c8b3c179044945962c990f6a16f16c42d490b6a2c71bf43ae51618bba420c89c515f810e3f9a8aecfe310e9456e040807b004145661db91578db61c1a891c3cb22451f8e44287e2a2ab00d407351538d56453a84cc5250b96) (ReplayFast.packedGroup 6 0x6480c433f84c60cfa3ebc2610fad1ff612e9002846b178c11a45f38bba17ca1a0c26306810d0e1318342855b098415642a984c20aa2157c261055d10d620f8434886f107c21b4433883e10ca21cc41f087109c612e827089f3177c27c45378a4a14da299c5250a6517c62ee85f08e9317843a442318bc608c211bc5e3046d1d2e2f0874a8e8f17843a3474f8bc21d3a27fc5df09fd13f62ef84fc89ef177c27b44fb8bbe13ea3e3c7fd0f8d1f7e3fe87de902b213440a47ab909a1eaa408c84d10211d9e43887668f2721c43c9477790e21dda3b2c8830ec91e36434878c8ab721e42ad47c590f21f1240dc87910ed1f7643c87dc9033221440c47ef910a206a3edc8850fb51f5644287d48b4f22242d347e191121f823b7c7ef0edd201e3f788068f0b21043c2479590be1e522fcc8810bf112c644084b08ec722043b1478191021e022fcc8510bf120e642a85f88b4f20f42d34819907e169a2adc8390ab5205641d855a896320542584817902e12c23b7c8190961000e3b780028ecf1d9c00152658de646b638882132359447e2ee911e8467178c11952638b1217ba930c01706ad43ce2c885d721e5497e0df82408e9b17843a651cb8bb2472a836c5e920d94076018901ca09f09848274ff98c723fe2804c26b20113f562f28fd485030994140427f84ca09fa226c4230899114e21184528d9f14ac36741778a5a05da13dc26504f509f6132827c84f3099413c45478a4e151a2a0c5270a8115162938544897b109c25e444f8846113a228c42308a114262f2850888db109423642c184d20b02285c5e50a15141e2f285068a1b1794286450f8bca143a3aec5e70eb91d662f3875886af09ac1ab42458bd2091211fc5e9047d090e2f482428eb7179c3ad50ff8dee43fa82bc26920ad400613490009f8317a47e0525d837a07fa92dc03b011149660e582478bd2091a92bc3490c3149562318578a4a708c42d184f8a4a3118428a84a0a3fb16242ee91fd03b9493e01a8088a473055c04852238c0e19528e5c5270dca472a909c189247148262f284610af147fe22b8478a38f0dac1b68eb2a2370804102819922b542ce2f490b2a03f0cb43604801a03e2002406d22310192076426881c9097082c11247578bce1c8c3ab45eb8bba17ac3cdc84b108e213443c887d0f362f2a083c5dd22350406080810700412f2e2c783c500ee2f2a817c49d093618ac81745ef8bba17ba8e1d0df03ad46fe2c783c500ee45be0ee9163a0be1c228a3c345071944de1e481a122e944962f181b5046544362e9818721c542d6425884d0ff2219e1e0840a8a870994892453f8a7e0f0429f854306561c5c2f3840b0fee21a4433916297bb442c0ee4b6d82f243d22a1c53f078214fc2a18bdd16d91ebe1f990790a9a1eba2a1cbdd0a862f3a5eec53f07822f72647c71b0e32186263ec51309d12f768e8853e97b716c42e2873e97b321e44064bd7a21a075a5eac84f21c61eb63fe87ac97a717a42d891c3216d2f2e91481dc96db29045fa4aaf878229062f0871122dd25763848873110f22242f088870e91256e2e7871104220fe4417d0b5104315342a583e88a7f14fc5ed8aaf0bba0f142c7911b1096211c426887910fa1e6c3848559238d14fe5ed914716da150c5e582110b9e49345ee85e703861bf429f825714820ce41968e4f1ca232c432d84830b2a15e229fc543179608448a38b6d0b9e49345ee85870bc617bc425884d10fa1bf40e1886b1086222441087170bce256c4ae853f17ae434436086bb0d021d7435886ab105e2f4c2ca808717b231f427b84a5094e2f5428b84e91ada401c21e829d0caa3b3263ec4570aaa15e4384852b05420a6c30c8c8f0c5e31f25ecc5ab0bb615e45ea8457094e13da417c543179608448a38b6d0b9e49345ee853f17ae161c2f185ef10962134435871710fa434435d86810dfa211c43c880d108a2214417884311122084237845924a2196c23c84f7085246fc25284a717b22f5469790ef82a213a2868c6fd177b179c5de4d2f8d7613dc34090ee97b31bf42f390d124252ef634e875c8a7f150c5e58211228e2db42e7924d17ba1bf40e185e70a7e165404384610a2a12842bc849b0c5a16ec32a86af0a0d14fe2a18bcb0422451c5b685cf249a2f742c3924f0bc617bc425884d10fa1bf44238879101a21ac4228885105e1c5c2f3895b17a6196c9288429237e494c29f8bd9085647fc5ea8bbd0a2612cc1e48d2f0b8e13a427580a30e5e087c0ba92088a7f1bf40e185e70a4e164c2a0853f0af244dc0f681992012466a929d1bf24263a0c1dd8513177a2f54215924517b149462f3847308f6155438490d185424342927d1470a862f6c5b68bcb0422173c9268bdd0e2e41962f39064a49b161c38883f92169451e5ed914717ba1c5c2f485dd0b9e161c91e8a41065a17bc425884d10d6458e360869d22c543ee2f484610a2a43ea120c5e90481492e38b9242a49301d4923c42b08f549162c99136a48717a48325241816a132a8a3d1470e861d8291fc0dd004114d62928534a28f1bcc0df85e917b6161c8a38709247a290419c832d19f23cec79b865b0906165424a85791aca1bfc14f86550c5e3aba8a3c5cf0bc2451c43b523d837e092491dc5e9021a0912220c53f21e6110434d51e5830a47942054ff1865645b42a68ff0a473))) (q (ReplayFast.packedGroup 6 0x2804559811f0a1e115c2308ab123e211e29d4c3c722862ae437991d926ff1b4438148539632450c95d936926fe09349d48a4517ea0f1437981870ba646ac36d8853178e4e645e748538de625a44b281870da61b5c42993ab80e2075a429c711042217842e985250f2e1e6485585a721021d1c4298222a7534e8c95d53a7900e000a9d2c03f01c54dfe95d8b1922864dfc9d18b7717ea06d437992c9178e0f140da81870ba644ec84787970da23ffc97f91d9179d4e8e1e28fb12452211a9bfc3b1078e4e8c5bb8bf5178e06d49bf53a3830e3ec44448845036a3f8c8f18b68a74301c4099539f81560082429c0c3016e1a9c40bc6a30d3e214c40b539d8c521ce29cdc4b3023e143a9ccc3c7233e4e5e1a283a5060e0f9a9cac7ff086917e62fc87fea72711742395083830e174c841539182b613aa9c7cfd9020d4e360c385d3020e4e2e42290811095420e8418106a7131b2c37650cb878a432a9bcc4270b8d4dde03a8132a6d7213c3c78132a5772c8c5418b1926f2450c9b48b211636172c2f793771086211c40d8bd922164aec9b55387896613c29c2c577048d4e061438020a15315942b190a8a6f34de4591537f8de64b229bccb1922864de49b48a8316422c942e58fb11086211442390ab1fc6206c9b5812304a6072c9bf853703122c549c09383843247ca9bfc1cb26fe4e0658b86f30e221d1c34e86a7163e047c2309295048d4dae7ff8b2515064dac97f8b1726e24dfe59086d123b21b6c58a51d9868a47cc1c8838f02de47629bec03f05014dee3798706a6f34da48a18b2326ef2c847d8884710360ec48f78b24a6eb19b430c51fd80e20f148fe517b868a45ec20b53738d6a0c5a9b8c3c50e154dbe35a875ca61f03d498784faa6db03d411852ff84264bfa9b5ca15049a2c029b4d369156a16245f853698b0615f455b47c184e2201c3e053678d5e1aa430c535d8c6611422cfc58b0de6178425384590d4e13dc412882726ba223c2cf8746a6cb082c119536388da15e29b0c18f1c4d4d7e8ae8702a6bb206c5ec855b0e1211e40d8934987624d2240ac81510f94d6e3d193599ffe47d4989d31304614d5e7db86b909954d56298847aa6a7212c9a8cfd90bdd4d3e87285eea69b0284071534b90361c1a9a4c06704094d1e3228fbea68b070c10253438a2a4d062308506a67f0eec385533d8bae43dc2a086d10852499a99dc81b17b2499a99cc4a70b4d4cde2bb8200a66b170c27753338c6e114a998c45922714cbe2e5857d08564a62996c4530c6613ba08cc2470227044c08c8020a6574bd439f44ab895612a493a532980ea45e2993c15d09e20c6c992c6810d854c8e27e81290d814c861a886cea63f15842ba8202a63b03bc09490cf0a1d4c6e35a850ea63318ec42b53178aee081298ac82710914c4e2ab84f8a6231a9c27e84fb0aae4c3e2d18230a61b118428f530b88524c2636890e6a60f15cc28752bb80e64aea982c5c10e7d4c0e07a8850a35746ac29b53018d3a1d1a97fc3f922494bf635a8760a5f7010422852f989ee45143a3508da11a14da331c66324e941c60e59070a5ef16343688547085211ea97ac5c109e14bce05a84f0a5e31bf43ae52ef81de091a976c71721b54bae37992dca5d300440d252e7904e1ed2972cc8f0b8d48663689218a5c716240c49098a5c30ef40ed92df8ab21c1a96ec6a70e8d4b6e2ea90810fde088c96cc5a3098d4b5e01e80e2a5ab12d430c52d3a3c61b6c8d552d18df20d2436752cf8b421d1a966c5a50e914b2e15e83eca5930ef436d818923054b1e3798746a58b0f942e352c38432091a960c01703494afe010928f838e4a3a95ec00f01154aee2c4847b08f2155c2aa81d90a621c0a95cc711256f1bcc3a445038cea140c25e52b588c21422959c7170ec14ac626186bea55f12dc27552ad88b213e2955c03b089d4aa62b28246a54f12d42e35003839a400a952c11102c94a8e0da820b04614a867f28532a53f173c2f7820b10863ffc118529da15a17ba94dc0ef09f54a6629a8fe3108a17ba3b9c4f70d761dcc4355293a5261d7294bc1c500414a562e1850ea5271a7427e52918dd2151a947c34702ed4a3631b8450a51702d4077815ea51312cc28352878d3a03bc942c45909f94a0e2d184f8a50303bc118527f8bde3f9429b527d838a05da3cec79d03b949ee37490e6a4f3151c80a8394a4ef1a0439c52758eda20e2939c347004148a6885881b0b1e48a489d508da11a0762938c0a501d5499e9338702a493206c924870b085249be3688546a4db1d8c3c85253a4a60772935c0470c760a02929d10b24a549a683d85f2a4cf15542395253908e17ca926cfff108617ca924cbd9103611cc2aa8708a3cb129c86884f6a273129c27b5121868a0e9288dd1f509ed430e86180cca21f04348cf510789661422866c4d10b8d430e3b3877a963314fc58c509188c21262825c03700761502824c1cd00b215e280cc1050041400e0e380209a5f177c6974fef8bbe494a7edc5932235110629384409f870ed48f245ed8ba617b27d7c1cb224122262ee910e910b177488348838ba6430a440c5dd21991b7631186dc8cef17a433b48798bba3f6a43bc5e91f5d21c6109924c90d315fc924485f86563cea42ac5cb212121461fc8fc2909b177489c484184be412a41fc61f209120f614b8fee9077) (q (ReplayFast.packedGroup 6 0xfe449e4cd599aa341414d8cf4993b28ec1f98a608ce303d464e42858ce20a123fec7bd0ff9337e8238270999333246768ccb0522337a664d4fd19920a6c67054fd852a0a3c66654fb8a62130ca5f54f98cca0ab2a7bc2e30e7d45be0da916ea9eb34942098cb8a9af065c9474d078ade15c4a6b4c9199220a8468354f38bd2095285ec5b90b6e42f2a78c037011953be2d4855f06fe0e0487a54ed88de1462a71d4e319e14fb69f680c8851b0a341d554eb827e456c15980b2a9d3172c43854e7813a0ab2a72c5e70ec1538e2018d00a9c319a415654df82460392a6ec2551971536e02b8020a9b30f2410254d7878e0eb2a6ac20b0b9e088aa69c20304a953463798850a99f161c2f954cd8b7216dc1a283eea997483c2f854c99972531e2f4825699af335c6834cf786ce3b1a66bccf70536335aa62c38f0a7a0e32a61c48b2029530604c82aca97f27744ed80209af309346bc54bd823e467aa5dc335049e1052a5cc44709d14b962ed92e4a96f115c34e850ea96b1244316803b08a552ce0b780a9004152c62c285f2a95f2b5c8798ad8a95b15242ab85ef217608caa55c1cb049a091299dc58b267552a635394a90e8e152c2aa85ef262a13daa54c88f1122209c87284f70a9217baa53c5930102067c0ff54a58b9e42c42f754a38b0a4ed2a50cda31d4e0b5c794549f807618b42488450a93b19cc31a82e30d35526e170803f01d545463799150a933475c42454978bb2176c42b549588de194aa49c00b0032038aa48c6330c6e1ce2a47cf2d1d920b446de548d8c720e1c376548b9e0a3b0c1628f26a9133b0c6db82d11e4d521e2ed86930e7952166a68e45052638e2a41c037011d51a6a348ec8a9033b041658db4a8bf5204a2f8d9d059a3662a2fc2cf28bd52066dc8ec505963c1aa3fc6350e7151f60038017034d51ee0028011034d4f1e2c393c6a8f3006c00680eaa8ef07ac0445475807251ce31a827ca8e30f4c785546f8f1e213aa36c24b048151ae0618134a8d336f41658f0aa8cf18e413d5463a8c6031c0608a58a8b31b6ca2c5465a73a1952a31ca19018a2ce2a30cec11b6a0b44792545f85ae3a8aa2ec03f04f1516e05392d69ff717643728ffb21cd51668f1818f106a1f7c1bb54578b0e51568de85eea71f4e3c8944e31864209bc7185453814e128c071545192b2242406088a8a89f18d413d544d807a06b2115c5d5018e08a2110c2210b3a08aaa25c4fb289316642f7544782f241aaa22c5cd0bdd510e08d8115004151062078e4ca87f1b44879543d814a03929d3d3a7086d50ee0218546a873010c02385409b533cdc0a88da8a86f03dc3b152698b0e49a438453cfa79e2112a1ac58f03b550ce2d084f6a857439ca1590f4a8633ed439e542f8432094aa16d0f521ce05c4a15c045034950a62d785b107d9454638391510e8d509e38b85c6a84b1484835851ea847143428585752843170c123506b8b2241aa080c24d0201128e01e80410a810406a0a81010393505412282430392128aa0fd14f0eb54f2e08191538212008286dc03f27951d6686d91530eb148ee126923aa83b1704274541b8432090a085c46902161422a0cc60d0dd9505e72c8df706c238d2a0ac215038a090293fc5cb24fd49f610a927ca82706d49dd541185620bd2a07c5db281b1a6439e540b8d3213c2a04c5010a3d501e01a80e4a80b129c27d54038da2460a969c58125a550062c09180a7ff0ac41f353fd8e3a0faa9fdc5c10eb14fe60c28df6a52f072494b4d79821a090a40ac8150e110dce6bc8372a7ef061470053f58186175411353f3897a171a9f8c2c106161c843ae53ed8f7a1dea9f5d3eb27de4fb477953ef858a0b446ce53ed8596368a9f5cea727cb4f9475153e9858a0b4c78353e7859a3ca29f2c2c71b314f8e30386eca7c3010c9efc63905014f662c393d89f8b06d47e29124a7bb454438453db8b3617ba9ecc5810b1e2bea9ebc493090615e29eac6450c8615e29e9c71927a318e437653cf8fde132a9cec62b27394f367c88f4706c63b229e1d3c31ce54ed69da85eea79718d41768280a7931b6c2e891aaa78f1c1c83d85eea78b163c40d910b0e1215640ed53c39cb20d8c71a53c185620bba6e7c2b90c3135e63ef887e9a7f35e469f812b1b9d4efe2c38878a77b161c9a8484b8b9e212a9c5c5cf271621329ddc18511114ee61088226a76f0d148b853b5910e210a9d5c87115593f967f291e2a12b0f149d541afa10242520d4c1af001206a29d9d2d10c314ec60618878a75f061c44453ad823e3f4a9b4c07123854d7e98a84fca577174c9c58fb0a4ef1c441fc8749111a45ee40d8702a14f4d7c29b508d865a3c9a521c3c722f520b60da820b0b06061c2e9908d0a6e20b441a8fff0f5a429c11849618da249da429d2bb16324da44298ab517e2173c2f78843108e42ac5ec914317e61bcc4b08bcd12b61c445ba8747049a072c34e86a714862fac08f82470b86143c22b8461233a2f7a4b0d14317e61bcc2e785ef108e206c55a896116ea4e645e283bd0e1125864b08963156a06d48f88bc5275306141de8888a3e30f1c851c34523b20e941f386e115631b9c85148539632450c95d85d30a4a4da44298ab7157217747d886f31086211442390ab1fc6206c5ec91e315564ea4556821112b61c4454b85a70e8e0934252869d0d4e) (ReplayFast.packedGroup 6 0x1cfa90dc6812435560682581feaaff475c3fb5537836a46b2909d5370ab2484a3d7c2130f5d55e67ff90ab2af155f6191840aaaf7084c1f9916ca427174490948878de60fdc204916d0fe21694443557987ee55de95b85a5224955d67ff90ab046a169495b55738b1e0f0c384516f8b1e45baab8c81d10d52fbe5bc8bef01ea291aab7c4592a7155b67b58f0707a63d0aab5c2c10bfa0a02ab4c4250a5215e2ab3c6890d7d55962e6911eaac7179c29385d90e2e029aab0c0d501b6008292ec59303324972aafd02b0c52321aaaec3030eb9556e08482872a95556617d83acaaaf0d2c0bbc1bd02ed55562ae856b04014cde2b19336aaa707040325551a89e09ec31c8736aa9f09ac13383aaaa9b3c8c79585311c1d552e2328064aa930fdc1fa8b7aaa8f021ca889508aa8b18b442b51578b02455aaa1c5250ba22062aa0c9211246008288dc6a723f21b042a4911b10c147e637991f8a9b3070ca6c47058e0a152c38551f78db6160419591f7267d54fe08b8fd4aa7b070403f81feaa77044495ac515256954e637987110d4e4be2a9bc58f03124f22073c71d1fa20fb415e80e6aa6b116425385250ba210ac239880923ea169c27b870d177954ce0e58244aa631a9c35f552f8c16099c13486110d6e0c429f8c0ab27e1432e2c790caa6e3163c9b8552d8b0e4262a95c5850e1542ee33990baa9c7099ca7154778c561da29f7c03728ed33de1b58cf6a7cf0b149f353e5a7de4f92258c42109611dbe210876e87b318dc1ec55298c8240aaa36c1bf28d9526e052949aaa4f00e413c50a9878e42a241fc02d107d54860df9520a7c30e2c9f051cb8b22472aa92c71107ea4adaa82c71d227d0d361a690fe8fcb063c95d47b787b61f943f187b71116541286cd0d90469548e88f884923ae1b0aa90c24b220940b6293902caa3f116427b45038b8e02b4281405980b21204236551d843217a438e85db0b8d546e25392acaa331c44a545517866a059aa87c423084a182430085912a1d545619a8414aa273d4c7c583691d89544630486010ca9543e32a84989f3b145ca794f9b9f363cd435c8f9caa1b171439e550b8b9a4f1aa6ed4dd107b20f474e829d1ab5542621184250b2a127aa40d4811e05541e1988416aa0b084ca81c3f90e931d24a80c5590465107619b841ca9fb09f41ca4efd9e3a3bf41698ef09e3b0b141668f1ca9f71c7439e54f58bce14a421292058dfa48129e7c5cd094e4f3c7d854f3884610940438595093553766b18ead05263b62a64c5cb241e3ec288ac1cb075942ee16f869a99f726e421589c299c327944eb842b13ed33561e19434820b041425d850899a303040618b7087b314f422943d787b216941eb48838b06220a665c3c7082932ce2f48252995b17c485d82349927166c2d2911498ff33c4a648ce898f7320ca6e8c7b078e332263dcc9329ba332c6418c7f082231ea649d4dd1996324a63dccad18f632ca649ccdd19260a7467d4ccb99060f1c02b8c8329ba335c32384151996125466a4ccb9f7e0e540f5948288ab01043198454990753746788c8319a253742b68d291632320c66982c5208e33a485e9056990733842b68c83199609f2641c6350c72320a665c0430072332c65c54ef8b96515aa6ed4f50ada0ce465c815b1a2133961bf83ea9917322c668829319c9534e02b808898f70a7463d54cd84d20b043078020a9930b1466853ed801603aa823cd1b19e20b4c6684d298802349ea728d249a43539439e4d0d807e51ca683c14f04ad34163178d03807e09f267ad14b1f6133b61fb83f315a933862f494dc86871b141a14cd3992e33441688cf0991b00ac29f8c8c999b18bc6484ccb8ae217a42af94d2992300e413e4c878c0a1a6a641c5b70b521cfa2b6c56d06620ccca64456f8b7216dc7e7456d8ada0f1c2b685b50ade15c42d48c9119ae3324133864718fe015c1d48415068e40ac17882f9056600d40a48021011a108c24a84e901c931fe6438c7f19960a7c6414c7f85420a6c63f4c8799da333414e8c86994f12540464c918ada09cc13a8d07050e15bc2b883a906920d1ca77837f0702329c6788289082a411c2f285e70bd2006c30786550d6e324418a813f0241329e13282b505660b84171901b084616a42da84f1194e325c6908d1b29f634322b6c56d197132a60f68254991b4fb4138456d8ada0f24a79456da9e615b41e08d008adb15b42b885e90abe323449d893d1952080ca6381971a0a0a1c0848064995317a449e893b0b7207ac9478cf4991b3384a668d1519e215bc2b894fd04d60d1c68183ad05360a841438cd3191a53bc1c0837f1a0a52d44e18d29195214c469354fd8ade179c2b8855f0756099c14394fd0406065c68289151332273c4ad89caa9fb15c42b783ab050e099c2dc85e70b52157c0f5928f1a0a26644e789cb10e2108c2e58541138533d667a94c6a9c718241458020a99b0ac4a664ce18b7216dc7e785e919c2538ca6ec3c929b9338667094fca7030acc9c054fd8ade15c482394fd070e0df437386e1075e099c14486191f6a53fe15a82f0a9fb16dc2f385a929d71d8439d50478b6e15bc2b885a9075a0ea4133828906923ed439f83810dce41841784d058b7216d42b885e90abe095412b8cf50406067401082b3020603540594cf58b7216d40a494ea99c3179c2f48999139e)))) (q (q (ReplayFast.packedGroup 6 0x21bc8758b41275e3112b74d263109a3ec459c8b3d2beb1ba487950eb878606d42c38843108a211c42788491ffe47d4840910b0ff6475c90681dd02f2019c43783c3036a5bb419995f521d65a4c59c93af18715a4e28b9692a1d71c5c1e181b50b9a5ba4105823101de43acb7556ed90de1c5c1e181b52dda4ebc5e6d63517995bb658b92f1064a433ab75c717219e4bc28ccc6e923315ba62e68b3b25e21a74b73d1390aaa515a93cc5d924f143ae18d90eaa7671aac35886e923964ecab72c32b1f855b8e8b1913aab7306d4adc56e1868a0e4ab6fc65d10915b764079134a42f173c1058087242d5b3e043859529b25b3c60656db87621c22b35c7050e061bccb3556d982164092b6bc4b72d715b56b638546ada7420442556d18dfa43f41d7830907e15b3e8f196cda2ba59bab65d3ff16315b26319863121cd5b1e0bc884aad8b44e45a35089a4524222b61c03d034d20ae41587b904615b0686e920ca18b0d1487e90c5075d5afe2eb85c6a20f144c88356bd8bd62a22b5dc26f1d655ae628b843b09d54a061049280a30b101c8c28226a0eb41d4a9255578436555ab5bc10302b94cb699684eaad6b166411356b3a30a0f5e2ea80c7044d0d063b683dd07ae1f643898340a94b0fcca5247b784261edaadcc23103ba03bcadc56b18dd65abe2238546ad5b12cc28984eead5705e49e250878792421ab54c323080d5a9e2618a8cad4b189c13856a38182089ab50c69d2cad5a7e25180e48093110c82584a328720122b4ed0c725e15a361a291f307ce09a481255798b0e0fdc37981b52af2324c1f4c8432d1a0fa2b4dc7c309d9591e1138231081602d4b235699879e3992b4bc43b0b2240dc03e849aad2b43cc21d80870a2e40bab49c0df02cd436619780f521b15a461e78e60a9e30a1ca78568f896a0afc33f568d8b3a17bab45c6db0e095a261db966f06564722b43cb5703122a3296fc54d25bd5a1635a92f0ad0706d41185681a94e0ccc04395b31caa354414e8e3ca6b703d4253935b044d59fe02f8578acfb162c40d870b0aaa44d2b3dd0810fe644f2747c65b1d1d17b62c086db0bd959e604383332ac2059a2f6c20b0bd959de1e09456aceb0fcc7de440987820ca420456738de6515ab38c3f71cf559be1dd8704acdb1bf4ae8566b8776303ab34c3bb1809446e195911aaccf1e3409848338ba210ac41956658b021744299566383825792b30cff30b8d495637f9254acbf31e49228c24acbb1794230965b8a561be42bc5659a096080ab2bc6fd21f91ebe19583c10f5d20ce2c58832ac8f03bcb2356558dce1b8430c56538b164842b25c3b704260fccb25854d20f1592e1f98213076e3ef483c964b0fe912e625c914eaca31b44382564f8de6084c1fc87112c024adc445888d0fc6206c381835f07b558a61db8a40903f031440f9642a4830bc4177868124814d2e3799525235a22342a6934aa4cf4054b148450906714cc4198fe30cba21d49334ff38e463fcc33ec3ed097b19f425e564d97b211cab25c81b25bd59262148472ac8f0c6c0ae5037884a40dab14c63305e1207e098878f103d4c2e64796288e17206c5ec870b261611cab22c5c125e1590e06296418d12132a2a7c54f103158fe37e875aac7b0b14764563b86561ebab1cc6d126e158de39f92d11f6958d618e840aac671b9c37090c6ac630734af2562f8dca43d2b16c6e50d2a1cfaabbcfff215655dab15c5151f9958a639e873b0dbe3ed2b13d26518c1589625391f50b4e153c89c5623ac4630bc1fb8c46ac470fcc1fc8c60ac4331741f98c42ac3f2b7c1f98ad2ac3b00fcad9561b878641dab0cc3b7077a2b7ab0bceb31e7a0d8470a56158b7e15e2b09c6010c12194ab08d3d50ca5583e1e58414ac1b180c3058654ac1716048d5560983860eb2b03c3ad074a1be41ab560580ea283298cc0472631580e2158ad0ac031bcc38883f912b957fe1c295fd808609faafdc6890d8557e6038916eabef125432d55f58a2a4a92af9c26104c60f82af8c0432b6d57be1968f1aabdb05c41ab55eb8dfe1be47da55e98c06184434d55e78906196aaf2c4652059578e33982c0899b099413482ee899313242cc84ccabc342ac95b55a98ebe56a293cc6e924f1577e1968f14abbb158c2b283aaab5f1c24ad7887cabb70cb453e55d982e20faaaebc397061d57561e28aaaaba718d413f55d18d6a43f2ae7c5630aca0ea28c1c1b52305573607a84f8ab9706d41de86f3230557260298088ab8f0cb452855c5878a0eec56255c3874a0eb40e38356ab83157c2e355bf8c6218cc2a355bd86621052addc5810b163192adcc06702c956de31a8280ab6b0adc1f655b38c7209faad8c3b1082d56be3cf920cab5b1ecc88590caab5711a428755a98e2e1cf2ad3c2b1062956963799536ab471794230902cab430ac4188559f8de646faacec11d0041566e2e18508ab33161c2e686db2541565e1378ec8ab2b09cc17c44f38ac613caac9c3f925714e0618b938106294c362c385ef108e206c88592e0893b127c986849cab2308c4077850e820b1184082558f80ae0232950c42b254217baac6c3e7072e0c42ac5c6b50eba1704ac4c50b0a1e11842914ff38bce1c8c7f983eca4270ef49095279a1ea164493c54198bfa5062ac3c2650719561636d853688831cfc2c88440a4c7173493155838c72) (q (ReplayFast.packedGroup 6 0x2d0c7ff910b23ae145c38b86fd1d1e2cd497891f3068a08241f382ff2b713a3e28b82132b720c6c867875c8ceb2d141ac852f0dd243cc5a186751d1d5cbe2e6926328ae210c2aa96c5a3ea4bc434e86b52d895cb619095faa3071b448c1572b878a0eec55e5729859a3922b93c3c515115c9602181acae4710ac4ef57218c820c421ecc04507b15c7e1928406ae3b11ac032571baac20bd2b8bc58b2e2d5c6623981790a622cf4b8bc5d92491417e82f9134ae2b11bcb87c65b2e1b1d84748570782f2438a946c541251a43d2b81c6b512b959d63e182f8ac070fcc1fb8b40a39f176c06f86992d5946ae0218278a18b1fec91641dd83ba3b2e23791769cf74b44732cfbb0e7d38f6b018acc92bb146474146758b1652c4423881b17b21c242aa86f108e611e401386dc83bb07744ae9177239e19d471e4e478ec2399271ed6d71d9638f4b818c250bda31e271ed1cb0bb25adc13f80872a8e39ea6a8cd511c7a0a4c7234e7ba18a1d8473d8e3d07ee30944fc826f204a3f4429f4ecb810e1654b6b920102f25c1c5b38b310de60fdc7658b630b021b6c8ab91ab10e6166caf04ecba3961764b5b827f010e2cc4aa38925218a40947e88b230ec209bc7655557832e555a33ac1dd22ee2574b8691cd2e0e19d42f38595010e1c740e186fd25e207fc34e9675035a00f4021970f066614fcb89d6352e2355fcaad570f82ba059c186832b29ba32c49eb570da39e07744ae91770b2a021ca6c86fd0cea2cc487e8b630d3a47dab81c3f72e055b5e2ca808729b15b4619982b1061d473e0ee91cf22ed5ade2ca819f0091473e0e1915f0762161c8e785f2a7830ccc9e0567582de05c4b68467583861bf484c90fd0b2a53d42f3871d0a4e472c2ec902d2bca529c23190250cea5b441a88618ac7740948f954e98de641f2a1fc56307514d2e36d966ea13309ac13383ae92bb0774a74895d2c7616540438b3f0386536484c81ff2e0e3004b118c4702f23ef4379909b0fe642048f450998bce082c4d28595010e070c37e94d903fe5c1c60081790bda310c2ec925d294e40b481b956321321fcc84082250baa5b5c61d509988160c6cb5b495d83ba53a484c895d0b0e165404381c329b2457c1d894a52cea172c2e6934b2c9629043688b6521e62d6a9a5cb33165e2caca1f934aaceb0fcc1098871110259d4599495d8b0e165404381c32e1a07fc1db817927162d0437983f72ce6166c4ae5099a1320774b1dc1c322be0ec4b1d509983ba161c2ca8087038607fc0bc970d27165c3c84c8b3cae1f24342ca94f50dfa070c38b85e7010e149c2ec925d294e40b4af2920908ae0084ab1970f2dae2ce2b87cb3b0b9a17bc42191f523c95c360438595038607fc0bc94d927162c9ab85c30525e15c1e1d881c322bd53a61e094e92e165c1cb868587294a29045aa5707ae0e30d45fc90af166d5c2e38b963b186a161c978832b0d3a17ccb82d4990d8153a61e081dd2e0a4914b8594e92e1b290463454e98b0e52945aa94e916a15c2eb839245186a30cc59b85cb04165c264408404ae0f0fcc1fb8c36ae0b4914733871707e630d46198fb125e25bde42496218d3a587e8eb955aac330fdc733557b868a4ffa72fc18d24e907760ee91772af61c74b0f962111ee23d45629619152617b457d91cb1cbe0fdc57f86fd25e2431cb72c6df26415886b0f83c319d9587eabd96f306561c741a292f107ce0bfc726557b83ba45dcabd961f0b1e0f0c83b81b518025b9459f561f958a5864b0f8e5eaaf755ecb0f8e66aaf70f0cb1081b5065655ec8b6820b167d58860da83f32c46269c4d28b3f2766082c870962083bb0774b7b57038ec239eab80c3b719d9397e1e78e5eadef0f04676c3cf1cb9077667681dd22ee5bccb7b96ff9092475cb7c56fd88063932b7cc71d2d0d33b60ee91772df233b41e083f30b0e52945428fbd2df71fe4b78d0e50be533b655d88e1150e237485785ed271633b456886fd02f21c5c8e585d90b225bc43ae56f9adee213c3fd96f9078233b420256f9adce5bde2c3884d1f6217bc54885cd0dd243cc54656e790925a4e8eb96918e2e5a1e978869d2ab70cac36053b38e2e4ecc97850eb80fa43160e6955a83bb45dc87590c503ba0f0c3b0969883bb161c0ee85f2ac8f1ad45ae41dd8786161c0da8843108a211c4278fff2102442c3fd81dd00ce591c2c383c3108e206c885920d02f25bdc0da81dd00ce213c3fd884323ea1c74b43818925e21a7435a8b2d2d262cac28b9690ad27172c42191f52dcd5a1e38e8b2f2c6a4bc4590869d0d6a0cccb498b5d2d0e1734b7356f78e3a472c2ec859121ea150436886df08461c1c377875d218e5bd6135826907cd43168bb90eb218a5bce3b08e74a18b161c86285f2ac8f082c2e79646a18b161c1e181b5108e442c0ee8067241a05e44218fff0e3a0d1437e91f325e24ffc1f38209043a431417f830b0aca15d4adc815d0a2e03aca4d80412dc251dc24f56efa922215a875c3c320ee43acabc83c3036a5bbc60193bb16815bbe8758717078606d42c396f32776243448892f10be64b8c4238b3d2216472c2ec8591241a431c0bc96eeade71c5c0da8b2712e225d444493af02f22ffc97891cb0bb21644b78d0c72ddf1b7c87a56edad0a30fab74c6df2d3943ae1e190772af20f0c0da85872dd2211c885920d02f2) (ReplayFast.packedGroup 6 0x173c9a9518387aa17340ee9183262e08cc1ea8595240205e42e685870bde2114840884b04661654900817903ba4ecca968b28a76707745a453178b0e301462686db0bde4b2e83d966ea30708cc0e18593240205e42f386fd0a4e15e422b85cd0b0e1c5c0ee93530b9a161c2f796c5108539e662693c9031e2d0a1eace792e2a0f52867c563262d417e03385552db607f21eac2332dae39e41ea823303ba313c62889b51362256c613905f010201ecb1d505f8792256c6138345038650fca6c4e798f3a12b23f6d025259600823ced6d7046519d60de819703fd12b638b9736885f1a9c5a343d583ba08ccb6b8b4284671e740ee84ad15921c742178abd07aa12fc33a820b15be161c2e785ef1086211442388491ffe42047f1881b17b2475c8f18add1cf225742ac8555046611cc23c80270de62b84978869d0d76187c3f64e79897e52bc6fac6d12cdd2576384870306d60892256c6750f3a07742178abd04162b7c2c385cf0bde256c3f28845108e2b8456e90812766089456b81792e565c5a217d6f30cea07743ce895d15ba16042e98adf0bde211c5ec881b108a420438b83d50bb637d456b842f0aae156423987030a62212a217cadf0b02174c2f788431ffe1bf442491d7108e2f64422908123ea149447188e70416178c118875d0d3a1ad435d8adb0d02116407b80f92a3e20dc23984a5095a1bd43788429085a10bc2789275016a05fca6a4df587aa145c3ce81dd11d2239437e87170bb61d743588e8328ee39ea4aec79d07aa19d40ee8adf12ba2b84b18895b1591257625f86e9295e162c56f85cf0bde211484087170dd24b4437e88e511d2176c82f479d9bea06d40ee879d29ee5a343cec79d1bea19d40da81dd12ba317473c8c6092bb19d4083895d0e3a19d40838847103637d41ea85db0ec258e439d5089830e14da4aec84722161e746fa86750b1e06d41ea81dd2b72433c0c3851703b2019c844479d9bea19d41ea81dd12ba460c8b48c0d18c21bcc3ce5183836a5b2c6278c0d18c243cc1de81850de6460ab65d3a9180a5ccc835495d9bea06d41ea81dd0dd243ccb1890cf12ba5a368b48674a6df061c425528b8d621d726fad7391be9417e3ae905f218d42260c385d3036a082c42188451ffe4204118928b044537d69b7867503ba42240d483c5079e37d40c28187181542261ac81dd0cea4dbc1ea968d0a2e1c5c0da86fd0eba422436886e12d960f1491b508983ba19d49b787170dfa1d741ac83d52d1a145c96896cb030e174c10583c521115b2e0da84bf18ba270c4df85cf020e0f14423888928ae206c86381830de21c1421e86dd1cf95a361058c4f210631329b7c67507aa07749b790f30dd20f14676559f801600740d2536f836a313c08393a9108a301484086e9136226d438b85db25e21ac435592d10c32417e22396d49cf31bcc72bc58f078a5b8a3cec58f077a061482f920c87ab07743ce8ad907aa077433a8adf1cae2b740ee85870cea17542f788451fc6478c55e8ae112b62b24840820b2af6567a72bce572e2a2b5a72bc5d915be2b844ad8ac90de6161c2ea85ef108e206c422908104161644b1883cf2e562af438386d123ce50b472b43d58cea07743ce8adf0b0e2b642ea85ef1092475c4228fe32d1a2b748f18abd07aa5cb41a296ca87ab1e740ee8adf15b25a3456e81dd0b0e19d42ea85ef0dfa1c5c4238bd907aa2b5c215847308b24dbc56d43d583ba161c33a85d50bde210c7ff8ac90dfa1c5c2f3820b07aa08cc0d88cbb1cee4f5c73c43d58b0e17bc42186fd1092475c8fa85e30eba1a7435a86c115b644e4b12855507aa515c7248295061239029d9c5d90e2e2394474859123964ecc97890c70dbe50b487f568d83ba1e7437e968d0e2e5c0c3ae568d8e2e239447491cb27664bc41e7972b0d62195473156318ec25412b13c0a701d5567e1eb8b18a9ef567c630495dac4e30ba3ced6f3036a1e744ae51698b9e17aa3cec58f0f392576b9a8675041607744ae973b036a0f149dd9168a34b0d148d25169820e21248eb884710361c5c9d7888918a6302c0bc93712e5a1b4458c91f3068a5b842d894f707cd257638b81b50416257462783c5239645a41e78e630caa1bec320875ca2d30f144e585e70b1e21bc0d18179241a1dd443f87090dde58c4b46495d820e211c40d9169275225728b4d169020d25762ec87172e6226d44d88c050cb61ba44ae834d1f964bc4adf9366ae6b5cd4b9cc58f036a1e768df83c500ee15543ce57378cb65a144ae573583ba19d4b9b871704165cd4b9c973b98aa31741e285d5030e4222260c4c12a855ce61e28107108647d42e781b5275e314ca2b855525e21a7435a913918b15cde2c781b5077a06149dd920d18aa30bc3cc85d5210244a2b9ad7351396271c62793b318195cd637e8717036a041c423881b0eba5c0cb98973382f20f1444457318b221764b1c90f4ae07196cb8147ed8fda10e2b97d0f50a8e164480a56bda78a211aadccc5f24ca30b2867cc5124ca309a5dec6ef17793a3e3f183dc9c8f18cc42b467583ba19d41e7972b1c8e077433a972b079e3a3c5a28e630cb6145c7304e8f8e2e2a24b978b4a8ceb0774544858f2e4e2d2c33a8761169a1bccb009457166a172ca828b488ceb07745a58a890b1e5c9c38b972f168a19d45a485cb1f625af442188471092))) (q (q (ReplayFast.packedGroup 6 0x2d482f8fe5101537f62c581fd1bfa0ec438287090aaa11cc20f8531203a26f46058c590ffe05f4a1b4e8f81de051c1188e510ab20a843844d758b16164c87c8c488a6f0aec1ea8513027a12b42ed823303ba14dc5948d35969220f636d92cb1f61202e0ae831b1812302c2e58fb1108a21247f191d70a6a1b04214869d0d4e4c9cb228c0e8a6f070c2c9820507622d1cb3e8825108e447c2cc8d352a3d0f5625682f388de0f520f9cd751d9a0a4c775413d84660aec92284ad0b1611bc2ed81dd027a019c29b89cb138e31745a585d30cb620f40f9851302b2316c8ef880910162f648fa8fe310ca0bcc0bc81970a6a456c21484b709e21a0434c86c31cb70c8458c42f388b20f2499b97150792070c2ed871725e241cc1d6869d0c960c2435583490d8234bc30c8fbb064218ec1798b18907b037c0a6814b16320c8479a4537846604f41e481c3248a12b42c5846f0576176c0ee85370cb65c5438b86fd2a9e396c0f981591ca2398c14a83211c8a2c643ae83090d320bd20f9c081265a109c2e184b7107a456c0f9928e9cb7173c2f788452102082c8764537846604f4040806705764914256858b08de176c0ee8b490b96447c4238bd923be11e45a384570a26396a09ec2330792070c25682bb03ba536486781fd0ac2553c0cb819d0a6e3a3c09e84ad04660aec0ee89cb0386433caa793cb02ba55644198021096e02cc2e29715225b55741d6413d939604f2747c9cb079207f40ce81970386433caa7924508de176c747815f265a12dc8a94e8f93960f240fe819d032e070c867954f29b2158474745378a6e08cc1e481fd02f212b42c59316a0bf162c2ed8c5908b211cc2148d2f0d3a1a9c8b58c5e9d1f035c0108109106526be747888a8f3b173c9a894d48a6f08cc1e481fd033a065c0bc81c3219e553ca6c856105764914256858b0bb607745a58b490b96447c4218845109247d47f191d70a6a14dc21486d10f3a144c5a38459135e34bc69ac69d0d4e45ac5a649af922a04f606b813d004220ce14395528f3b2d2c237865b1f3e3d746ba876105421c5c8c79522895b1e7441984ad046607744d78c0d18ba1b6cb678b4a935f08cc41980870b2a070c0ff817922be0ec43ce82bb0a2e12b40ee8587135e082c2e785ef108621147ff908129aa02d40af80ef046226ce2ac9456935f2ca4a968b488f3b1e74419c1dd095a3134627883303ba12b4626823305760f245a18d3502f205fc0c681fd0cb63a0c4d989af097e048c289814102b205346258dd51ca2364404b80f90642430a72dc4b3265a04dc2844d35a576313a41ed4d9210e020403d8197004212dc06b932c906730147f28b42895b08cc2c982bb2d2a5c3c11985930386491429382bb0bb607742f387170dfa15e425685170a26313c60296690cb6161c5a1820b0b9e17bc7318845108e2124840881b23ae4cfc3ae86d123ce1a7432490e71cb61b043e18059072e20f2256c2330b260aec1ea808721e610ec81743d58cb63a0a15dc1dd20be315425682bb20be07741ea8c0d18ba1b6c419459f8ad6070489642bb83ba417c62a85d90466164c0e194a7095a11bc946817903ba417c8c182bb08de196c2c581c30b26176429389cb138e2d2c63087610776082c2cf967d2c0234d462d87a7185e08ac38e873b0e7a2c6436f95eb1f6a12ee23385788577176411981c30b2612b42c594a703ba417c8c192450a4e179c38b86fd29ea271c2bc83bb08ae59f4412886523ca5cb462d8b1908d2119c90b887b0cba11e423980670852497487380210dbe1b9425d8fb50c324d9c15d867ea42f0eec2c9967d10ca5cb458c89c708de149cb3786d121ce43d43e18451033218cc01095610976171c057833305e5460e9228c0ca0bf460c25683d50466077482f921718a62d147f2cfe51f61485e0ee823307aa12b48c1905f0b0e1734acc85ef108e206c90b8c5f0de646e290bc5870b9a17bc42191f52b321c5c37e875d0d3a4cc435a8c58a0bf161c6038c0b0b9a4cbc21585ef02f2211c40d8bd908e6417c23d518383ba08cc25697150bb2164c0e185270b0e179c37e857908ae485c5a285cf2305485e2c385cd230717bc4238c4997b2164c385934908f112b61ea823303ba12b46248c55189e31846068b4b010e1654379918318ba16040c793c907624d128c1c23303ba312462785d92396149c2568c610de616540438c550386485c2a487612306316c35384a70ee64be4340870d0e79485e11981dd1892313c0e1915f0762472c2ec8527095a31843798595010e0f546068c550ec21c24b27887b185e475c38e918318b61a9cb9686bb16321a04b408736a30717949288e79a7aa1952624c4ad07aa312411985950b0e07740e18e79168a173c2f788452102485a73cc233010e16540e181ff02f2457c1d8858703ba17349a985cd0b0e2d3437994549893077462886f303ba31246028587046659a473c86f3189217342c385d90b262d0c2f78845108e420440d87070da25b1c87a44ad83ba12b4627823303ba2d2c1ea8c0d18aa460c62e86db2d9d460e0ee8233010e16540e181ff02f21bf410587170bce149c2ec925d205a5794904845718b6479441188252102206c1158b19230659bc23e9308a307271c4e59678895b08cc8c180870959460e0ee91831892077411985950b0e48040bc8b45262f) (ReplayFast.packedGroup 6 0x1d3abafc5cb0b9a173c5ab474f849e1d3abaec5cf277a5352badc587253d32b61058cacaeb35994babd46f026138de71b8e38aeab574c17a8278aea716042c38c20a0f7161c88f907b0e055d46102820100a600dca59574f80725d36317827eae9714b429381acae93184c0068357035a4cdc1d454a38b9e528aba3c1bf04960912ac0c593033e5602ba2c1bf247557f61c595fcae8707d40445741825635229b1d1e3031e20d43d682209c774d8c71d573f8432598639185e72cc15cf62a6855708f13f1e10c87231f8e43f2b9dc58d0aae074c23c51b38b2646ca024c591009119ee33d82c0ae733d14763835b1ea9330665f8cc10b8d5cdea6790ad2a495cd68fa90ab10555cce2c783c30e0d5cc61c395b2ac73025c06654a180ae023a9b1d36329420b446dc536385ae0b4c6d14e3b9d8a58e4a504e379ca20a6c7314df39c7637cc2988e36a4db193c9b14193a4da064a29bd1f51ffe14da848c511212159962e685f08a93218443591f521ca17c42f985990a9213da99cc5df0b9a4ce2b24c16f03494d5e200806e905713f427d8555259d1d3e1e5915e89ff5a3442196492cc908de11b82350aae15642d185a509fe45143a747b1894e03d42ea80c3041608c441587b10f6a1fbc3c69356ae2b18341ab570f85c656dab81c18f1b015b8e197914b0be13f160c38fc4adc306d49d4524d87e6084c2c3924d22495b6e1dd907cadaf4edc7e556d58496070c1e58fe7010a3ebab67c5cf0bdd5b2e0bc81d525ed5b1610983f3046955d61fb9574ab2306c42ba9590ad5f0474ab35103a2065a72410c2130e2220842f956958d4e30c2b46d1f51ffe45729bbc32926ed12b63da84ad104e152427e56658be217cc2cc9664ad030fdc973d28310864b9ab3cc3b520ed05de10d81768a6715f429953218df24c82addc5872b7554f62ca953ca17f177c85f533d8b164cf2924c58b2491514e2939452a653162c99452e18b1e4b82983c32702651d6e983875aacd712d433f5669826611e4077930188ae1554980850eaa07084c8558fff0e22540aae6c3f70d4e1d32a80c6b31f754b9e07a95010be616742cc8549046a4b9cae656658a9a20aab24c59d0be120ae07a882b09f541ce07a85f110861d747ff91f50d3a41ca845c3f7211559161d9840aaa0317c49418842a7b71acc287474d9ffe42ac3a5874d0b4a54022a9c3f70fe21fe444290ab21ca4f6c2a9563b85ea574c177563985aa3662b1bc043050158c69f095f10e7d56bead78f2cabf757ec20684111d5d57ee75d84131d4957969ef96af050156e6158833305e9377e213842309e135f66be812b1bbd56be1698ec8ab571ad4285559d8c5e44baac3c2bd016556167e983051bf9559e25995aaa50747d47ff80f5046e08d42ab9282a613161c984552d8dfa4264b4e4c938da259aa1f4cc93036a161c379957707d153de38b92f12c661ac4b1b54d9894a129c95a8af8898b599490d84c4820b14540824d758b0e35d2a57c0ef280951560e08202a89703bc95654498786460aa1bc4b70165500e73d86e10c321b9c73d53798a524de29e4c3c10e094ece27884ed096614829a9cf8b1e120b2479553518c02184c37653498a561bb20bbc34f02ed4d06b248d2ea64f0a1c890531384d6561a988c07f1fd1142e08885130966142a987c6990e7d4c262e59584900706d466a47958f2a200a299c5cb0a654be60338202a32b17948ca5289a3ea3ffc2d285a1262549462248540a42f01cc929520181ea4c428f2c0910cb653728c7d06b21e605e4a0151838b0e17cc42396ab249145e608b959ca0470c3c18a82892045457607a9072a2a70c9cafd5149878a515a87cc3272acd433e0399178a0e74c3c2ab84fca0bf0c9c3615019865a01d46b14de1865a3782747c07508f137f62598511268135d61de920c89f31ed47ff88271086512427c4d358b9a17bc4218fff23ea330e253853781ea4c4a256c7b51ffe209c421944a87ab10f427442bb88ae40b20eec587078a56ba037c1dd04660aec256846f027a01bc03383d5181a0eec29b81f1229114de1dd8b4b0a6e3174624c6db23c645743824537938e272c2ed859321ee150436886df0dca10a429b845708b2316c289928926ce5c521eac3d5189201bc033813d095a162c23782bb03ba196c6618d350b9e3f9488f8e831086211c424851323ea2f648eb905e9987302c7d88e83108e144c5ec91df18110f56037814d07a93126119806f027a12b415d85db03ba31240f88cc3095a11bc32d83bb1cc5330e237865b0386149c2c58b290b9e17bcb8a8cc5108e1bf46ba4c4984660aec256806f0b26019c2c585db22ea43dc2a083b10da210a4382887b0cba11ea29bc58b0e0a203c23b406f83ba04f40378c0d1892317436d85372cdd31261198593027a48040cf81dd00de0aec256846f0cb6271c4e5925d181a330c6248c5b0a2612cc0af810b203131260ee82bb046604f403789cb138e3034256859324ba11bc32d9201033e070c66183bb0b16176c22c8c4910ca4f2c0ae831b23f21b046308dd58d3a45aa661c0df163209e4405c26f1d8514de43a8fe323c62d2a037c1dd095a11bc32d813d0b160aec2ed8233097e070c1ea85130a6e082c2e785ef2e2a33146a68cc31086211c42486fd1ffe47d440d8bd923ae35d4035806f1d1e37546fe81790f3a)) (q (ReplayFast.packedGroup 6 0xfccb629097080e025c0dd8127218549b605a82f8a42f1b44b444c63850e49b2401cb6d175e04f4579924518320edc2c985d918e221349c5884702f2206cb2890f4827b2db45d788033066318c5b68baf036a163c1e181cf0802061460c8c7104aa485c09e8a76b06760ec0bc8185030e60cac1dcb6d175e200e401910b108e21346384b6d880260ec5798b6d18e14506b9e9140b0772d6c91e8a77306a31c2c1cc1130ced60de8038544b06b0ca485a4b6d96b621345b68a770b9e17ac631884d108a4204c1a910f187960d68719129221a05e4c19cc1910de31ba5b6c84722162f6440d8c570b1e0f0c0e7812304b660cc6378b6d18c601cc8a081b525be2ebc85b92f6b067211c88588452102315c0e78b5b04b644340c38c3d1006427c5d74b6d8246211c885881b18ae0f0c0e78b5b04b62db436892df21952db62c88847221660cc5d788030bb22db2c19c5cf0b222114840909f216e30f4b8390f4b063102c3fd887f279160be3fd913c91270fdc3a6482b8b9e084406094ca8f731ee444987b5104e03d4353882ab05b1644048543b808e50eac15d5c71c9960a685c85c525e1609e0869532b04b096cbfe8256b0474a5c2bc582187964ed637e83aca59b4b347d845a18b0e1bcc2d0859927694b4638c92d0a59f4b3ca8f581f8b9e0304c0ec3232fe9606e2ed869929f560660c3853484670954119581787ee4872c0ac5cf21c5604e12697f0a79f031c9e75811866e603e1268414a58b0f8c96254238ba6422266ac3c325be33529fdc69d28451d6e9fd875ab01b0c6c20a580b84164fd2c04c5d3030e088ac03c17107cd60163b387e907f5600e03992f69faf17540618fd6a5ef4bdc0bc81d72e760762c00c21127e95ffe2ec85c6affb06fc96157fb80ce3fa2bfcc31f24695fde13a8618a16b42d442657f5aeae17c29adc20b01864d6abf9c3c10e11221e0da83c3110d5fc6086941aafdf0cd420d5697afda170c2d8851720d65ae4bb6816f2c92035cb4b91a0afdb170c2d88517087e037427555b1ab624832995c5db0d324caabf5c62f1cf157f631c95fcafd309ac13383a4afcf086439183ecafcb175c21d84e8afc7047c3ae85c10b8a143c2ba8246afc30f1478a57dfa7d60bbc58c4bd797ae17babeec6db077a582abedd121146e0f9abecd0010ce603b416050b1a162041abebc12503b15f5605180e4afa700acbe8c66501320344be7d01705595f36135826907e15f2e29583569cb70cac72d57c99b1204946a252058bce4812be3c26704d20c4a2cfc1bd0b3d5f163799156abf30f14afc57c38c864fa623f865a847f053c09d823ea7cf5f0c9f493e71de55f0e7538ec505923a8abe0cf571d920a447745277842e08fa8e3c6f324ed3d5614f82991d311f0601987c108693cf67aa8e1486c70d8c1af83691d610d8e75983631e793d568e38f54af7701fc04295b580424094ada51d38ba6474abdcc24920dd5d460fc81e70af1469e8fa90ab227229f62aa874694f71bcc83d4a4f881e0e9a45dc8bb149d29be1de8107030a5af2534c4111c99297617e8414944706140d48a0d877a385245ec5870416173c2f78845108e420440d895c91775ecc5348a0d117a22ec1e3834522420f9c51181c307521bfc37c91f3057e0a1c30c91a7204928de17d841494472834bd98a69078e476450697b314d20f1c8908289141a0d141f388bd11761b8437390a0941b29ecbd98a69141a450c53e4a0daf6629a452783c714ba22f445d8a6f07f228dc51185cf28da2834a51c6f3229151b60e5824b28da5d4420a4a6f94ba1c4437992b711225eec50697b92f6629a445e88bb2daa288ca518a6eaf774394bdd5751848a5d44180856307595ee6bdc8a36af77041c5114a4f94f6293cbdd8a7d0de6288cbdfc5cf2f7b0eeca2b57bbaf66450c53457b992b6288abdac2191fa15ecebd98a7b2f6a29f4bdbc6f32ced5ed638b92f10d3a5ed4b0fd61f10915ed6bd985f114f55ece53d85cf14454d3e2a5934eaf634a9c30c57af8766476a966d73510854a762c3929d2a49154e3f88553110242ac2a592cc9fcf070403f8fe6af5b3e3476497ab859a3c2a410c8212f53540c4215385a70a1d72bd3c3c314815e963b687d0af4742041eb57a1814a4e92bcfd04b25195e7606c80e100415c6e1a3971aaf37072c88c5799a88a4ce442151198482446412357979cce5bf472e5795ab7e151c87a84e50b224beabc9cdf71ce60dac72e5605ac0a01dc0388a6eac0b581457354e78cca539abc8c65b0c560e641be86cb0caa4f542c886ecaf1f0b0c34d578da7ae196abc5ce6707a63922bc4c62f20a55e1e2488ffc9e8b0b8c6664e119c6a39341478e4086c30d847018ec706ca3ac21b0c3611c220d8c712436186da0d847a25785801e001c044479580621e52246c14b006a12320fdc1fb092e0242bc1c16b03295e06249865aaeff0274827977d81fa1e143e8577b800e0acc13e577983964bc4bbbc5c5048d45062c69140aeeb165481b802100fe126abb9c215047d5dc608f976f84b654ca661d1f51ffe082c661576d810e16542eb843b20d6145cb5b849b033240dc06b92aea0770b3481d4795832a1e5421c576b8d8a1b720c8c16b03213b6e149829d1db55da67648e2706c23d1abb3c005002206b4a9e576582de087abb1c8432ec31a9cb9a474f8386) (ReplayFast.packedGroup 6 0x22e44e58587146e17bc4238bd923c226d4937c529084a33ee2ca920493cf272c45c89e7146e273c37987110b0e17bc42190ab25b9279e2c388b9084a179c4f38a370bde211c0e586fd304e24541248cfb11d226d41e29229205a270a67dc5870be6211c40d910b179648f447449e78bce161c1e88529084a24f403782550be6551c42389b517b2116423992050b2633ec38b89e6a41f22e44e787110d4e4b1c44890e5299e272a86fc4eb09d21a6407150898b1611649914a378b9e24524f5d24303965dda4f4c5490d81279e2ed9854937708442e781070182483a4cfc57d25410d8e1b197389307232497389fa92bf405ca7c494387ea1c44353874a877f0efc8ed491f8416437c90648ef8e3a276245cc9e9128623bc45c89bb123e041c4af88470ab2206cab9495f928623bc45c89bb0786108c9d793a91112279c4c181790bb24a424a1c9e9117226ec48f884d1086212485591d71286267ca9289eb0e2e22e4b4389ba9287247c38e895f13b2250c0e18a3713060d141e49207271622e44dd884d068a211c40d858702f25b1251bc4230bda4e2c4f381790b2615024ecc5e904324de24afc91f109a21147f190810bb617644ec89e723c6260c4af93831285257e10583d72af6257a45cca37130622e42ec89e9123e3f944f348b9946e260c45c8423211223bca90894313d2161c48f85cf1fca082cb6789e7108a164c84091670a8142268a189eb146e073c4f489830de6108c006801f123e06940c285cf2fba4c3493789e6946f22e421193b7215249ec45c891f078e28dc477858f13ce47640c386d124fe27a251bc8b9001a006c3048601079a0d1489083e7146e093cabd82fb0caa257c13e80e3291127461e283211e2922e69a88983133e108c4f48587316223bc48f82110b9e450c4f588710be2250c42281cb21023f8c91d88b91056257c4e889e73012422405a80c30da24cac4ec49d18be2211c8858bd90b0e108c2ec86e921ce16444e8980314f562c64f4935113060f1c4cf914313d6247c4ad89430496105448f895b1286003400d8331304e257c07188b90182362a9a8c99f26a2279c4f498b1228627ac2ec86d1084662cc47785930a82247c0bc98b58422173c8b058b38b0e1bcc1de870710fa4394083891eb1630d64211800d003e176487385470b2606929a8c3590a5e4d4436d800d003e247c0d6818f1c4960f6c1e8e34b15f0934c1358ad8bd2072cab4580ba102602a2d4c5a90b564f52c55c58523bd62a60388ad4aeaf5d5c2f7550d8b625432c52c71d31494bbe10492eeb14f1d9c3f456c1ad820882c52d1710e79628e2ec90e6af47173c3f5c5870bde5e8c42242af87fa1fac15758a18dfa1d82c4fc5cf28ae1564444589d85b63242c4dc4a50d3a5622c4cc7a327e94c8e99191deb12f049c69d5173834245ca856c711256e42b42f858958d4e3a5ac49c38728fe09f2c48d22110613a666a982971d31623e2ed9194b11b1a9c8d352cd8d4e4b32c45d04920960222a19c4590d4e50cc96358898da21cda8a0c073226a21ec43e865d0f3e4502c43c4010a7d621644792c6afbb06142e997dca4670cbc35397352465620e36886811f9562061a783eab0ff0a4478d587d81862f02968c6e125a11ede38887b6b0f70c041d658798ba6061cb0558778b8613a2c3acfd32b1161ce37c8351075161c676b96649fb3030cb328fd9044161be1949644b0db44ac8dc586b87964d12852c19d266d224e44990a4b0d31bf489658678bde153484b5865823e54cabe2c3391c99153e353854f258d54e61db97c48a9f54e42a7888a8f730fd483a42378d4e1ee407a8236b0c71ad4c145861878e0d141f38a4f08295f6e1a283c72fb55e960da87b09dbf50e49ef48838416220a32bc62d0cad3b5e7ec93f49d6b12542914207840e0fc2755d7a505593a6e74d8f191dbe0a3c75a4e9b9dae3aac14a8e9a9daf0a4414d8ed6a1bb43740ec585f8c0e1bfc1ab83a8b0bb437489d585b9eaa3562c2cc231108615342f758578a2e13ba0d5c03703553f1610585831f89615600d801f043e4de2c29c189261121dea2794670e71110e2c890e721ea110c43b5851a8ce50ec13c535b8baa4d6a874c79f21d1195e2448656b09f18b497d577daefa0abac26c39f0af1612e237865ab09317642a3584785863412c22c59321cd5ca601a814b269940ce34097291c6a2db41618d051cd900c60189032b0870b0c803584180aa07a4044583f88de136c97d434382d60d0a5b6cb6d1b1560f6b948e6eb07707c41e756b580764d724f0c9e12ca339241658e34987b5ad45ab49e196da30f498c965113c239a2a39c387289d278661e94731bee27847395833b066031406389fcb06728240608a8cad6b031445d4c3d987a2db4b28c72f1ce930f661e94738586010ca398b6c987b1764b974b6d9cde0b3c72449e39c9a362c1638e4893c314c445d80c1018a2d5a401c2c301d11b7629880310d8a0d9436e413d827a2d6a1a0c0f50416030419181310f0e1e2429b90812d6904f609e8af316da2ebc10589e113c6200c63785810ba617b460c8c71109a210c4228847109e3ffc3f0908110361fec0e183c92716089c0bc817f031a59445f48341187a0d1490396c587221b441e08706868302e410583f3212e101c0dd82c7068159465b68baf13c2278c161957b187a))))) (q (q (q (ReplayFast.packedGroup 6 0x509c9a8894f0b9e093c3b09657049e24f42c394bfadee17baa13d427129e173c12a91432ce6254aa13d427078a234aa13c1d312724d44127893d0ec2502e1db91cd12654d4645c894f0b0e173c2f7884923ae228c12b914312a61a9c80f5323ab4e25aa97cc5cd0a9615542f7931522714bce0438fe8a59f061cad852918b0a3e82937d8252835483e0bc92f8a3bf061c4884e978d4e4b3a6ffd1df0d4e573474b8dff241e23cc474818f30c22362907c187030a270cc308984a3bf082c47e912d13ed46de06f86992b71457e2988e20a0eb0c9c6d14cc58b9e082c07a84ad2d1a6162410c1791fb1074e41088b903a6331483a8843299d41d68558cd5228624ba662c8b91042074c2c382110b9e17bc42188452156420466a8cc522be44a48af85cf084644b4112907502f217648a185470dd226428afd14311f944b62e791b6a0eb450c4fb4e239f0e39b42088f509a730f14c4f4cc59042450c6628d392c2614847bc4d399172074c2e785870bde210c8558cd5198a2324415896d108a42041088cfb0a3e176c34c90ed1bbd33ee2ca8423084a41d2662c8210e9e20848a183d1104233ec28c85db2c26093c30786090d6e0cd4ba28e911d1a331472898550d721cac7454cfb9042093ca7996131d05335638892ea93ab60a4186824483a7074c41088b90846450c4fd89d50e224bac4f7888d0b2649142ec881b21ce37d44c449d5924e174c29281d30422183c45c85df0c121adc4fd87110d4e4bac445888f1032475c25389df13aa584c7c249d59f3a407c46241d3924e183c41088b9001a007c30488f722861adc4fd87110de61a9c975888d03a6279c0d389ef030e388a0e9cbd91036163c45c85df2c26275469991df0e1211640e9855a8a9f177c388854e93cf16444e9c5d90846003400f89d30a8126ce3b09894904326cc4108cd51a72279c2c385f32e6e2124b49892e93cf2134422908113ce44342e7884d1092475c94e95472d2223f24f3c5cf253a14a421289e7225a33ec4fb512d909a213c3fd89e7077e23ca4f3c5cf042221344229081044a05e421189e69a7326cc4108cd51172249c108912d13de1644a87851713be129c2ea8d3923fa23dcb0d920f129d34e64d988b90bbe183c30486b713f61d8438895250d4e222c69c8818a25b249c10885df0a4a174c89689fb0e225494bd3888b11ee20647ce84a713bd44b6493912d0b2a49bc47b512da4de53d447b4f95849206fc8af4cd5904226cc66a8f95225a2312937c3c3221a061c9e287a6a25b249c197912d0f7223dc93789faa41f1bf4c56512d878659ec8864f9599aa3e544f75075aa2212627cac821136633540068591084617642a0801f21ce1ba40d28f9529ea27ea7cac3f52c5241d419788a899ab20844d984231f2a44b442685cf108a4204871817919aa279e2c889e699ab08442e7884d108a4204113884f0ff64a7445d8cd5078644f2896c9230b225cdc4978423001a14a400f84250bb2150487386e9240a06927cac9b31042172c7ca889b253a24bc38b85cb0be221248eb92f11f2f1a7480f4f958b9614a42128211109a4a744229081221a089c66a889519f6232266ac0b50a52109441580c30a7e335409e8cfb11d9335621184270bb6502a4e9d2dd21cd20864d988210bb2108c4e98593248a439c3688cd50b0e3e543828703076e1bcc8fe89909f2b21cc43e90ab21ca549442691fd125d335641089d32c2647f4b6249d3936620842ec96130846335447b89271f2a151c37489d31c3d3e5647b83c302f233869e287f523b533562c385f3108a420466a817919c260544684ce18bb20f0c8c198151231335642385d90846151c36886e919c20f0c92488472216206c2ec8cd513a62462670c5d90846151c37488eb11b20edcb8b49d3830a4c8a410c8211366338438b90d10a3256ecb0988b90846003400f801b002a274c7ca8f971f4234a4a5f4fa1a88a4c549984f97ae4627ba4e9c9d513a634a6b0f8fb099c3146445c84230c1e182435b87611f423e5c3538ce09043584c45c860f0c1234a441086b70ec25a1c4fb48219366176c69489ef104217a44e983d108460034213801f0036005438b90df26f25504104884d0b9e2114424908123ae089c90792f2904327bc1e8894b07e620844fb85e7252134a62ed89b307a234a44ea8fb1108642aca9289d70bce1c5cc2a8fb1108642aca9289d70bce176c38b9379041221147f190810b9600343008919221a478ca6490e311d625fc05a81791bbe490c1e486990e5e53f2694d5bb225a249c2e585ef1092475c69490df0bb60f442118427241e13c42748151304d483e307801b0d021a64a9186bb05820c6c34e920ea1bf176c211800d084e006c29090de9a5326cc49395bb0bde210c85595250bb60f442138529003e006c497821f1a52509a896c9b32c264d4489696c58c1e182445c89fb0d6e1d84b43c6a71f5144b69a882112b7646044c48d290bb6584c1e8871730aa1bf4c5681cb0b2e0f24896832b07823c6a9a8c5d30422176ca6480b51bbe1a041959522a4233ec44238bd90b0a11649085323878626248c1897ea5bb1ba40d252a181ea2322948c71730a949ee7858f2d05923e32907c10d062947f629484250b26481251bc59313cf17642a049b3a41e272c4f388b7146e49ec47483c5136647f293dc9e7116e) (q (ReplayFast.packedGroup 6 0x50ccaa389b48ab722e4307860922861adc2ad88e101ce23b42ad9143125e24cc12788fd036a0cd49d48417078e2642499c8ed0b0e039c3cd9143125e5b3c427878f108647d47ff820b1172156c30786090d6e08b400d80150242232407a8d3513ca23acc0d831b12da24c6060813091db156c307860922861adc4fd88b911c31a9c7c7455b88261044307860922861adc45c855b13f61a9c470824f11ee18243008655078a3d8a470c8b90d4e1e6c073822d0036005409088c501ea378c19393228ab7104c30786090f36450c35b840101ce08b445c801b002a161c2ad88e1049e04842f988431ffe47d4475c00d0036182430088ed062a0ac4475896c91db003400d86090c024804ad388a511d7038c32a827d291123862c388d111fa5b3c35386f3108615248fa90ab2e6a3a5c07788eb2b4e279c429882586421b022adc5872286073c0da882513a6279c2ad96cf2752210c8fa90ab11c242a44c848e1a86642a44bf455bac26177c49789190d4e1bcc22c851b1a66156a412c00d003e006c00a8825125e550437985cb229120960da85cf078a4ebcb3989f68f37074c3cd89ad0de6039c45c89a70b0e1a9c2f984ff108622c48fa90ab25d63a5c2cd899b2a8e4524470479b8f361d7c3cd80e703a620940378999045a269c12a876112222134423881b084614a421286090c02179c37e920523fa5d442ca81ef134619641e08f5b1c2e14c4382482583a6266407388b91162269c97384ff07ee1a748b589ac8f37074c4d381d3104a2664073822d117214a4212879b00de095448885cf109a210cae689ad240a165429484250c12180432c83c12f6e26b47b281f924091e6e41280e7045a095c3cd482583a62444073882502f2074c9c589a6904b074c073822d1172269c2c389112d9e210c7ff91f5104a23b449889331f3a22c466292010d3a58fc4d64933a0d6268c48888e104a6061c28b8e28926320940e989a71222173c4cd96131f3e148412785eb11c123b62c389112d9e211c8858843215647d44ce8cc31162093c19a914311da26b4a19899a91db238448889e7259e268a412c1d30c1e22e43049143135a1adcc4a479b81ce08b40e988b90036005409088b101ea375a073c1d30f36039c4d3479b81ce1e6c47b8931084e14a4a8e896313be27bc9c1921313111e6e498879b20de039c498879b084e14a41248927118a54744b189df13de030c9b1938313111e6e07381d3134d146e412888d2865039e49881d31172161c49980e72a4206fc12589110b9e450c4d6824501de5d8c2f740e791da074c3cd88ed213e0934006801f12c6069c10c84270c2614a43008e9b27321bb4a8e97b501ce146c7674e9ba7323a6a7d1d1170e8d3a6e84f8413082223b44b18597001a093410c84270a521804a8e871d2f6a146c1f582811d360e8cc564ecf8c0200341408dc51f4638a4767836d28a144ee873838b0a81437e1bf83810a8d26160d2854691db437c10c8d7911da437c10c8401001a109c294801b0c0226144b1951d0e3a23bc07283ed213e467cbda82fd10a60a0471d8733227622ec36d88a8a27736f406280c1123926169cc90de91db437c4b190df11da44ec49185cf273226140c2930ca277161c8c092e327322422476d0df084e14a4a8e88d111e6161c4769445108a3f8c8f1939911b1437e0e990df227546060c3927ea277238489d89e7134544ee2c391df24fd437e0e990df03a6268c7d8884923ae210c85591f503a6450c4d686d1117244ec8c085c50e7e1a0435386baa303074c8a189ad0bd222e421385290b8e1c34975513b8396074c8a189ad117216c42ed8247133a03bc27dc4a70d4e13ea86fc6d108461644879854521ce24444ce81790b6242e41268fd9116124ce498858703a6108c499899921be23841e1879b230217bc42392370da244ec4d185912d56151289dc93303a626644708587078646042f78847221621148408911227606c448888e12232082489652378b0e074c1e191810bde211c40d85e9084a5ccc96f86ef039640b44d19237122146062e789108f3723844cd879b2961437e498893303a626641e0893303a62444426884717b2206c0df85870bd21c2437785552ad2164c2ca89a3133611cc215899d247a437a499c963126544ce12d909e92c71764477493391de24cc2c3913312c627dc4f29445108a3f8c49791e3270626424b1d1330de61724006801f003600548c089632a824e0c48483b720f9258e8c0821926a23f444b1919f221e03bcc0f97b2a6a321344228fe323c608648cf938301de3f44887945112b2607445451818b0e26e448a89c3288a21147f191e3270625f2899c4270a5254724ecc577223124ce39189d9084e14a4a8e85d9126624744ee884d108a3f8c8f19383130124ce8cf88b90b0e511442191f50e4603bc8689404926324c445c894f03a624e483389530d4e1bcc2c389010b9e17bc42388491036475c38189610d7524c6480893111a6253c2c385cf0bde211c4228fe303a624e449989e70bd624fa499c01f001a234c4a581a723c6508c91489330da20ec48994931a6a222e44a785870b9e17bc42491d71262254c3b086f30d4e515c36083b1301924c60e98939228624f4a0581d31272450c49e894f0b0e173c2f7884f0ff658d44988fd1041247348fe89332302252a9a8c1d31272) (ReplayFast.packedGroup 6 0x1f3c1478625191a1f3c14a825f0c4a02d46528cff1a3234746898379070e198431f8ca319fa347c68586c50c3a14c420f8839100a20fa64fd47519111f3e3e78ce2991b336c35c8cd88f9f1f3c19f8ce7060e337c8c68ceb06b20f1c6678c8d053a3222646c2690a5614a42938ccf193e0b4404b81271a2652d43158d0b0c32189c15a8c8c99bf329419f8ce704d202d42dd85270b561f3c5ef8d0919be0accbbd90070c7213c468c8d1f1a160b549864d099912342419f8ce70f9e2f7c65282a1005202d468c8d1f19fe344c1bc8307194633f464f8d0b04c605ac04b804d083e14c43b187ff107d34261c3940299bf14a4296803929b5328e2dd85270b564c64809848909dd2f7e134852b0a5219cc31a86188c4b0cfc673862517be32061478cce97bf0cfc67382690cf2344c29585290c8218bc30c46258612338a19fc62519460cfc1c086250762343c1538d1f1902342c5ef8d129903149c80984891a25189619f862504d616f42d58cff06fa344c950873e867f0cfc67e4625994a0cfc163809906b200a467e8c8106f20df468e8ccf1a3e53843128cde99d733fc651c29b199d32069e78d128f9f191c689433f867e0f4c68445f78bee0ab23b5c5690ad60eaa19fc2c701320d64652833f0ed61f3c1544bdfa79e4e145ef8cef0aba15ac31782c304fa010c1018429016a16ec29385ab190214c467f9285152203040638cb711764e445774c818c5e09f40218ca497bf4f3c9c284290c5e4dd4a05827d008632045ef8c858a6232925efc55d0ad6080c2938567156a328c642807700e22f7c65a88bb02b6126a651c55d0ad6080c29383c5156932062ae856b0406149c6758ca319024012a05c2e919dd4f3e67f9385279d500e67f93cf854232229c2d5f71a1d4dd66739375194a0dfc9a8538183d632da9bacd190a62026441f87ff202253e29a8c5690ad60ea2723c03b1c8d4c8e2378090a643190428752a18c824a82986c53109862f920d5c1f103550d0e1e88342a59f14ac2939246a54314ac294862926e94a56237808ca50b32940ea8c889903328c0ea8c80a4ff1574ae04ef39e52368c1678ef2a4a309d41c74f3d827a315a695c4c31a5533de79e8cf71c060da471252478c561bb281cc6f9207148de0b881a692630c9c498455387ee154a8c0c57d2301488e1168254a427070cc1051df8b0660628dcc1552e8540ee310903a933f17344cf44398c4e10e28bfc2c929cd0d0e1b28342a28b160ca1140318c4600c2767c03929411c963928ecea22f00e4b984d0d85ce34122e8c2ed1a1912f605884bc898b1744262470b8b161c2a867c5db280539ee2ed8e7aa14f162c867509daf8e4e0280dd7e9203511062ec84409fe716b47f950678b02491a7cec581214d207e193881e9f27177cb124f638bae5792770c58b23713b662c4920c9d9f1be4b724e9d8dfe427274dc3c12e553a562eb96b8887300cc21c4e8d8e8e45149424e8b9f6a57ac73ec2890759394e01a934c9c532b1c0c38b329c2f1c949904dff80860e1413c4de38bae49426ebceeb1d9a0a3c79a4d5b9bae378c76c82a11ab5378e7708dd79bae378c14b8d689bc73c6c6ebc2950532358a6e6cdd71b9a3adc14a8eac9baf3a74770829b1db13736147987e9a6b17a42e3856b048134ce1348007003602ac0e44cc384f609e42fe8007058132b674284c31cf9279611380c117c926ce7468e510d723a2a4d6c1cb2c0d260e2ff922292ff173c6564577a20a15dc87e496d821e506a3adc6b52fc51d4635a811f0eb65f8c3a8938491db1ad40df811f2fc6091c475c573252923862618f769173025c07c90c28f3706b401081c11fb519c61dd95ee817f174c05f818d0445156e18e90b4824355ec13e40e78f3604848a1855b01ce22e40378671139622dcb5084fe8ce31e6c090914301ce156c03788b90ce20cbcb2b869d2d1a48ba338c79b118a226c0e9c5872dfe5b3a090c55b01ce08b445c860f0036182400a86b703a610043b0806f0242375cc4a92a0855f03d46e841d38c1e182435b855b1172074c4d989ce83a7183c30486b70ab61e6c38e80e7117223840e985b10bb2176c15789fb13ee27947e7896d0d124f3a157c5db0bb216c407388b90f36156c30786090d6e238435398950e623a5415785872d9e3a1c42188450a32147c840800d003e47ccaa381ad1bfd0abe4f791f30db626220e9c8b90ab6183c30486b722fe22e4073879b0ab6183c30486b711c21c744fd81d3066a10541d882af01de5d6c2ac9268855f0c54158896d064239320e9c9fb0b0e22e4073879b0c1e182435b88e12d9e210c8fa8fff041608b40e984270a52006c00a81211306232407a84ff0ce214dc6eb86a10b8e12bc1578dcd11d60f8c52748e1924e24bc2c386a70be613fc421889b2e6a0cd407795a71ca60c84482455b8f36039c2ad88e111da08b44938255126747348fe89890bda27ba476c60f0c121adc47688e10ab6039c45c89330d4e27ea499c9fb07ee1d847c948ed91c2156c4e548e18ab61e6c073822d0b0e095447087610be621147f188ed122a47348fe897d23c6270a476c55b11c2161c3b085f31092475cb7c879a91c323842ad879b20ce039c11682570c1218044e788ed02b619547cf48ed8c12180432a885e91c3156c073822d04ae09542c388b90be6210c8fa90ab2b9a))) (q (ReplayFast.packedGroup 6 0x29a65348f2c9873082488c4c158b364baa5d5c18517092d5e060822095df2a445528cc515e927968a18afc937726ec62989e5187262dc6378c6d2ebe4a724ddd0a3175626ec1258aef16ae31b408388432156279461c81cb049a62dc63787110de61d1c34e8cd518d6277608f89dba84256224ddc9dd21462eac4dd8aef13b62f961e5946c9377428c5d589e5187231b45ab9005182a0f1cc5795bd117626ec5f250a398da62dc63789e51872256c5ab49e5a1462794c5c8c5293cb428cabe8c6d0b0e2d5cbf888bb30c22114840975f2146082cc5f8aef07962792bf8cb5721465fc4c598c53317e2bbc1e598b32976314ac5fcc6d214606d49d497db182962e6c5c957cb167428cc5c97f1afe22eaaabed09f17552796ade89e4a147428c62998b3182a0edcabe58b3b1724e0c5d5557da146314cc5c8bab316e31bc6368b57109a42bc42798b30ff622ecbda957d17c9428e636975f16ae27744ed98bf318222ec126824f17562bbc0da93a921463052c60cc6d2ebe62dc63786f318da161c2f8884923ae211c40d832d28ae1c0c36183bb0da21a04b6b8c14b17f62dc6378c6d2ce70ec4b3958bd909e1e3cab458b7b16e450c62958bb876e5b8ab07c3312c1d452e197914ab1732d5c63698b718de173c2a9895b18720fdc8578c152af65c7c5f258b798da1c5c5de8b56b1670fd41fb8c39221e2eaab6ec3c52dba4892c58cf831d860b5c6db517ba2f6146a912c58d244962b6033986ab12b3c54759828f1db961fe01f974ca6eb09ac132836083134dd40c48a88b0c35d7c2f7410b821612ccc0c537981ce17949bc585d9d8e3cac1688dbab0b33cac1628f08b04b164c0f8979eb043164cc0fc5270946589ac01d8031d81347668e8f46b03b56dc9ef8738b033001400780eab02b1c741f7580d858e3c12674cf2d19d23c2ac01cf03058a3c92bffce352ff339241628e4cac7b3c2cb1e8f2cafc71094213850701cd5f2e78a8dad05aa3d4a1a5c34b20415ece05290572f1719ec39e4eff814a3bfabbdc0a505815dde2ec87190dbe1ceaba1d2c1002e001c2ec942b309216449ae5739a2025e5277ccef917fd5cce005801d034e4c4ab95c20b036a6174c0453ed80324fb2b91cf2b1b760b1c7844ef39de63c52b84c647062d3bce707835d1e2533a61638dbc992f33c467482c7192d36767798d9d2e120b1c6dc57099e0e367616a82c91b395bfe00b800901d55be629397feadcb185437c96e500415bde1a983aeadcb0d4c3674fdd978e2f2458a8bbb12b62da2752c00b003a06b2115c18f23c63f741154ea19d423a92b65c69d0d4e142c60e56c5831e174c7efcfdf23c53bc60c78ef0ad830ef472e4f9d82260722778c6db1f393a967788ea4ad7309bc1908ea4ad57164c70556a1ac0e0eb40b89336ad270fe4733543f905628aa822c42b09913bfe01a80ea9df32e14611887118413bd608f80e69d1b1a9c7464e0b8bb249ac8224e07838650fc1014e059c0a381c77f83651de938167028e0b06ba3be2702c36b06be3812822cedf21cd3bf60ba821e9d433bf47504eb9801205d48224ea19d420b2475c5691802e0024071568784de0eec75254cb8b9e532a9bec1eb006e0692930c5fd0bfe49841604f1d8c724df2778cf1d1de159ee0609362acef0ef40c2858f2d8158be18d81291af94fce960964927e558961c39466ac371ac437d90fc9c8b391473182911c713f161e28fc4a6d7019ca3549d5a6d63eb238fc6fd039627541d646c78e3e1b1c3ae4f419cb23d04889904d2c253d067a08e599cba39641ad835f06ba39cc71a95fd1bed50362e285b12819584e72e8e3506ce37da987c71d2053176c9874f6d8b86086c81484f09e833d04bc99009001251d27a0c0432bda17fc13f4e1b9e963af47a0836906ce3db48268e1a9e833d2c75e835b1e8157be2e29242abcb093c04081fca623070498855c18e3a1fb2addc5170d3213b2adcc6990bb64eca75bceb7053e0a847564eb79e360a7475b53c787624f1aab4c0c12ff12ef6426884923ae173cb3b8bbd2ab531f62598c7ca5b303fc3b28782903b206c5ec910b25ee1c0a3d5c0c30f56207496c93f49003187ca3888010d152f562e78bd51f61551e9ab8bb4aa2306a491b838ea9fb53f462e85ed174153f6426884521023f8c42591e3173d53e634984f0a9eb14fc58a54f38bb258ba949c6ef0aaa4a4aa73c21307e65c22a5cc1cb023152868d0906aa8eb0e04ad954718c3e00b421a4cbf85d2401a3b8c7712075050e0a18147197e15e2643c5fb190d51462ed84eea84f175c8ca54238c5e1952a0fc5db09d532b66568d8ea77b173c9de8220a81717042d794b88e431c7c39090c7283d500eb659182a79f33dcaf68362a7235e2c72c538f9ede51c47a3538584ce09a418852e9800a4ba29b4c18507724da29bac18f030a2b72960c00725814d8632783aea69f196c7c3418983122d22986c62d0c56439a8c6c65b1ea1426e1de9434a00b173c9c74d3180120232695c5cf223d34761ae8e269a1319242364ceb80865d3266fc1cb021a091a66dc52d2f951fe638883f5080a426c9a787f899b306a49b04ca39a5634c25f5cbeb0d4e2fca646c3c9040532063978394907f130c685480589164aaa3e7c8530829189635c8d1c867f0cfc67387cf052e189440282e3193d201664087ce8c4b) (q (ReplayFast.packedGroup 6 0x20ac7ff88bb17e60cc44f889f5042226ecaed901f0d3a2e943618dfd0cc231d407a936d0a6e04cc0988559037206ec04d80250e061db430e885b0d152e9634c8c67176202d45d282f8976322ecaed9234974b404cadc49f38e22256c2c3884d1086211c42790ab17b21e3c95b92c725d622ec34e8bb1096637f45d289d1865a01d4b3443bf93ee27cc01041b78366274477c9005020e213c42487fb23ae4e2c37e81b703965e6c3ad85b10b8a4bc434e83bf2743039c37e9099181653dc4128b18836f274477c8107109e1fec423910b04aa0efc0db538b9df2041c42787fb108642ac0d989d113764e2c9d093bd18be1c4496392eb0d3a31642859770a77b213c3fd83bea7432edc5cf871107ea250c3a5840917621a7428588baa717041c4218fff12b6024c62f4ef993a206cc56e8bff97fe2b9e38b8bbc93a306cc4dd91430b9e2b9c0838845108e213c840881b0f1e274445d91871df222f45f983c72b7a094c0e585db0d324dc4368873f0b8a091c07788bb2bb64e8277cc5cf29462b9a4e8c107108642ac80285cf07a262bc19a8ef9078e4adc9c589d117e54e2e4fb83c72fd20cd406f869125a21a6417a82f9056609d413991492036400c1a39206a56f1c444ad92c725d61a742858bb095cf2bf4388895b154a4f64c57884d1086211c8558bd9258e4bac34e8af5096637f408f8ae72602581423c518784225a8a61fc0ef0ced2ffe2e78add253a2bf25e6c4111ccd268e2098f209343176c34c95a8917b308c8028afc836726ec0d988bd167a26842c389a3117617cc42787fb16920cbc0e18921124646a4b228b2e93472d244908923043a461c59783b7299e213c3fd9635236e2c824d0c1b3117a26ec59e89471176161c2f988471092206c8eb89a122862d924d0c6f30bb631b44d083271641268636198830e0522f60d989bb117a26848ea8c2c934326848a18c449343268c4d085cf0be2210c8fa90ab179a2e4cba396d5023e30cca198c3e979b173c4a388bb0be221248eb884f0f1e211c5ec881b108642ac8fa8fff240230fc2c385db0de612cc196901f0e061b0c34e86d10d0237f4619873f00ea1c34b344947879652ea4a2c3c930de2ffa45ec1b31376251445e89472f7222ec8cf80ef0b9e5ed429f8e5b1799251e2e78b9f128e22ec90698bb17094836abd894b8ab62dd24a3cb9f1296251c2e7821d230e2e142f8884f0ff65eba8c3d557068a461a10ec0d7096e08740819586a37b0c9cbfa50af81c256525e2d0af178922f64a281b3137622f438e8bbd117a1d84c0d855b0a7d22f6426884923ae270c4df81c30b9e1c748d48c0b117a1bf4b2b869d0d6a316483986c111760c848db8b18a3531c741a28e9d07ce0afc86748bd98be1bcc45e4bd784ae39d24a2c1b3137654840e183cb2fd22f5c4a5894512930d14aab90c1264e0ea474e82bd057e1be48d44945aa422e14a90894512920f2c20085cf228631b45db94bb16ea22ec0608327277a5fd4426818b02fa210c422884f215642043c78227026a1694107804d300a4ada61cd0ed05e92f5e1e597e90386450c38e8c6d297622ec5eb8345224247cc860919b1d3a170c15f8309060e433c60dc50f01cd2f5e10585cf109a21148408bd72d462fca5ebc84d1092475c427878f108e206c4229081108647d47ff85870b9e2f5c5e2920101820c9c4988c1b0f3a04d4259817900ce4c7c98e4bd78de6082c4ae4bcd81825fd20d9c9bb03662cf45e691c515222d2412a8b0f2af201bc5b288bb2cae1a7427f9646979b2a442c4914316ca1bcc5e69383165e0ef48de8fac979b450c5b286f3152255f459788f1877a49a20d9c9bb11e25fc40d98bd717fe30e4616884d109e1fec423881b0786268c4d085890bb65e6c2e2920d29ee2f32906c5db188a4dec6fcc6d129d530e6616884d10863ffc12a8b93302e06d4105806f188a22ec38b936d2dd92f5ebf881b3109a211484088f10b9e06149d4938b044a06c461c8b92975730e411241b3afe24714bf889bb04aa06ccb7983ffacae430433c96f50e3a586c35a80e7219d076e0838847221606de5cf81b500de432c45d41b3afe2095447881a9036e041c4218fff03b61d0cb2b81b3170a06d4105806f0d6a22ec9b68c1a83b706dc3b08bab2c3106de60596e1173d06ce08388472216211484085890b9e06141da8df90442076c5eb920d044a0ffc01281b3036e25244a2820f314d2eaec0b8bab1c016186865855922911a4634882b505e95fc647889bb22865fc4c30923f188961860e585db0e3a23bc10c909f233e4e0cb7a83eb07da0d44c30841308220c1c1d686ff1f7644c439f86390c563732c30c71d0bb64424a4386ecafe3450c2e797f129463112bf8d1432afa48fcb0ccbb72dc2308aabed6f50e3a0d14bed83c721820e9412982bf05120c24867850b01cd48fe2e794a298df06145064c6d8d324c3c9ff833105622bbe7fc82f091e7104c70748f195a223c48e28add04aa2a94b0c8afd2cae1a7435a806f15de22ea478c9bb15a223cc47885cf13ca31bc8f88c6c98df467ca5e80ef0be25d8c57a4c6d8b9e17c4552820b108a42046378c6d1176094c72683312d462ad2636cac30bb60cd48db8ab504de31b2637cc6f21470cb445d4c6f864246dc55a4c6d9d4e513ca338fca98d7035c91f4c5389b60be24b6c24d12d9) (ReplayFast.packedGroup 6 0x39cb2a519da33a30840c28bb5036a082c8a18c79022a26ec2ea93d921361bcc3cc8775210221fc4ae519d836e27bc4f691f0a12f00f491b488982f2222278cc5c10b860faa63ac5ad077f170439d41b7877e06dc5689143188a1bcc5f5c115137627de2e69148917b031cb2043bf822a26ec0db93d9077e22f45488b2f077a450c5b286f3022a26ec2e69456917b08448a188bd12b627dc5529445108a62bc8408afda7ea22ea4fbc8bd13d31734a5149dd84a639d21dfc1b727b204544dd83bf288a210c855914311222d94587871125d64b1c4ee8b5c877f06dc9ec811513760efca2288432156450c57e895b0e224bac9638aa515ea277634e81cb315e27721dfc1b7228610040838843215604544dd8845210227044f4811513760efcc578107109e1e3c2e694a3117604544dd95db00e251aa1dfc3c7022a26ec19895bd04a617341df94a3176d0efe0838847103617344ad81b52eb627dc0779149078a17acc4f937118ce05e436890eb07220e541a38273077e4274082869d25f231d24f4cbf310a6256c38886f30e8e2dd4c328bea938308441eb41b798862d8c10881151376175457d81b71842450c63c89c1315e4da445d41b7836e450c63c86f313d222ec57d83c706620f14196807122823c6c78c8d5f092a31924f4c33713d2332a77cd3191eed33162e085c31f9d2ec637995f8822b2ec425f81b3022a310c6628e0dafb630841e583bb1cb9331625f81b3198a308408a84bf0366310c5d8824f117631b45f883270796347420983bb1e2934761dd8f56998b2ec425f81b3022a310c4f789ed178b070c8d44bb1822a12fc0d98c431762427c25f81b317622d8c5e281a918424fe457d4c6f9ea60b4c7594bb19762093445d8c6f0822104c08a84bf0366310c10c8afb16c61c741f58345035230840c283bd065a3832637c115097e06cc6218bb104324e642ed871d2212521c9c483ea976312fc0d9914318f2094c5d88411097e06cc5b18afb178a06a46378c20978b12fc0d981152afa310a5d8c4bf03662ed45b18afb27b21bcc19a841707621c2443e879f2b6206141e38c20974b03046cb49f5844247ec09a4115822a12fc0d98bf1036e2e944fa83cb13de27b4a36969317692e9612788bb064e27d41258bb507f228364d18f6e836f06dc4fad14318f106de57d8b6317e227040e598af117603040db82451b16394c0388d48836f2fc4c5788bb064e06dc208840d1e59268610b94b8822b04541e584bf03660454ade81c3049e22ec4d08c790bce1bf44fa832d066233bc79393d71e4927d632d832d13e33e1c2098f269343093c45d824b176a1bcc932950310a2202407780f518e63f4c63280752e7904564d08114836f093445d83c50ada104c7ab4115836e12fc0d983c7022a0cdc4f484149383270457d49e9849a2bec63c89c1ab4a2ed24dec3f91edd15b619697e0822b06dc1e395072b7a06dc25f81b3078e2bec45d8c790de654dc5da86990bb6072c4f7973307a2104c08a8179137a15b439f85c5048e03bc08f8c730d4e5cd43cb90948adb1a642ed97330ada1ca41c5904d05f2573c9a880e124aa069c867816f254d045663c8afb0de654dc5da89ef117626f408a8c7302371a9c66a888f23ae407a08ac699096614447e994510476046c08a80e1257d26f657d88bb18ca25fe1e291409123564c5b241b7835212fc0d981b711222bec9fc8b62912306dc0d484bf03662d8c57d81851c4e1044506454b9eae389c68e836b20123e420dbc4bf184206ce4dd81b30136152c5a481b70f5e2c3a0dbc1b71176152c5a494cf109e1fec440c32f10cd06de2a581b71692533c08688492c425de22a5d143036f06dc5b29737169106de0db854b15221d2e1e58923124251b22a5c1b716ca16242a588bb1f5a210c42390ab17b21c4466a8b5d0966047c7e99301233a2d422a5c58916ca1c442a58b4907ea22043a596f11121220634e86a70a162d722a5d8af036f2d945878195aa06210c2f9854d0a9646b204dc1b3137606dc04d81951102173c91e88bb07825b8a440c881163220ac91e88ba9103220438b92f10d3a23b491e8c591176252e19689e891031a642ed81bf0b9e317c388884d108642ac3b092eb18b2047c7e98247189a1714c448a7a8ff30ad4b3546d9a82a044c12246d58da241ea331c17925e506560d981b701361fe410885cf032a198c4a583f3110248b2331c9bb0e2e198c1ac85db0386213442491d725e21a7435a93a08cc708442e7866312960fcc440971f1789198e3318c0a832b26ec0d983d1036e026c3fc85e70e2e176cc2a86fd03861b540ca83c92a9e53da0cac19523ba2e120cac2c3039e08442e794e707e627c44f990e3044e00a42f8897f1086025c7ff80cd212e1dec0dc8793076e065236ac3d10ff2179c38b85db30aa26fc33194f71815198e426884923ae211c40d88452102210c8fa8b9f138226f410885cf29fa062c0be822725e21a7435a8c59077659bc35d94570db21b542aa86f5252613dc04b80f90cc527ce10885cf07e6220420389f1044e049c4bf49f18f4642047ff884530cd216e5cf8cc518b11fe62e7868b0782539c3fc8bb68d172e7c4ad8c5e8137450c0d981b70136187612581bf07960914bf4811f01ce51b204dc9bb13e62edc2c3884d1086211c427884910361e3c8eb89471176)))) (q (q (ReplayFast.packedGroup 6 0xc947264ac3821e508487d4ab58dfa4452552d863282a039c7ce49ef9bee39a42988e7293db1c5c3ae49db84320fc24aec4d309be171a4a2c2f130fe0bd2490c2f12c3a0bd2448c6b501ce431a440c29f1d4d207e08791068cc71a9caad41dbae1639320dbc1db036e06cc33188911176030c197881f109a5d6442780ef0ff65914440919f241a2e12440c5d501862134422908127720cbc427878f0ff65d6407781c3172625141238209232e05e45db481f81860cbc2ea8bb51102310ca5e919f18e603bc2538fb9103e1e345f887f72af6591461048818422089c84087f31101224691e91d51769198e0db81db0366198c105892111222134422908107ae435c5f9957b23ba308a490c6630f5e435c622466392421c8cb2b91cd0d3a2ef433149218f5e47546214887850e0c24b8d41b383b606dc08a89bb0366221c45d832f124231e43b087b9188625745da81bf0432091c077811f18e61a9cb9a923092bb0454116892387ee487a490c9bb110e22ec19783c122d621b634e86c1305e21b2443c887112248f45da4891a1ae31e2443c9ed13de48f45da87af1886595c5e2869d0cc73084b8897ae87ab12cc6fe86ad0d66597430c8fbb07a90ffe9ff869915dd076e08a8c5d0366076c62f8587288a213c3c781b707fe06fc91e88bb0cc630b410c97b5048e1a2e9168b188cc731742c39445108642ac25f85cf0422153c3888c59258e047c34e89da87ff045462e81b318be161ca2288471036211484085cf0de62e7c345820b185a2bf44e189bf242a257460541db822a31740d98587288a21143f790810b9e06dc0ed88ed247a316445d84a72c862c64bda98011859076e08a8c5d0366161ca228845210206dc5cf820b15fa317438b8b9f0416161ca2288471036211484088430b9e070c978869d0d6a316497c8fa11f261c2462691e90762198a0e9d6b32c6906de08a81db07fe22440db8afb109a211442790810ff6074c45d825b065e427cb228aa51586082c1eb957b1569074e8878115154a09549ab41b783b60ffc2ea83c3036e074cb7188ba83a722448878115036e224412a96f303a6076a0dbc1db112204541ff81b71176096c197909f176a221cbd28c792cda31ca448c11503b6224457d8bff15a122460ed889112424ef4083492198865e9c63c489183b61c5c978869d07861d2e195918a87ff1d2c0ed81b315f626ec08a83ff18f21d84c0d8bf1064a221c8e28bb487ff1d2c0ed81b315f626ec9ec8115112222ec12d832f213e2ed40da8fc307fe3082448c74b036606de88781b68e9706cc0ed8afb18860f0c83b8bb51376224449088bb227a1fd440d910b0e9524864f689ef0396337c08690eb2fda19da448c1db03662bec1e193d918ca224445d913d228201cc3fa855917b922460d981db15f6310cbd38c7913762244ad58c72912306cc2cb81db15f6310cbd38c79078641dc5da81cb0e2e4bc437e85e713da27bc4dd811509ea337c35886ab0b7e318c1d690cf079d216e87c95712c85076e42d811515ba3174448825b213e076a448c85b221e04541198b9e90b70454616811515ba31742e7885b2946317a42dc11518ba06cc56e8107108a42044e08b19200a302c4e189bf0e2e216c0e58bd329ed216e37e811515ba31740d984bf0b1e2e7c12a81b5253e01bc07788bb25e2562c34e885a90270c341e783ac8f435fb4812474ba1961564ab9461da44a01dc3d08812836f045462e82552a8d045630e81b7022a1d2c58741158c3a06dc5b181151376173444885870bde21248eb892112460f2c0e18c332e5a2c825bad0f92c8603bcc4d48918c3a2cf430e8b63022a26ec2e685870bde210c85591431121252637c83a88c3b25240db861d2a4204544dd871d1a3a2fac45d884d108a42043f78d2b16ea3f3c10493f498670cc46194d2b8baa5a8c2d196429a3b04544a48beb137622ec633d6653016211257ac3cd2975252630e81b71c1a06dc30e81c3079627b44f78115049e25246108d1d08262bd4619cfd127fe0ac42d883511d162bbe5778fca95eb26ec45d80c301d241d45f8494983860f2c4a449e5a87a0bc230ec1b70c3a04544dd8beb1176279457a987118852ede196813500ce01d47f48c3295eb04544dd8beb1176279457a987117692bd65f58bb713ca04544dd8af511752fae4a381b6976f06dc8a18c79188a251c45d8bb71056583c5f94bb7a28604544dd81b713ca251c5f58c671176030c63c8bb71a561044b32975d109e070c0bc878f1fd2019caed81349a5706dc8a18c45128e31e445d882b17e60f2ca834beb9176450c63c8ed71a552bd6a8198988a9f129c2a749e5841608445c941b7836e450c5b286f315222fac5b141b7836e35e44f28afb022a26ec2ea8d83302622ec4268845109e21243f7878f23ae5ed455a83270d1243e4b2189312a621a7425280ef2b122bd28cec0c32eb1360e6bc8afb022a26ec0db89e50baa2a9410585f1108a211c840881b23e22b0c9ec86f312b935e66c18107109e1e3c6bc919ca46b562428f4d79836e08646bc88bb2f6a100484f919f10a648b607789309b0704544dd81b7233a604c45d80c3270606a46108185297a5ed428f80e91b0547ee0ad814f1b8946768ce81b7022a26ec8a191f12c321754a5151f1adea0d141e390c12242466c78c91d9057e0a2418383090a1e) (q (ReplayFast.packedGroup 6 0x1b6408998390ae607ac4194c3f837e4c447f48067010a30fc09654878182048c4fd89f9058630949b18c790b26176470590b5254f09bc6cc50b58bd25a4461184a3290d2bee0ed8afb15ce483491e884d108e206c4228fe32102173c0df8401306a291c53088c9118e438c9dc8179016a55fc52983c925a24a9c74583c1216a397418d823b05f2535c13994b8aaff48f48f188bb25db164c2ec8df521e94a9e0df83c92fd24b44745824724a31d84a864ff384321c8cbe6961b17ba039cbfe85e90a4e164c2ec9251252653cc2e386df254e3fca949cbdd01ce5ff42c985d924a243d257dc1db241a1004949913d037e1bf484c83c911da039c68e819d15f614fc976873118b144f691e871725e21a74add81b7227a29441db8c48a27b0f0489e957f203d56ee0df86fd213223b4073943d0b261d62abec32f18025c44b22535d8ff25952949c1db241a100494983c907824d5e3b08f56a52748f453f8c47042227ec4fc8c25076e500463c943d227a311c1088c25280231e42c985d921ea1b441db87f510361c12906c4012f6a14fa883c0c1241a08827dbc0c1220d308e07485d728a52e169ae82f895a34f54557d30d0ca90d0652f8fb71875076e2008aaf04aa0d040ed8ad100de156c54b4ad188022abc12a834100de2a9a557cc230ab62b445578b8498472e141a0910f03b62adc55685cf25392e165c2855b08025e6c2e28b8515fe4bc434e83c12e252e160ed988695a3443c1a0c341170a308c426884f0ff62b44b1a971f07ee4a4c4ff4ad1868210043a18761170a096c0ed9671152d0d061a0855b15a14a4e42688452102173c41596a30412082cabe91f315352b461a085cf15a2076c55c8a9714021c5c97886fd0d6a41cc559434195a2076c57f8ab7141e2a9c1a08af7230b1c5cb424ad195a2156c56885cf0802096c0ed8ab925262802568c40104b6076c57f8ab7039645ac122830515a1308e5c281db156e283c55380c10646082c1fb91852d52166cadd4b8583b610049ab85cf109a4a74422908118462ab45028b852d454d5e200825b03b62adc50783230f72427c56941dba6ae076caf0c5cf2f6d4d5e20095e12c1609549ab8aa6ac1757840ed910f155f2abc56955e183b61d0c200876104b65784b388aa6abc310040ed8a0f065e1ee48998ad283b747540ed49f38dfa072c409824483b727cc38b95e108022b4c10881db04aa2a9c1f9806f141e4364b428af683b7578447b88f513e61bf420081cb2f3616c410a94f703b60ccc56283b708020f3c1d4832b06ae260c78d41db8e2e100412d8a0f2a660cbc0ed49f3abc2100457f89f30ec22134554884710365e6c2d885c52c0a1ceaaf0d5e12af65bd4b2b84012f6a0954b05884d108e206cb0d93ff05621ad41a8942901ce3ed4b028fcaac171004b808ac4ac0b1b449e455e188025ed4aedc2552de527ce200822d04aa2b5457f89f300de28423d2c7a50fe956eeaf087f090cf42043f98866a11f174c84755b9a9f65bd47da55b186564722847c1870786423a8e4c3c13061423e84785592c151c1e8e48706ab574b4c0db55a9ab021b660df86d8a8671a9c360886123ea42aca194dcf9b9e0fb2024c71d00924094c4087ec86e70dcc9bd5595a7aa3e1aac5d89304f1268e4d18e669fe7170c7f947278e4e5a3a9f1c5fb27c553e62ed94f8ab0f037cadd49db8e46276aa38c4c328e1394e09b8e52a8e70ba4a3951df8ba6477a5a4c11516914da62c99368a5ef162c97b5535803e5d22907d6f52f75408e90790228aff15fca9a47edadea1fb22cfc5710b3d3fce2dd8ff29a7f34fcbe48129312d55f61db83c3153155c601082b305e14d86053969e840f081c37f9360991b070c64644778b1611daaa3c2190e46467c281965699c30f0c6705531a61a194aa7ec6fd0eb5521e2e294b8a8db06640bb543d833e070c36c81bf033e06640f69839050e581a25dc5e50dfe12eaa10d2252271378e5ee80e7233e08642c9925102ee378ca5c53f9884a109c60d47598e2e1764a7996e921e91c863908758a5275b8c8b5953307624a4a9d0c25b24de15dc18597e6a7173ed48cc42079fd6081c30c5389917661c404d4f3186563cc29b4c19f1bc54bce97897e911214b6644890fca5ab149cc4552b784324ada95fd0ff11212a960228aa4a56f5f3408c52a79fd65ec2949c30d156949460cc819f022548b69129404a4570ccc7965225a62a17c290fc50901cd48666a48e41052638d2907c26704d20c3a906d20f025947c607393ca97e3595463942b98b621714a7542b797e20e3a146c2b9056e186401086ff051947763739250a22b0674139838ca20f031c53a50f985ae362a878d23d14fd431e2d585bb09e13e862df82469f273eec9d943b5876a102a76bc4012389383610891d2841f438c5cb420d8b461694107820d29524b626c1c9310d4e5cd43c34d7984de2fd2695c1bf1a3b0ea41d68347050e60e2639c19d18b309cc1ca4c458bb643c2611c40122652ffe27684ef087a4b525f9c57f00ea10aca35922b08f52fc690c838c97d708647e74bdd823e5ff25e9c2fd1e152ef608997fc976f096c73a4b93831e38a25c2c2092f352bf6314912e95f71c5c96881c307921bf4aa792f10a7e224430094f6910f4b4438b81c307921bf4aa792f130d246d41d68e8b110d0d36370834c95a3) (ReplayFast.packedGroup 6 0xf0c20089f31bf21c1a3d8c049039e10048e28cdd170d1e9688793a08e9701242c783c3039e10043a582550f4a1ec44268ad1108e442cabd8937302e52940da938d1db201bc83481b702f21764444984921ea108c2b1909929ee62a453049378f62213442787fb108a42042e787a525a201241e189a50e2e4bc435a86b101ce24dc88693b9081606dc05a831b099a4e2a49bc9a50e2e4bc435a80e70d621a743d287b115a240a4abd85cf25a21d2c02483c3126e2e3c5c8938b284206dc2ab93ae934b1e943d8884d108a42042e780490e962694bd390e3221a05e40db886f0bd62ea24d2c7a52af61ec4426884710361d2c0248b970de655ca3d8c7a50092073c200874b04aa0f0cabd8bb5036a30d438b92f10d6a1ac4073806f20ee297c4d28c412c6639ec3d88c3a986b01245da87a52af6073c200874b04aa588c02481b504160f0c200806f20ee45b41948a5e976b1e94abd80490e96253c4a68b952f4e2ee438b92f129ee1a742ed85d906562ed40db4ae78e2e4bc435a80e70d623f4439296f51f6a310c5ed47a58f4a2b9c61a47a5986a1c5c97886b501ce01240e784010e9609541e18ce1130e2e1c037907714a2300419787a499c3012466ec18519c131e680195a298cb2ee4bd38b9493e701242c785590de63f0c612474b93e6100402481cf2f3616c40e5874b0dfa1d6c84c8c4981ce53da3a5c4010092073cbcd85c50ec21d2c15c49f3865627ca621c6e52dd127ce2008049039e30d44f9825b07860f3c1998f14987f06149e249f3880245ac02481cf13e530d62008049039e0f0c3b0832b2d32096c19983cf1e3d2ed602481870786102c3f987f721023f8c8eb910d0442477c9588c3a97570a3c7644afb838a085488c4ad1809229c636886e9230206da444c049078615940d8888921e924ce42688452102173c02483c3039e10049dd818503622eaa3a5d13f0da2423c0db4737a18a213a09ec1c30b265ddc7fd813c80934754024472785624ffc7e883511f6a24845ed455b84ae5bca23ac16104ad101636881db85723f4209ec4bb0c310126024813d07820fdc1058ff0825b5d942e34049825a253c4a6813d03b60f0402483c908ea485420244758782100451c825706522904725917d1729012609683c1027a1bcc3a181db170e4b4c5da80490bb2164c2938b87038610043b0832b24562ddc705826f1da233745684049825a0f0409e86f325a62ed40ed84011472095c1948a4108162e543f987f52102206c7708ba70092485c8794049947217644a7894d175a030c11081792a7a0122202ca41172904f609e871707824bc434e874a827b101409e81db14fe27ec4fc81c308020f043b0806f2b621ebc3688c470e3a485470b8c250bda31e42c985d9314643d439b87c303da3a2c6bc8eba880b076c0e1813d025a253c5dc8a390e2e1bf4978832b078211d45da8c49170e0f24968888730d20eb420292f316ee4154184862f1d4111d61e0871706564bc4358869d129e25340e185270b2617643ac9205155e06640cf93cb080a07c40f68475174e472c81b969d2ac61b7c0af847d314511d61e0967d10ca556a202d8691e350d0639794ff2ca908d61a6961b0bb63eec7e596330e4e5952103c14f029607fa09ec13d025a1004091825703b6070c1e482070e2e61a4bcb4207880204b4091825708025bca09ec34103b6081c09e871725e21a743d7957c827b1004b118c25188e17b463c85930bda31e42ec83b7041641e4202964b0a9a155c3f887f30fea1b447ff908117b2628c87a823527ea10a40bc813d044243cc092847518d1081e0968bb9170e1c5c1034341825a1004091825703b60d04aab81c307920d148e69327075227ec38e90a50fd90d0609684010246095c0ed83410386048c200855b12661bf419790990f4a5f12436c531036d1e96b0d93ff05620d44a148fb51f961b448e4455b865230941db820b0246100420587f321024fd409e87611caa606c19c4341825a1c745dc8b87040f4bc41db832f10d904b62ad95e10ab6076c1e0812d270649143798a411886476c2c087a4825b30d491e812d076e294419187b918022f74bfe8c1d01de360a096c6f3148248f40df83410de630d438e8bdd01ce48f40df831d08161fd440d812d14a24b4c77088bb14e251b42ec96b7256d04b618e840b0fee1e343fa881b0fe61f6c84082190e3a5f34bfe80ef17ba039c0df910501820884096817900ea30fc0fc82072b565d4c384420784321c74be697fd01de2f7407381bf0bd2149c6f194f325261c942ec8afb0da2081c137833b06e130fe20587f32102030411081790fee1e340df9107187e164c60892d318c930d61e08743186a0f242009356986b0f0491e86f3037e29049068341934e269460092d3188650f49698c4314be0ca420587f30fea1fdc840881b0f1a3b8461a906b18764fd4104824701de0d0257dcfb9182d219e0cb834724f91b666b081251bb9156e57d855b15f6076c0df88670db2347438b8325079261a41e08f149a3b48f452883b7227a3fcc137945911751b660ed8afb10ce23b407381bf21e20f2437e91b52fd234741a486d90e2e45aca96963304ee0e52878cafb0646076c433871725e21a7489e97fd061a2ad41d8918a90cf43c4191948706b24e0cb2f8c470ba6219c8c346d9879206fc0ce81971a56))) (q (q (ReplayFast.packedGroup 6 0x23dcae287270bf60a24ad087691c451fe61168a0f04a60cc43dbc32d1c9904f60248c0d03a6082c3fc81d3009231843798b1915be271c60689c9027a30bcb1195030f6e21cc4e285d518aa5db47708c4e827b012456f81c30bb2164c29389cb138e1c743928a230ec21cf4692868f1f6a04f492a85191f01288e3b0981a9393074c116855a938b564c446881b11164204105926523ce438c1ae92de8faf149c9b047ab955e39b21fdd2650a9a593a0ebc3bb2cf9074e3d581d703a62e1c6128bc703960fec3eb8c010b1e2714c5783311799271637983b10822091438488732156047c66a8c1c87f7073c1fd894dab8a3d5a1fdc1cf2b8a56f420998112b8e3c520e9c7ab03ae06140e98b7707f6389c1de8f5706623cb47c3939d28ca191caff8bab1dd10fee5dc894f129a06140e7858f077a1bcc1fd840f0e1221cc43a887d21561f6c3cf9095147227145ca871119aa1d1c5d9869d022258ac18b8ba70cb60a1c03b8e1f290635ba4e2c2b127fe1c9cac6833b072e17ec3b4836f1dca0a3c79343fb9772319408a83bd030a38541fd84339ea2196c4c191cb2bda195432383a487f70fec0e782532b79074e3d5818503ae073c0e984331c4e4ba4c5789c5148910ce3d581d703a6061421983bd315e291472e8775882630fa0e9c185039e1dd40e989c9086710cc208909e9393073c5118775830a073cbda87750866389c97498af06623cb420d93ef1ae60a747648ceb1f0d27160388e7527de35ca219c3b1039610442078245282a10ccc57811f14fe297c53c858f0de64f7466a4775877a5ed42ec8e150eea57b42ff86070caa3d423bad5cf074a0a245578f508d471f0cc514433839e37dc72681a5007a00dc1b9d7411b150cf60e78cd883af0124606804916321eac5d081d70092318419e83bd009231842f0837318aa17542198c2f0e221a8c6278d79094a129c87d8c5a8d471754108818500ee470a219c5e90e3a08648cf96f907da043c25e43738bb2012434c80df239e316c1b98c4f0876561a1b9c58f009231041b984f10852593428d4373839e2ed20ebc0490f5631840eb833d98ca31720ebc7ab009231845d08b191b9e0ec40eb804918c2073c12d909f185e1c442f0833d18aa17546bc84a72ee2316a19ec04918c2163c62787110a5e073c12d89c51392061425f869921e610ec3b086d11d023a4c1b991510c3e10cc330833d0d4617e20ebc0491b9e0ec453581850b1a01cc0eb877510fe47ba6e7c3bd039e096c72e4d798422061489487a30f4e169c885855128693476b4a8c2a979b571c79647e7979a3dba3ebc1cf213e467c126840d082229440388d7300a6022401c82b1006a0bba3e5cfeb1b9d0fee19b83d1129e25340c281cf00920ee470a8f151e964ba41fd82b10fce0f9c77d87cb069e1f5cab08dac99c3103c66ec40d1ce9336608a81a9030e389a632c6f32fb9310622b8459103e316a5dac5c32f3524de0b6942a8f5724dc3d58bb516ee0f2c5c38331297628e461fc3bb2bbd30d62ec81c30e4a0ac474594111f9658741784bcb8cb62eee1dd8f50976b092c56881150ba60f2cade8bf5178e1bcc7784ad1849606fc2c985d92b020f2cc3582452fd23bd47d74933881e3a9a3d5c93700922c646068ba12f6a30bc10887ab0ff3500462e47ab8092303463097b5185e1c4410881bf1396271c29385930bb250f491e914d29e6150453586d10dbe10a43fc8c4f20d63154b3785d50f5621f23fcc6f30092272c4e389332676316c3d3888d09764fd43a38c8f1f6a186462a869d0ff124de0248adf158a2a9c55b97b515a6084449b89f3a802045249bc04915be2bfc19889a50b2224da4d2d8af141e196c846493780922b7cc578a0f0662176429381cb2f6a17a447a88f7126e2ba48e5925502362bdc08f95a30df24184811411b82362b4a49bd8af141e149c0e58ad30e2224cc57b811f09763f04a159027211924ce2c586f31d1a146c22c943317b204a423c4889a3c61b6cb6647b187764b4a3d2c1bf216e56a23a5c6f325a5074e66c8114809301240e98401039e08b412a806f0e960cacbe241d380920f0c8e887a50e2e074c3a58b7725e21a7419287b08fe705e44378ba88f4b01240e784012bb6074e3d291d5080201240e7979b0b8a074c978869d06561ec602483c32315074e2008049039e5e6c10491c5078624dc3d897a72c6a074c3f987f518e2420440d910b221a06dc37490f3179631a23d8c4010092073c8e289372f3617142d8858f0786311c3798761064a47b438347a58e9601241e187b1109a213c3fd888913e61c5c426884f0ff6211484085cf0e9601241e181cf080224cc3d2840b0dfa4bc4a7e81cb2f36426435580e70b62082410b912d044a089c16081b702f202d46219849088249ac9f29183177d1e9602481cf08021e92444c7b100920f0c4448ad121622694aa48b8895a3213442787fb00920f0c49996350e9601245dd97a7179122263d8884d109e1fec3a58049078622244f9c9a52c6a2da24d2c0490f62213442383c3187d222602481cf1dad1ec63a580490786073c20087b111121c5c6708b871312261c5e38c0125e25e6c34e85b12c6a1fcc3fb908123ae44340db8c43241522263d8888918ca0122444c937080201240e7979b0b6217141928888926f1d2c0248bf52f4e2f3a444c0490b1e) (ReplayFast.packedGroup 6 0x8a4115837706ea0f2c3ba43758796082c161871d2d8a0dd408a43fb9b7a0fec6c543f181c6029405183ec86ef046c114822b027a3edc10589f30bb60f2c161836f07765aea1b8ccf11846368a115c11b045204f4161837101d23edc1e58dad04560eec5c3422b87965fa4115898917c908ae12590b904120f2cbf482c301d20fc44628a7506ee08ac2c9811487e3092c85c820907965fa421983770b260fc408a44338586180430789df0d361a243cb4371823608a41108371118229444628a390de60ddc2c987a686e308a408d83cb044204f416180c10b322e1c37983710f1209bc1dd9459022a10cc8ba47898e3a1e243d3c7b102291e261e583758b260eec1ba4371970e04f4060811b0452176c1619363022a0dbc1b8459983860f2c12595212fd22b44a9a8be487e3174c060878886eb34046118dac86e309bc1dd831f2bf50dbe2c9926b1dbe61120efc6ff1cf9046e09e82c3141e030408d80e903be08b41298d8a83bf04f4161811b01d22bc450780c104522a9c2cc82210baa427c56982112a66047c2a78af682372b141148221027a046c507822d04a6082c0609401022a149c2eb81df2d262b4a0efca0f05861c7465c8e751b16029ca2d93a5064e5104b09411b954e04f450780c1158a08a408d93630229046e5078221027a046c84f8ad32a66047c57b831f19aa1a9c0ef411b8a4e283c110813d04520dbc08d8af7275a2694206841312990dbe2ed8a0f0e3a50bc8cf919501de360c57b4229844204f40248adf181a0dd462a87b504522e8410580491396271c379940107ae31743d187a70bb2540c3ee881b185e51b438e826f07763b8462796b721d6409401082bd07e20cec1b8836f0f4b1b440bc914c8453012462a80c70492012460682290f4a31723dac13d06ea01243da8c5d0092303462a80c726c51ed60248adf06ea04f416185931c160b0c074804918aa031c9538c0c86eb5bcc1ba825700922e841058c0d138e2b7c110813d28023174bb68c4f0b161ed4b278c2e8f6b01244e3976d189e4da429385db13961c743d68c5b064250ca3d6c51309665b648ca437580922b7c09e8375247a01246068c5d0f6a29ac0608229831e174c02491e3106a1eb484f8229042230ba3dac049181a3174124967b14d50dd60248adf06ea1e9602489cb138e1e921bac13d00922b7c12485930bb61d840248a6b0182272c4e382c306e91e666118e3a8f2f03046dc4789831e3f7a3c3c17128991d2e02480c1018e2992202ce3b27d65b248074375a16a36f2110c37515fe30940248c610442222408a4221827a3094110840514fe012463082c30b26382c612874f0cb6202a393c65b316110160248c610416048c0608327280204542c984050da245340bc859300923184c5689f4880b39d42ec82c31b1639cc65c840484430124630813d0586093c53f80c1044203a42cccdbd07f7104c83a4221827a0124630820b184a500408a8593049e29fc06083270b321b44c51914d21e610a40bc8c690442162c3d387a907f627d45ec878d23ae31dc23989310966115c98e4599827a0124630824f14fe0b0c1058c25280204542c98e0b064e4da42ec80c10e4e41ac879817903321b7c2cc8d251b7a4324a29871d06ad16662098cf10b311c9e53f832701820124630820b2802045416183fb18ee179425985991b7a3e447c3934d1f7e4d1c99045998bb2104c7958da3080b1ca4a2943fb841603d449887870f1214dc84085992d450dd6612813d009231845dc8aff2a42311c108824b037e27ec4fc83fb022a174c0c786db23c60f2cb6a8377106a0914a0a960730be573c3ef87ad060e0cec1ab900906ea08a42ff82cb0ca63c421fdcaff009231845dc89fb13f2164c1bbc24b037e448a0e9d3e11d9104f60e9813d06ee2fd45e38185036a163c1de86f322c6426a1bbc40503a604f41fd8377130e26240e7822d2b4a300439385ed236e03bc0888c17254630743da882709f51c9e1988253305510160e9813d07f60ddc2028331030a06d410596772b4a572c84d80b50da21e6484082250baa30ec34c9675265510160c281b50de6426c19887970f323ffc8559081254647a415880ef1f450dde61281d3027a0fec0c281b504160ef4b3b909b016a1e6484087db066208942ea8c710d320be413683770da21f0c99543fb83a604f41fd8049181a061402495a52b96101461745ed86665b44144872687f70124630413d827a074c2f68bf5178e2adc3a583fb179d1d2e5e383cb0e961d3c5e5474b8796070c4b3896b178e082c5229401022a51b42ec871d0e4a2f2c8e596b70fda003c143931100fe038c80d954b0c0a04748988bed26b62f9c8798fbb1ed917b609e81d30fce04543a585ed158a309460083cb1392294412795bc8e9704f43f381150ff20ec41e58aff0e962b123fcc13d03a61f9c08a96f50bda2b144c481c318651f9e09e81d30ff21f9c1e587e70416070c47a8c251312261c600871107f2564c44587e307ba0a9c4e48a51049e0cdca538fdb01aa58ea4e4c3f92a0e0cb44d148f591ea272451183f907763d2a511c77514bd23d647a89c9849e3d0247aca7f0eeb3d041dd87751ead1f9e57f8ad307f21f9cae28f4a8ff304f43fc83cb2dea164c19882b111ea541c21198a3138b1cbc49048f587960cc461a47f9827a074c3fc833711ea)) (q (ReplayFast.packedGroup 6 0x1ed61858dec8f5b025c09280c88f4f40547bb478d806a5722217c42f169910162028b3f0f1a39d4126824916962a4c3d397a716cd1e9eaf78cde8f1b2cfc20287751cea1e345a5825b11da2d9c1fa8f6e8f1b13dc51283310f170cb479647758a3e3e02393cb5b08562d5228dc2cb1b7910ceb018b3507f22d32202c433167e2c442028b4a89ef2c8c5ac8a2501d203146de44339622450c59f89bd16cd10161f98f6e87f70fd4516422186065f0210ad01729c107465509593159904f66bf8d8d0a62365208dcd332bc5042e25386a70bc22064411888b14fa13da080c049027a0b0c08d81cf0202349469181d1042a08840d492e92b3e14bc2ec8c0d1312042c880803d097e31acc0e964902e23b247a383dd09ca410c7bb872d00665dac7c843dd858653ec7c697b32f55088610a81d10202046c09e8c2504420cf60e983211e59088671381870442163c4c389892eee36f41fd80c7182e3eec7c386412d963e3a110c049067a302a10ac1d10202046c0e7813d0586085496092d71b7a030452842158586085419e8a51018236f4074906b086508560248c0c83a7053c73a410b858636f408595f1066a523a0e8c13d0202046c0c284051c4d042e1618f8d0e720b5c0e941018236073c09e804907ba08846128c0d0202042c61081a9030e1e2c20795c51c29042e397872b0e66012460682c303a21fe41618049181a0744af887330216305c64380c7042a0dc42c88834842b103cae28dac82170b0c0e895f10e5e43cc08541d18e5e1ccc1619795309243d493585910217042c32d94888217103cae2918c8203012460689871312073c0858c210352061c7108689182e176c0e880dd042a1b447e58c012b4a040210ac987131201246068883020304045c341d19c42360416a83351c1d042e0248c0d130e26240e782c30bb2074496092e9042a4404635816d02163f2c60095a524762e1a085c1cf25d226244c382c3220231ac0b8803d2c924b0429d93e10a7a042c3c68c1102a6052c817421585861f9c20791ab2b8a1dd46d641d18bb21bcc2c785e105860fec10a8c170d1238840e8984921ea1644c278f8283a3346c68b85d90a4e163c394981f2c4e164429c803518223dd46b8847103aa074440a4215809230342c783fb0bb20b0c83580dd01ae30447b1810b066a0fc2085c0dd0bb2149c379858f130e262436887290e06206c28d8c1d0a26042c3d6919518d6300410a95a5170d0fee39383fb182d1c9e2ec86f3058641ac608872724d6612463e86d122f630723c5c3211c1d0fee06383db8d1236e2110c3dd0236073c09e82c3009230946068a5101820fec37980e90bb60884193858f0182012460683db030e04548358c1100e604d440e878a87e30b0c7e5873f0cf64f9a1eec13d02360f741f887a7039e06a42ec82c30f6a1cac39787df0ff35ce401e84e509ae592493f98a28fbf0fc409e82c307ba046c3d387610f6a57c4397872b039e06a42ec92c119a64fac33995e308821f7400480372856158c2b287df0ff2321c41ad0d329111fe6397872b09a25be41f1836308224f0a3efd3eb2a2e058420891c08fbb0694b2495d88f6b046c0e781a90bb24b0409e82c30fce440401e81a52c9205c43c696312c6e1c74a05956b0f6305443cbd0331cdd1e36161904727ce1e343ef96f88f1b3c6480043f1827a046c1ee81850f621ed47078185036e1e34710879705a60b5416485db1c060fc4b8147b58f4e0f723d8c2c30bb21e9c70787b505860b4c16a8e031b0249ac78e98488f4f0cd43b047978586388416982d50592380cb818e09007e3c740528fcb2ad50f7608d8185039e04f41ee8797035204543d887a68f2f04f408d81cf030a0f7416185d90f2e4b0496b87dd0fce1cac39795f127d6578c3fc8253101739346c582d11c691fe62ec81cf213e086420883eb285a158c2b291c125851f9e1618d9d1c7658c43efc71d0cf51f7609e811b039e06141ee840f08265b023edcdad1d660b2c77d47978bb2073c0c283dd05861ec470787970f6b388439798492f2a49ac6c082d11c051e5e16182d305aa0b2470187971b011ec60c284131bed1e9e70787a70f1a38823d3c2c305a60b541648e032e061e5ebd08e088f1b1cbc36d8e248f1339bc87c8e348eeb3acc16b8f528b330b0c19c443394a2073c60880731ae600d495e80e2880b0b0c13783b91d9237fc7ab43f1a93638221eec2c3009229ac12d80c11bee08846c543db864e23cc6fb4377836a395a114c2971d3d088696092d68237046c1148221128e2b12110c11b0452251c1104375aa4e09e402181fc84430dd408d8229044204f4569871104220cd4c578aa707f2564c44587e307b60f74790833b054e0b1c16282c91b623af486d956c86eb046c11489470452046cc098aa7041627cc09e871d058617641ba926b2c62519cc244375845204f41ba826f064224cc7644375827a5714b5d437185861012115c72f2e71046e115811b0452088409e837506e230041fc8f6f2b8e268a1b8c2c314a203041fd80e903860f2c105871d07e20dc401e8035022a3fa42e98c11044e1ea43c6956886e3164c38e8a5105864da41f883271b7a362c209837086eb08ac1148377086604542ec83748867082cb624375827a0884114811b04560ddc1ba83cb05860dbc2198a5f07f2386a219c11b027a) (ReplayFast.packedGroup 6 0xf720d5d72906310606016862901923e3c04184bf060244bc6f6846f209e1f343e8900b0efa0aac6de84e51eee00cc313843481a303240168ec9010612fc17e8ded05d60bec77480512f8212346de84f7005603443bd81691eee13647c04169a0161ef412e841f0c4e10e43b382710a5e05a40c083590356389a175cec9019227d46b942df805a3e3c0648083097e0b0c17582df1b7a3c2c27b866907bb5f3c155402d81923e3401683dd0fbe3c2c16782cd1b7a29d476447df85861f4c6668f868fa73e3476482d7091a36f21eec02d05863e3406483dd0fa63c2c1678a751b791f4e6b98f8701920bec774804f04be020c25f8d0d0c5e150c6de827d200e00940218f771c4e107c17e8ded024a025c065877b20161d9c80e816b05323e447a3837d1ead0f76764802d01063e3416b8dbd1f02137c1ee402d805a3e1a155c02b206900b67c68f8f0192020c25f82ab1a1a18bc6de87d31ae65d3cc4e8f0b013253843e8877d01a2033c014802d0246389c7bb95fd296a12442eb91b301211f4e0648d0d1b7a3e3c04184bf004a1f4c317866105f60b6c774827d0a86401c12f863f00860a647bb8e271eae107c30f838706f23e447a385f9a03a1b142fc47d3afa23c2a3dfc95f01a10aae7c682ab0f6b35cc3d3d5f71f010aae7648f8f0192020c1558f0b0ff21dc625f83011bda413c3b887d285571fe417d80c8842b11bc86940c99f020aac06487a7007218d410a87ad858609f210ac7a7019208547c7878b1f0d085615587a70192020c2708dbd09b23ddc01684bf042a3c2c7a28f86842b026410a80d08f4f3e1c15580c91e5a125440a42ab85563e1a3bac05312650aae06482ab0eea3e043c5c49511c11dd67968f8d0beb1ae47c742ab9f023e3476485f51b7a1dd477482ab1f0d1dd61478f2c8557032424a8ec900563cb4169862100ae0a6c7ab83971ede3d1c3ba976904e21eec3df90110efa0aac81886b90f691dd60f894828beb03247c38ec91e5a10141478ee8880b015c51140c981923cb46b98f8720aa0a5c77440c99f1a3e1c53c8f2d0d723e3c04ac62f0ed1020e7c08083103a3e1c7c080950192020c66682ed1b7a527c7bb802d1d6a1254091840481933e0404187df11ea025205ec1f504b5020e0418095017a0ba464394231f0d02f66b98ec90f5a0252041cf811ae63cb405e8dbd0256009453c87751f0e11bc6de80950d02020c244949d1eee3c2c674809901921dec3bc900b20225304a7085f5086e3ec43bfc84923ae1aea3bacd731e5a02f46de812b004a29e47c384059b7a0254a4e8f0b19d2026406487792022538486a8f8e817b29e404a82ed017a03a20f3c3990fcd02567c08775103a1dd43c5809483a7122480a4095812a36f46b98f8d0a46079c6f68125143e130c0e941e79f0e1dfc6b98775012a36f47c68d231a4a0c042028ee90912124c7bb84c3143e01c414c8e75151a3d5c0f397ea8eff1dd43bf878b08091dfe3ba80951b7a3e3423789bd0efe3dda3bacf810eea1e9c4798d728f4f1dd409180951b7a3e3479688350f4e11bc40381d28f4f02546de8f8d11061e9a3bacf810eea35cc4c385228eeb02546de8f8d1e5a0b540958a1f142a3e04261882303a726947bb4095812a074c3ba4a759a1a3e1a3bac0950eea20747c0477581d20b9c4f98f80812b29d47968f8d1ae629e4a4d803f1e1602f40728095014237b4094804d22fe1f443c280fd09ea1dd253ccd73106b20d4796481d9f0e125440e4a759f021f7c0a68522944700d40a68ca693eb0a4c4fa49f9872e45c24fac2fb1dd127ce7648d731a4634947c38293053e3ba47ab851f0a465e041ce8461309927261818f8e937b3e044d2c4891f0d268ea4e8ce8930f1f7c7c0494d8c6a0ba464847b59f1e1ed47854807805a0b542619471201a034a3d6cf8705264154774477f9d9235cc016947105ae201c149877f1dd21eb41808dec9267050404648f59e5a2056764828f102a3e1a479c1571ce923863208ff491073e04012812b05aa130c06987790f021ae47c7851909ea14046f6804d012e03f240ec1590a4513de04c8097103910162918f80855318cc97d4083810613dc05ec8e11f01020e27b8405017a0aa404188831e5a0c841958b2316960ac49e0963b27fe0de420b4883855213dc0aa8e74855323cc6de8d73004a2d6427b8123080a0aa444148f389ee23063c58f80817b36f45ac84f7080a2d4c05e8f8102b23cb44608b2319d2523c16a8039202a3e34b878f77085654145b148c189ee3e040ac812311821012441cb230d1233a4441948e817b35cc6de8b5909ee10141e88f810a3213d44798b23017a1a247c688f50d36197c499867319d124ce09181471bda013485d977d1e1523d63148f8691e735cc0128123055123860a88e748f17056c73a44f7944a13dc3c548c1856202d415482ef005a530c7bb4883a93a3e3241ac29d1d910aa616183d105623c2c04c82a9202e0322411c0b51f1a0be426187a6903b2f4c6f644f7944a13dc7c085230fbe3e046b9882305d60ba46de8ec9024a2072411cd7316b210146918d251f1a1c7439c950d29f6176441183ef106a36f41738ec91f0e0a7cbc88f56906b3e3405a84c31df20bda411c2dd1f0e36f424488e0903b37b418087f8902b18a48978ee88ff30a4c77447e7873615e23efc4951f0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15f422c8d829b1b4d94a5685591b0711cc6bfc53120f535ee4158a0683b314940c391df106e11c40ec455387ee154a6bcc3c7075135cead28b109397249c02489ca9ab3099c6e64ba3962601245d14d4f80922d026a1cacb174251bc88f4ba1940a55a456547f19742012458847498b62464a203c4070aa71fc42a98fff215616742cd87489a83047c5104d3baf7229b269bc3c50e11276e135826913b62652699c09b10ff084489647c78f8e21fa696d0f31515345e2148fd7185108ce11682329a0305e40d0884b035e045267fd07b14ad329e2eb96b080e701cc40d8bd92216329a66cd40303aa44ac83d4ca7a5ee429a64dd1450229321635a963e98f30f240e1819d010a080a63bcd2d1a6e130c64d41898a5e01240c3818898d307acbcf4c6584262cd2620c2892e4126de10581b5136d216e25386a710b52e7eaa794db086926de2c19227030e437248dc9b70092246a587cb9f00922c3a61fc049160930ee52a8049143130d6517804914252e665cc8049161128765318049143930ce6188c291a3a469c6154c2584162e2a4d7c711135d30865e38a6c983b22ec36d8a4a978f2f1c5174c1b8616506a082c10518f1305ea0a8f9c982306d410590e09803072c4094bd3acae467c34e929a87f70fdc1fd4bcd81de5d825e5c1a119192f1e1fc8a54976b06dc5a442d79a9e350c16b8d3a930f0b8c803402b80563e1a1dfc1b50b124a7a015c3bf20aa00aa1dfcf8700562ed47748d73130e0a4c14c8ec91eae40ac1748d0d28e6181482c9007077d261e01582931d92261c815865b05d2145c6434bb59dd235cc14b8f2c95430e74c264925954224925d5cf011c1214c47844ba7991e1b3c7da4b879e0a0b2c7614ad1807209fa562c2c71b692a8602489c6838b0714bb949f3884a109c90f49c9814a4552168cccf19de0b4464a43bf8bb60efca0f43dd87ba33ba470cd811b6614c46dd47fd852a3d423dacd8106ba36aa3d3c56b04051dc6a498fbb01d117d67618db705963c120b4c7b502d23b52015cf8d0ee23cb401587a7061217d23e4c49524711dc601582fb0f4d10de16b8dbc805700ac7c687a71e161dc43e48f2d0d723e047c38f8f0f1623841868d7308de12246f6804d1eee02748bf81290c3e009c3e687d10542402c3bb878528e210dc03c972b01f51f263b88f0b1f1a1e9c3328f871f02191c1808d0d1fea37b46de846f091202741678f77055a1f24a3847719d921dc47968f811f0e0a74afb8d728ee31e9c4e487711e163e3476487fd0f4d1dc601580491e163e3476482cd16320bdc3d389c91e163e3476482cd0f4e3e1c7c0840502a61dc44f947fd99ba3d5c166829f06020cd46b984191bda015c9f7904f1c4e1f341b387fc84bb097479341ab83563c9a028c0511e4921b64368d4885d75cc402383872bfa0baa36cc005001e038a16fc2df0db129f60a4940694f3029417093a494eb1c5ca074a3788de148a436cd8b024a37423d3cf870f4e3ba4796802b051e0a5c14a8ec91ae63d5c31791172bfe389c7c8865b0922125c7bb854510d927d601c95b2937b0b0c07149a58b6261da3dac1690f6a3a9a460c8f323751e9e4608ee9130e35cc3d38f86930f3494691829305323b247c38f57284619143218e75081a5d4412d477580721e2c24a8521011a1dd4ab3495f93de0452499cd9b1b5a0a6469e48f58f861ba498c47418b5e1d02479c5af25e906260c48abc910716c499a4841837e091a41ac25b0485208e9428cfe8193184c2138891019120760a580352b1d0da61b48f7e902b2054c2d8edc902b20541498f551d6520566a982911acd201e7728f5105223b0a3f3c7e71f051fe66f58d7b05ae37623f3cec3059a3c123efcec31ade0a4c77247bf9ef63b0416b8db48f6b0a4c6b046d98db2368a313c1f703ca15e22fcc00f000e023a27bc5e93045123694b824680a301446b644398072534a21ad0030755034e2618ad8819f00fc02384f08003033c00080d287bb0cfc64a42eba91a28dc1e742df85be34f40938d4085bf04a40958d7a8557347c6428d0a84bb35bc1508f5084430b4c7c141ab9d860a746b741699d320a741478d5881a338d41698e6e8193109460d408388de1142028c1291bcd00b60a88e6e805700ac01695291f0d00b67c38f8d005603240418641005a3ba40288dbd02d23fd406880c900560bfc78582cf0132020c25f80250f7d05a604180c9005600b477480511b7a3e3425f8ec905ae05a4be98f0a82d3032417f802a81a335cc3c5849109d901463208f8d097e343476482ff1e1619941668221052635cc1828ded00a2027442087cd01a200cc0b440d1af0e3dda016c02b06060322015cf87019200b4015894d1ae618d41748f8f010612fc2a1827d200e010c7bb8e27083e034478582610cd206ac774863f05323d5ca3983791f223d1c31185f88357415401640d1805600b406482e90c6a09f4003894d1ae6020c17d95e31dd2176c38e873b28e60a647ab402b9f0e034476482df005a032482a8ee900563c2c1658dbd052606ac6b9402b810603240168ec920aa3ba425f82fd1bda014412e8dbd09ee00ac15580cb0ef21e0407e829309ea35cc7c08159092a1482155c1250f690976041802d030313847c040d19f0e3b2416f8f8f0192020c25f80d11e1619a40c08ee9052635cc0d58dbd09ee) (q (ReplayFast.packedGroup 6 0x25e44be8a4b031201cc6028c43088506260248abd04b606a46058a71031250246fd4a0189fa01240998c0f09fa01240998abd020e210c15d825b2ee254cc5e68c0889fb450c27e8a6f14012826b1e97b3291d280650085cf09fa041c423910b30c1280627e82bb0266173ca518a5293ab05e4a1249c181de1696038832d13a915ee293942689fb13f410c91af09fa086415d85cf039615ec508884d108a213c840878f1fa22b9455c457b89fa467c10c857b1fa22134421884f0f1e27022bdc4fd233e0aec4268a01108513f68a1857b14122b5427e82bb039628142e78acd0412168c2d282472952047c5674acd909a211484085cf30e208945668179180241ac5654ae5ad464bbc498457b9412176427e82110576173c5ea98710af62bcc4268845108e42048c390e3044e2ae40bc80b50d3241ac9d98aeb085249241b5933a8af72f5450484fd0af617642e7884d108a211c840881b21c605e487a86d10b0e2b8e37987028af70844c3885cf0af617bc422908121c615ec2f78843215616442b0871119aa4b1c34e8c0115ca4e6c5714c018de629ec1b5926897ab13f415d85cf14222e1637997bc941313f47f281149027063c5ea44fda28604cc56382bb14062aec2e785f11086211c42490ab1036475c37985870396335456084ab823e282215dd10f09561c5c978869d0dfa072c27e98af00920aec0c28107200a210c422884723ea3f8c40d910b077a4ea4c2992e10aae30b436885270bb2460c61390f30b224824614913918550aee25598af00922b2410882bb29fa2b6a15dd8af009213f42c385cf095617bc4228fe323c62b742ec884923ae211c5ec9081108647d4099871725e21a740e586fd213217a46008247044e02d44098ad9252244e415d8ad6902723a4b4b8ad708b24d0227ed10f315e012409984ab09fa53f460444fd826662bc0248bf7026612ac38b92f10d3a62bc0248abd0b9e13f460392f9229113f6c57813309561c5c978869d0dfa072c0248abd020e21248eb884717b2210c8fa858912f225f42ed8a7109fa5a5c409824689fb301435d84592a3e1a0427e8473094a03bc21484e9048a05442784a71897e041c42290811a6512ae25598af0266443c538870b80921c2a538d23f09551c2e6079005186112ae0868049315e2b840998abd0b9e443cbcd8ac90b6208242e187110be25004421884715ba42ac9638cd50d3a2b6ca9d850f26023a6c56b85610e1504ce0e58e4b026612ac37e90992f3653f42d88c4889574b440e58e4b0266173c02487612f36395ca8686d114e223a45708ded0de64f1a22ed0151709116e2e7932f0856267c22d845d02fe131c36986d70955395e2d891109c974e0c02481331632072cbcd85b10412171472592d10b9e420c0838845210208941eb817901361ba489f919930921d84adf84232a59392e099979b04124b4402488e511d22b246bd98271c96055401598a10ec227b4b1986b12f462f6c7dd8ad89c970124099832111d22394bcd8f2d31421d844f696330d623c9c8158bda92930d244a44e25a00e437a139d7e904e6066c0d18e2484e75fa41ca839104e60d1c712c1130bbd267610498709337039c4cd8dfd1339306e1e383908dd71bac0d1839494d333845344a0b882600aa099d143026515de2bb8c1b2fcd12c608388451fc6420442185cf0bba14940c3918123be02fcc0481d90b4e465c36b80b709624e52106c5cf041904ce50581331c47041c423910b18d3173cc304a0b941604ca5e3c59318d10fee1fd8bc6961f0124b01444b8dca112a3c6c115161d04de09b878c9c3f4914b5542a989ca0aa2146c26905190f5628883d49bf35d2c9f9479b8f36069245cc0f5117137b6bf48e8a9a570684a1e4bff9bbe2ffa30ec3c91a5516362c6861c8a970d642a54de3802e3ae22efd3f9213915fe2ef857e97e70cb45f94ddd8bd2551a6a1c5cd24592bb630996e49003130c4004ab386b23d02505d23f315e378a0ecc107108e442c5ec881b108a3f8c42185890bba44d4b9d81d88227047c0738112940303bc08f9761141504ce1e381cb03be04cc44ad4651f0d04ce44a8a010266072c1e381df25a25fa447e8fb50662213442491d7065a407c34e8ab301de3f04123909d17b609cc1a04ab391fa173c8ce97f515e602d434897f705f104ce37985870662213442491d7108e206c0e583c703be5fa496881331413091c21ec32d0e06377436141338de6161c426884f0f1e211c40d88430b9e03bc08f976101ce0cb48ce97f502661c0c57680b500ea1b44348932b15ca10f430c4a01a706280456a882b15712806426884f0f1e210c0e598af27062704a9982470b8a213442491d700922804429832d264a4662500c84d1092475c2e7882b1a862094b9686a7159a4eb456749c181de047c559489583960f1c0ef97e9315e4e0c44a8a11140a1c446f68413109a210c42290ab21024b1c975869d1416047c12383150b8a27042e18a012b120ad486749c1938228249d6865b012209726f6c1cb315e332c122831b01de047c50586a72ec248ba559c9312ec22aca6f1c107108e173c1e28d390bd648a40bc8de314e5379e2078e509bc721bc08a4ddd8da21a045ed4dcf8b9e0304bab4db182b6053c4414d958afa16245484c798b2a31e2225c44b3091101e1fb84069b1b15f42e78d8c9b07) (ReplayFast.packedGroup 6 0x1c7a2bdc211022a026c2bd9083155115ee1088115013615ec84189fe8af708442e787110bba04542928fb11086169c252884717b2211484090ab013621fc3888cd5258e2a8c34e953b0a16044454f81d12602594a25cc81314550c3604d8a2b200a27fa099c09b10262e2204dc1330af6164c25c818901361a2c186804913b6258cbda8b19109a21148408b5702f21d622bdc049031204cc34597b924de03bc25c81b70afa173c2f7884f0f1e24c4bda8b188973026c09981bf0d161c8c0c497b904320c3402489db0bd222dc426884323ea1e9429385930af6472cb7c870b14ce12e4904470b8e4608642f496f9094a2f4a2bdc1330f4a149c04d868b2f720624024884d108647d493780ef0e4608642f48a630e16299c2bd85d91bb91c2e29392ad2a361294b5f8a648d17026c09988ed02661a2c2c9830d0312012404d870b14aa213442388450fde276c6158821184e26848798d173145268638b8999188520865ec91e08d17026c09988ed061a0624024809b109a21147f18c2d23c62fdc4cc89db026618741868189009230ac3858a55109a211c5ec91e1184d026e04d8133037e0c340c485e90b9e0124618876104321c74410884d108a213c840878f1342317c2c996f9094a1a2c62b981b15ca2c62500d07b12c2548a4d0c1890092026c1868c31109a21147f191e32706303a410c189013601241868c311a7604ca345c5d90b9e599406188450fde131c21488210a81026e0998acd01361764b5b89a112c61c743458123037e2f7495b8199284a2f1a345c09b02662b344d0818900921764b5b896328da28045de409b826626845ee87a50136048c4d087430312012428f87612f6a2c6407480c11b89026e25f809b0f4a3ec44d0884f0f1e04cc0c480490d15063e0c7932e978f04cc2c989a10e3a048c3a181890bd20124bda8b19184603043b08dc4959b2b340c480490b9e17c4427878f134204cc345d7b50d165ff2566c9a102662f744d0871d0432062409985e90b9e01243d296f92f7212945318a67223e210c8fa944b2ff92806bdc88b2934304cc0c4830d00922f1c616924517ee173c4d085f1108e206c4228587179a280461480c3159a1b4499f4bcd8be221248eb87431a3a407a500d3ad14012f1e18681890092173c2f888451fc6478c5fb8a01132a266430e8132959b164c8a698a302f210a496d4a0193420c340c48049184e173c2f8884923ae210c85591f502461bcc3a1876120f63a5c3688c2b0e7231d408f868120be1aec58c869d0d3256224d0c30d0312012409985cf14aa1e944cc81bf0492265485996731fb51e964d087a51402062402488bb149630748494a01af7204ca4d0d3830f4b06241868133247a30ea38fc17f1cbd187663c8867037e187408998390ae601fc419430d8b9e161c3d281b70bde211c40d884521020844186916725da04ca186c71f0b9e161c024813303121c2c3d281b70bde21248eb884710360c341088a4b180e407c9d8869d02f245ac649914c8e3f173c2c3871f0f4a06dc2f7884521025c1c83547a58e161c7c18682110312173c2ee80490a4a1e944268813108621248eb8f97215645ac607871119aa169c604811f094a61d23d2c70b061a062402488131495116e22d96528e3f0c342e785870e1617bc4238bd9103621148408133037e26840db85930bb21e94b3e83b10e3e5c1c101933d178d1c7e0c4865b0e3e5c323d2c189061a01242e785870bde211c40d8845210208440998c052cde1e9411249a1809206242e785870bde21248eb884717b221147f191e31496301403a8869203e478423c8c070d3a2b34604430d980204cc1089245140201240998189179a30044338c7907924c449898595109a21248eb884f0f1e323403381bf0bd20c343b08c4910562c6469989a1009226e46bdc32d28d534cea0786990b7a1c6c39c92552caa409c211909101cd31260c48049116e26864d08020980304cc5e683c91f292f563b0802a979b173c2c385ef1092475c5e68133061b06fc37e916b07920eb418682470b621a7496887170d761a0439f86e725e52f360c48761269d1bde37d86f71f6a1c5ca0790290eaa4d72566c457273529c603a9354940305e40d749e584d648824eac9e505f106be2e78225035e4e224d6d705223d1c2e91e813289fb173cc5e911e8887196c2ca97ea85775d1409941898266092c0df8245216e50541e597e9031256040894189826606241e5824b282a5fa415d81ad001a2f9215dc24b037e0914a9083cb282a26b402e985f21721714836820103fa1654ae78357201217fc576865300720c0471b4189826606fc12583cb048a5054bf48113049606fc1228ccb033a0f2c99b987a826704cc38b81890576012427e825b0b9e072c978909f2172091410484430b1206140839005108a211c52a90811036442c97093b12d461b4461490291631110e10480490b9e281c564884d102635ec422987115ba2c648408ad921c6089c34c8179016a220c28094248267275427e8107108e442c40d81330576012412d8189030a1d8470081a9200a072c84f870b14aa0ef497086f322821b442ec8443184d27560c482bb009213f412d85cf109a2114840909f15921d8440990e31d125dc44ea8adc831304cc27e80490576096c84f8bf70396280412290b70e2e4bc455e8107108e))) (q (ReplayFast.packedGroup 6 0x21248eb884f0f1e210c855809b0246094c20a8ba12e5a56140e846a1a7562ae234fc09b153620ac54b457b802234c2285c1871c52256c55d44c99fd24c4404287ec87af0cb41eb441d9ffe4a0c29b936d095e0ff40dd81b9314d0f5e03a89ad296e11e2186c1792ff502e6423910b108a42044218fff0416061c0da92a32fae6022001c115061a000c1eb87e5022a02e4186800307ae10740e183cb1f6221248eb8847103621143f788a9114e1c742be81df099221543ce86d11c2e141452680c70a160cc451e44c983860f2c0ef914314a622a4453871d0afa2b8c36884c91c2e0cc42828a3d2e5a2932264c8a9114e1c7436885311c2e1414526850b09921a043448bdb1f9e28f2285c8a9114e02d40638a3d1f6a5042282c5db1cc913160bc82010b2a45da20ec003061a04549d18a0287af026c7f28a2a8007045420e87e5128e02e408a841d061a4aec8a18fb1108e206c2be8b930de61c0c2e7818722862e4c7d8884311b2235446b817f031a5bd4422908104161b440018e17158204442f68aab11b2089c1eb80b5157e176c28595012d5910764a38115061a3f948a1809b0b9e2e24106d4a31531009e013820c81931804064430d822a02e420e830c89730454186c57d0b9e3ec44228fe3061a0f340ec83452152448485e93b72182070c9a882b7060e0c2432793f9178a0afca4e96551f9511ee1908a68883b02e41e391212fd243041848af523b20a2415f830727f25952186c09b045f094cbed41d984d6099415b40b9a28602e20d7c65b0caa40ac63c82752ae104ce28b865a8177093c20e40b9822a02e405d8fe514924e8c4a38aba817702e408a80bb14c204cc9d1874f15a904ce08a8fb1108e30dc0998af515a904ce8c081d90e0248a205dc115017202ec379857d1f62211c40d8133045e1c0c08a820b079a52ec0e1894903be06bc3688c791f62210c45588af115a22c442491d702f206340bf9311072a0e44001834714b60084230953f0d3a1ab4412861904ea28fa117c3cd022a3ec4379857d108e2f644228fe30b9e2bd445888ad14ae33fc0e181df129208bc3ce8535265e02d42148a590bb63e4a117c6d114ae0f340bc8531072a11ec809806703fa196c35084131f3104ce08a80b90176173c099822f29462812117cfb1108a42049b786f31f62211c40d8845210215f4381884b1f6221147f187ef1086026c0c6817f11b6237c855853100062b3ca9d911d0b5a12942e084c503a1000e36b86d30de642ac2be85250bba1a9c96692eb01ee1d3411780f90e1e000c41b845f0a0904ce08a80b90de604cc50281d914ad04ce08a80b901761bcc7d88843066a21147f190ab23ea15f42e783c70266076453d94571d2e2b3c186879d0a6a02d42148c451c790c363688fb1108e2f642be81790a620e5423d901305425532099c5cf29462b2a05dc0b9022a026c2e78b97145a1bcc05d8b7b0db65f7453d8a9b0e9e2e3205dcaf50de6026c2e79149153502e608a80b9017604cc4ad8813128e294a099c0bb0136251c25c40bb81763ec44ad884517265b4a05dc2110a4a026c2e785dd02660c3438880bb10263ec442190ab0b4e3354252953b170502ee379809b10262a640ec8b7e8173084408a857d0b9e02ec1e680b91f62256c42288472102206c57a88c9118e070c968857b0d3e31e419881df1bda1bc437a89d504ea186415a8c388deb31e434880b501b21e74010817926211bc60e194d7068e2f6c903937e87ab176c1ea469f92b63ec446388c9108a42041e682110662196c34f46a188f63ccc1508f5a8d3f173c1138f79016a1a44291457b822a02ec05c8af512b615ec7d892d10386231c464884521020f3410885cf148e0f5c680822714ee02d42ed81df1f761a7c7f48bff092a0c844f8469fa766404c7fe98b08af7256c7d8884717b2211484083cd0afa173c680884b03fa421c033859514e611e423d85551afd02e605d83cd013602e4a5d8a3a817302ec57a809b0de6227c4518711079a04542be81c3017228a419881df12923ed47d88843108e42ac40d8cd5258e28d434e87030da22f6c63994d7085b45e42ef40b98386026c450889d113e228c38883cd042204542be85250b9e17740ef89491f6206bc4218845108e06340bf90ab0b4e42045ec8cd5258e089c1eb8a350d3a1a7c05a80b914661dbc00185db1bfa3eec9d98a3108524e4a05dc1150af6256c05d938d142102ee2bd8115271a0f1cb998115017610b2299c0df0d2102ee4ad833711f623e447e83c71f6221248eb884717b221147f19081108647d4108857d0a4a173c2ee884b044e02d43488af3017610c42998af92f321c54389928901f21c7c22f86a5227114ce47e80b50d222bcc1618fe30fde1494088853308de4ad428a8fcd29b216b42e0869d1032131435d8715100114ce575865b20ce019c12e443188621b5c2994691a5a21a6434890af05f20bd413a82b30c32400c0ef442d822a3ec4422908112b608442e78ab907ae089c57980b50bb60cd420b842d15f244740888c450966144c0b0803b265910b67d8884521022ae41eb8af30bb6173c11380b9016a212c47d88f9085a2bac28b8d0f1a223c9416382d51e063dec345c72b2fb110b67d8884923ae211c5ec884323ea3ffc2be85cf08b2360cc5584730ab21bd43788429085a08c4697804d0d42) (q (ReplayFast.packedGroup 6 0x82c05c8fe323c6450c01381d1158e2f241e580c10bba1e720e8c003022a15f42e785ef10863ffc8fa812f24021bcc18696f50e3a176c05c88451fc6478c42491d7108e206c01383ff03a2142c258c51119f612c20e8c30d0b9e04542be8003004e17bc4228fe323c604bc05c871d0de60ffc1e581c303be5bd42ed884923ae211c40d81d112b22efc53d86d11c2e1412285c1d117850ffe2ed85ef1092475c423881b03a22aaa186c1150afa173c00185ef108a3f8c8f19143025e009c18685a70a16082c1ff83cb0bb9169e34c857d0b9e17bc4228fe30b4e21522eec98d132215f42f7884f0f1e211c5ec881b10863ffc2ee8c1f09621a4460945dd82f2070c9b685591b06304c7f48067065a42121ffc30d0d3204542be80030b9e17bc09780b9108a3f8c8f1884717b2206c42191f51ffe009c4ad86f3240225c44ba8abb17fa12c45fc83ff20f6169e3ce85350da202d421488f3205112c60e1870087ff1a445fc430d800604542be85cf0bde04bc05c88451fc6478c42491d7109e1e3c8409143004e026c7ee80c1230e0c9c6e7879d157604d407a81790796019c5fe931f09664c72097c1150afa173c00185ef108a3f8c8f19143004e026c5c4812f0e3a0c345c083ff16d226747e743ff81362e042e784b910b62e0a186c12f0bb60ffc097871d004e04542be85cf000617bc4228fe323c6026c8a18b890de621248eb8847103607445b4412f804e04542be85cf000617bc4228fe323c6026c8a18b890de6213c3c7884717b2210c85585250bba2dec108871119aa169c9638b83094a199c34e84b11532070c1e5869f08c237f42878b8101de030c9d8830d025d1a7e4e88b7e8973173c2f7884923ae21143f78123064e2dd46e743ff85620cc41ff4027804e000c09184b889fb36942098dc483a31c0c90d905e804f04542be85cf0bde2114840802703a2212a1fec2f905ea09d483041d1a2861a7c27e89a91356000c08a817f02f215f42e785ef108a4204013820b017e213c3c7884717b2210c7ff81d1079a01240e186f517a2030419391bd026a03cc07880670ece3fa43f48c3707fa363227ec003022a009c34f81d1079a1c2c198857d0b9e17bc0bc88451fc6076442491d7109e1e3c4238bd910360cb480f86910d5a1a7425f899b09f91c2e0e881c3079a077c00181150afa173c2f7884923ae211c40d86f302f20f342be832d0d861c0c34086d10a621ce41ca9007284639fc2098f328d2315f4348469f822a15f42e780030bde009c4229081230e256c0e8869f0deb0cc48a18003022a0f3437a86ad8386077c2e7857d0bde21147f181d91092475c423881b203e1ab434e8559240e4a7c1a380ef27f20c542ef82b517e11bd62e781790afa17bc4228fe303b221248eb884f0f1e211c5ec881b065a407c34884fd0d3a039c6fe89d68d3f450c0018179022a15f42e785ef1092475c427878f108e2f6440d83cd0136070c19686910d3e2f8c5f4936b1fd11a7e0bc8123065a407c34e869117c637f47f48bef20fd1a465389328816f019c6bd4027816e009c0e883cd2a0d02de01385cf022a15f40e883cd000617bc4228fe303b2026c3af869110aa14d43688429016e1a7c7ec8b8e8d3f1d7c5cb8939079a31cc2f7884321561a7c814932b032e1c3406c8021258e4bac34e96af172102de2e788451fc615f429a86230852107c3689081108642ac292809b0bba084411193b1016a02dc9958baf12821b4c3888cd50b4e205c96346918ebe009c2e781150afa07441e680030bde21147f181d9108e206c04d81790d222e5c379869f06620f3437a469f866224e434f47018b2a0f52348c21102f21d7c01381150b9e000c0e8809b0d221c045d781150afa173c00185ef109e1e3c1e6809b03860cb45f9946b2ff62ea2380c5cf01360454001817904221a4419883cd0de615f42e785ef108e206c37ac1c303be1ab60bc832d0e061b44298839528464c6479946918ebe15f41e685ef108a3f8c0ec869112a60cc434fc5ef109e1e3c1e6869e8d230cc42be85ef10860f3429285dd0e22169c252857d0bde210c85592c70d3a21147f181d9109e1e3c4238bd90d221a7e19684fc8d23039c6fe89d1127d13f696881c31bda1a4485780b501b25d5c09a80ef00ce4c7c703883324e5009e8a18003022a15f42e785ef108a4204427878f1fc6026c0138003022a15f42e785ef09fa213c3c781d1079a026c0bc86ad172e2dac37980c1064e04d45008067171a165464644fd800604542be85cf0bde2114840884f0f1e3f8c04d875f09fa009e29a841f0d3e24d45cb8b6b01820c9c8de813504460134013469f8afa173c2f7884f0f1e211c5ec88452102210c855852501361774108918704462de4668871119aa169c9638b73094a1a746fe869e89fb04540bc80030afa173c2f7875f109e1e3c0e883cd01361ab45b580c1064e04d4033809b03863fa427e8b8c8d5b15f42e785ef109e1e3c4238bd9108a420442190ab0a4a026c2ee8211230e2de43888cd50b4e4b1c0e18b73094a1a7434f8fe91bfa019c6bd8b708d3f27445b741d18006074404d812313b9074600181150afa173c2f78847221631a41e380030136048c12995bd022a15f4001875f0b9e17bc4229081108647d47ff869f0d42461c56a9201159e000c08a857d0b9e17bc4229081230e) (ReplayFast.packedGroup 6 0x21248eb88471036210c85585cb0b0e5fa4438871119aa24043a38b0d0d3a232444f843d0e06535c3688c73085904c637981091f6221248eb884f0f1e211c5ec881b108642ac2c381c303be5fa4198891111fa227c96883fd016a0cb480f843d02621a74a6b80ef0dd523f637988c88de3172c3eb8fb11092475c427878f108e206c2c381c3125e4d2c59992d10d5a407c34e8ded25a224bc0e181df2fd20ff405a86f1026204d407780750bbe31e45aa47d7942628644388a268a1704243a6825303860cc47e885b130e615bc38e950711fa164c28587d7282237b439784233089142e158957b0662142a47ecfd10b6204240e1987327fe0ac4abd833118da2bbc6f6800d2faa58ea476d43909460be2146c1c330e60d14860955723ba445414648df8da21ba464d48af915e29fa46dcaff03122a5246bc9ff141e06244fe48d5a85e3f42464c3bb24d1231e0808a249163163c69b48af9476062451348abae5e33da454ca0d1ccd229e0848395183609d492b47cb9c063afc2988ec686ab3fac812802107d60d543e54469872a05c41c7411d823a15d42348676823b3f5428785c30919045e0cd85df022e04748d048a3816a0ff2387c70f144d22866af84131ad509ce13981148dd704240e181df12222524bf48331062a0ad430c8275062e0a1c2ef979d18f21bac59c8b3710d2045244fcb272b262c0a44ec32d1d6e1b0c09a868124d921fe7688f65053e35da42dc32d14fd20de5598b26902f58346ac474d821256f222dc58900e2494a15dc8910eb904260849143102e0f1c080410988b6205c8a183cb00060aec08483b1078e1d343b7c8370ede212e5c49005155120de2c385d912b65b3c423881b0e0a1b44c5a81792e2e43d4c2485910f86196c7fb8c12902f116c08483b122860f2c40b8b3f16ce2a4c2c79601315e2c4240bc45b315e450c1e583c7102e0ec4084845b102620842c788338de61c24b00887310fa42ac8728cd5288a2c348e78b0a90432a0454285872c9d205e1d88b3316262a5497181150bb2460c5aa85910f3e21f4b3786d1285a628c3e193c308224f323cfc58721ca1e7ca228d75288e2d6a409cb41150e163c379870910e621f485590e5288a2ce48e78b3b182a515a3f4c717227d1f268a1810088b70f1c22d47b78006040222dc33108b51d363b7874c8f4b28acad28a0288b7116c8a184fd0796116c8a181090762094c3d287b70ede04023dbc1010f6e294c8028a108f4b1d34379876f15a62e54afc8a5e8edf1bcc2e794568e9b300c623869f94de2b5227ec09b0201116e8a183cb08b613f40e583b10d3e28945498b6700e2163c1968f3b19f235948fc94650cb6125c25d8b5e8d3f106c0e5914307621a7c3858a950d5a01c46b28f3b0f923cda34fc9fd144e528c38085cd048e503450f44fd8822072c12283b109fa28945498b670b1e0cb434f44fd876213f4385c6f324d11c06379858701de1c246a0976110e51a7e8fc811f16bd116e34f83cb2286094c22d8b11144a2a4c3858b6688b713f4387819515021c040388d450122393c24a845a8e1f27f4ad28a1289fb289c54a86ad09f91a7e1e5914302122a1c59f8a1900e21bd40e5869f08222704122470ba5fe06d4ad64701865a284a37aca8714322d045d88b048d5b0cb4513469f865a3cdc6b295f708b51a46a518b3289fb01c422d8e4f2bee3512084c3c7021213f419b8fd10ade0ac49ff85bf12425e441cb872f061e106c0a28f9e8ccf260c92344b9897238e2084c71d09fa0cdcb7a8fd105624ffc2d8821b1cae10441e38397061e044408480e72ac21fb49e087c32876010c4af45dd81b60694bca445d808a117227ec3c709f9169e1c2972e89fb0cc415893ff072e56341e582b1061e3f442d8821b27fe5ed4129841b09fa27142d88bdb285616448f2943b2ba5142e34c8921261d13f6bda8253056231b457794092a523a0a114c50b09fa3b6c114450b89fa355c1478d5c89fb359476d8eae899313646294037806e1f72262c01b001e001c00b830c8973394414e8d4c88b7116c208840d1e75116e6f38e90883b16441ffd42d204250aa186d6f52b690326b7a872301920d2c3f641d1a8ea0742064c0e7022203220e8c37f306d05de32d8f2e825f01cc42340b7a0d643ac0cd94a118d612dc74a4027a306161c66c4003816e1c741e881d1000604542be85cf0bde2114840812f041602fc05c8fe323c6211c5ec87ef1086450c0138049061a2b1c4c8898b131e107460c83cb0386307c06193b10972116c0bc8bc9182605dc9078fe8861b02dc38e8003022a15f42e785ef1092475c423881b0de60c3421e8fce861b000c08a857d0b9e17bc4218fff23ea04bc90080b70e3a074405c88451fc6478c013830d0796070c27e850b0f3a05e4262817709920ffa285c0c130f913f60738959097226021ffc0030246074407481150afa173c2f78845210204bc10580bf1fc6478c4238bd90fde009c29183ff12aa255c5e08bbf0186116a1ffc0c1064e13f2186cac1157e12e455540b783a2000c08a857d0b9e17bc422812f041602e47f191e32286009c05b895b18ce306205bc003022a15f42e785ef108a420405f8fe323c6213c3c7884717b21fbc4b9896f15762fec1e581c301864ec422d817917f202dc7f441d1861a31b400181150afa173c2f78845025e)))) (q (q (ReplayFast.packedGroup 6 0x83e6018ac7078a1dba09ac20f06aa1bcc3a38073066e0424c07818b07be2c1454092b9026a22321efc20f06aa1d1c039858703160fa454395932a06223c4218827288a2a348e78a8f0d4e471c2d08fb10da2547c6968114841f0d54379820f0e8e01cc19b8109301e062cbf483df12022a0429989f716150f7ebf483f912222a1c29989e916710d56107874700e60cdc084980f2286062cbf48a95162624bc5a081b5042614cc5ad85cd24c6210c4238fff1036442c11880ef26e20f142f586d1286a2d540bc886f18b20e441ca8115068e09d498c85310bbe1da47ad420f8e8e01cc19b8109301e062c05d820f150a2c0cad28b26841f450c599418baaf602ec8a1818b000601cc42688471036210cb7a85cf0e8e083c379914911b217b407781112ec22b02107c5d90e3a2b1c2f5937118261b4420e418baaf6062c379874701762a1410781350f65083e03996f502fa1d1c05d8b0312122a140da8fd1250217b20c5d143017655ec599417d80e60424c0840bb81761bccbdf835481770424a8384c501760d5400185d90b9e026c1ac8073066e04243af884d041e1a7c4218845108e0844802884b2102206c1128179031605f41ef8df511550f7e0bc88fb11f21f8405a82c3097e1a648e7906b05ea2be457582a711725c5c944835d07bd083e42688452102173c107818527722b52107c84d108a42042c385cf01361e7410744c580e604248938355000602ec1ac8073066e04248db8fd10562086c4e2871d0bb20d647e588ab0bba1f74a1d93c081770d5400185d906b201cc19b8109049e02ec3af874f0f3613143d2845d308a1cbc3a647a58b2601cc08495e5251913162c980db251a0664262479b80e60cdc2ec80df0d321d3637582f8898b05e404d80b501aa5d744a889530f350d561aa85870e9a01cc19b8109301e1d1c26283bd0f4a20cc58247a58e8601ccad28812898b01cc19b8109301e0d644108a8686ab5bd4039874d0de61d1c1ac835511e2234454594b1108647d48558e97151e04442f643558e3a1314b7a8073066e042420b874d0e8e0d643d292e3022a17644f391cb0b221e7c39788ed2006077c87583548f4b161c46896f500e646dc66285ed151a54ec07794452ec62a3a3cfc5d90e3a0ffa3a6c74700e60cdc0849143301e2a5458992e3077a04542ec918316aa16443cf887d25c604541ac937111621b44377942b285a071c1d4474780e6093c3a6470184ca205a36bc5d7308913067f19081301213048ef46ad80ee11e22b6ca87150221c454a442d822247c21a0cc11136e019c14c82a1053e097476a97891d4d0cc628a950e846f176498541318f4a294a08cc92f000627ea04fc5bd0b6e4f546474073813e04243a6833100e608dc2b681090396077ca8383312fd2092c8a188f715260cb408092d11bda0ff43568341026210b42348bdb03460462356d4231e4d10b61a08131212e0e3a139cc8f286108de08497e903961d341259143141e29fc4628a250de60cc446a81df118e297c96882110e2237b41fe80b511620cc4084887310ea42ac8408fe3258e602446f869d04e501ce04f82370e9a092c46a842d00e6142e37984ab9f5a10f64238135903622c2039c1090396077c19881892fd2450c4978fad109e1e3c03992d11bda0ff405a80710d5a04d2039d14303123eb442381cb03be2ccc97181150bb201cc5aa8591087910b62c381890396450c46d8a870de610862f98843108e2124855881b23ae33542558a8e846f027c08481cb0e9a092c0c4822d2286235c457889b046e4b446f686f303120f1438094ef048e04543748bda846f1bcc0c488f1142d06be34e842c82630d041ca409f82621d3412987a9248a04542e992d106b2142c11b8747038604240ef97e90662216c108809f0842253c6f683fd065a06ba210c7110422174c29286f30bc2077c16195032b2646b41fc88510f46222c0dc81bb01e202fc3f188192be610843b187bb07f2160419691c71e5e1b5ca1182711d51027e3a682530a1604c411b87470f52491408a85d310b61c4410885810a4a4b4437985e1038604240ef97e906620b0c51c88bf11862314a819593235a0fe44288ded07fa1e8c44581b9037602d48e3822310321b440bc818d013e0e54453876728460b8432f87cd055a3c3242dd2d1038604240ef97e906622e5452f89a7065a082c6f683fd035f02d40d747a98e9a094c2858131046e1f223a3d143188e2ee4109914302020424bf489fb03864b446f6833103be0ff405a83592cbe174c53f885b035f3c9c0e1865b204e508c2348395035e05e40f582870446552c3d480ef2ccd08de0e1810903be0cc48a180030bb2164c5578237109a21248eb884f0f1e176492286eb113a1bcc2e797bd1456256c5244237909a21248eb884f0f1e176492286eb113a08da375c5930f8650e4ad99844846f2eec52941318a160424198874d04a6450c0988b11167e2d9c932854d046e593c5984237944a0fe411b8b5f0bca1bcc42880ef24ca153449381c325a237b419691c71e5e33cc368865b088631cc7e989d48263042419891430262045492286eb0de31bcc2c385f3108642ac464889e8dd7164c92285d90386077c599843d955e1ab41dd8f1a82630cc408481c32286172c7d8884321561f5c378843d122223f4098889f25a237b221ec6f31f62) (q (ReplayFast.packedGroup 6 0x19cc22040d1882203420d8c10b224e06c41438003022a06a42e5837107ff1a4454243719f62211c40d8df519ed0d06965884c850f17640d8810b302601cc1b88287164a2c545808a8306821bcc0da8b852306173458d918f16390dc6085833503621c7403985cf06e221341a0820f108e206cb3786d10f3e33dc2c880370cb60dd675b8d6886e3042c143d515066a1c942ec85272dea1c74039822f057a0afc14383f10882196c3cf855f2b9e52241f190432e710a1e2ec872f0dca38ec0a8813913e618640ef85650946400a117c5d907ce4fac9f3834f0e5e40f4bca41b1a976042a09ad48f029200aa085d14302160f1c9cc90c122420c1c18493f9045e1c741a592d1078e0d149a896f5217a448486090a9248a070c08a864f0afa172c7d888451fc60adc99382bf2b8209dc30c410b82160a1c03981b104a6467c0778135142a16945414135850e042c0d88253233e03bc1b880730e3a50bc1f682fd060e04d443b95270a8610446ad4371942e1694542413580e61c7408581b1285e0fb4129919f060e0a1c09a8411291e1b649278228826b04d418f9686826b04d44fe41b182160a1c039909f036228545928b0117622a0a0d8c2870216427c0d8807306e20dd443b94672356103cbc9437586e20c6c5348073050e042c84f81b10e3a1064b09911307fe4b0401b872f05124b5c16b849d04de0a647174371850e042c84f81b100e638c4935946704f209ec8d5844b12bd06c65998a1716062ec4542410b80e60f2c1ba81b1021621dca938543082609720d8d521050e01cc5928b15036214cc08a410b86ea0f2c0e198732dea1c74143807306e2104c0ef959702150dc61ba83cb038661ccb7a871d050e01cc1b8854f03be042a2a7c1150a9e3ec44228fe3261205e467b831f0776199c78d454f944e285c299c3bb29d10dd60e183cb00e6077c1ba98732dea1c74143810b07fe23f4592410b966624242c386f3299e211c424881b23ae1c0c08586d10a090ffe20c96f50e3a584c72c911302f21b44397873110aa60f408a83e30dca4de48984355914210442068d64866f01cc1dd86f320fa57ecb558114850f0a1c1aa807301362134423881b0006176438e82530b9e61441a0820f093a59bc368910907fe103c2c8833689835bd41cb828921420f9a24ece332c26444c01b8d470526398c82d8e3e86ab0a1c1aa8ce100e6000c2ec98510136094c20d849d0b22026c1298336893b176438e8e0b07fe32e4397879886ab0a1c04d8253082a000c39285d900e612742b185652b9e13cc0ef9559069e0c0418193f9098249ac1aa44c18b22196cc1e96510ee2364224ec0730136094c20c80030bb21c7470583ff0e5e32e46118788850f000c04d84c103630a1c1e581c30bb2062c0398e1f0e3a61ccbf4946d0b26077c5578533082653ec39d81b10a9e080ca84853d1f7612722a7c59303d601fc2a084230fd914ce9a28e4500ae0c0418193f90fd90a1e1e58073038617640c58e1f0e3a51b42c981df155e373429982870fd9062e2c9818a8a67256433888a48983130400185d90e3a0f2c0e1987306e2104c39d81df204e3e1a1b8c5d900e6387c1e597e90b26070c20b84c50406067c1bb872f308a108c0ef85d90ee23eec1b844c58bb2387c2c981eb2096453439783768983000c2ec81c30006164c1e581df0f5510de1e3807308022bd43e7441da5c62a0a1f4c3671c4a573a1efc30709e503460688a68877331bc78a43779c7641749f34355a8ce0d521b3d00722750d56a1d898486830eecaea43378cb6024425c420f9556528c5e441b18b260f2c039865b1c163b447b2887f05220a6c7778f3b29e2563c715904b05f60d9ca148fdc835f3e3421b8ec8833716242c28a8a8317067cb2c413587725ae2085cb152e5a2caa084c101166102ee0e196a1074901ce3a38073066e0424c079143041e062c09a80bb0e020d04968810b036e066c1058355035e23dc56985332a06499457892790f4606c42ea81791bda077c4518222835f1bcc458957710e5066e3798aa7172a253c45882110e2214cc4398bad24f242ac2ea854f0346066c96381af17650d5637983f915a6269c2c783c5036a22c4299887d21d249e2085c5e10a4a174c1bb820b06aa3f1447b8ad30a661c4495c950324ca2bc4085888b1012155caa18af72ca61294a9d8ae886ef1bcc2f08aa7172a253c45882110e2214cc43a84c117590d5637983f906ee2b4a1a0c70113f62bfc5dc85330b1e0f1463885d5068206dc93c8179123d083eabd818a841b1cbc1c7418ba28604d405d810082fb1d7c0804135817604d459f8073066e04248a1980f16ce2c4437987472a6e2a4a09ad57b0e8e04d405d8073066e042459f8a9322862d9cc078d72826b02ec598817d1622450c5b38073066e04243a38a930de606d420b92c9022a46fc5a985910f3e0ac44e241178ebe1fa205dc10900e60cdc0c59143301e04d40018747017608341aa884d108642ac107923f0dd2279454d88d30e2214cc66a92c724f22a8c34e81a3022d0d5609a8073066e0424c0791430e8e02ec0c58003041a083c55485cf1a7217ac3f9420f826a01cc19b8109301e450c3a380bb0316000c106884d00e60cdc08488452102000c10786e913ca176406f86991bbe14ca107d6c724f1083610785cf041a173c4ad94a31575) (ReplayFast.packedGroup 6 0x149c2c981c324aa4f5437f857908d604c4396872f1c3e1764085982529b9042e70f860b0c12164c2ec85270216150442e90252fb2217cbef41319c3e4534085c1f129b9034606880730bb2042c2db8d20821702dc29385930386495437f857908d6193c9ea80d10c1618242ec810b05f20bc4052802103324a3406f808d29b9042e92285d90dd5034692285d90dd61a6403980b70386164c2ec852701a20b9409898450216499a098c0d10d321bfc3058609016e070c2c985d90a4e1cbc3968d25014e49542bc928d08d60664ab08faa81a31a6417780d10d3201cc0e185930bb2149c8a6984508ba042e92a85b729ca1cea068c0b70bb21cbc3968d250b26149c0e184bb097a1bfc305860924aa15e42e3928d08d602bc8c840bb8b0e1c1a05bc19f0bb2070c0c5914d0796003400580b70e52310c3b040b7833e17640e1844b2d6e149c2c980b72c223e1a05bc5d90386062c1e58d2680db01a41e583c707620344039914300da02dc04d85cf1fba08bca09900516d502de039806d22862c9403486f3076249a2036c47b00d301a48a1806d045a02dc126824b115e236c7d688471036442c8658559116102de03481cb048a03bc0348189228601b449797e9045a62bc45785a517ca2a52036c6f30b0e01a40e580d1315e01b405b843d0be502de379858703122a1c21089fc80db5fa4ba3811f01ce2f92034c0d1017601a4a5d806d228604c419a810b0ada17342e580b70229042e285806c816f5fa4190850b150e2a044688821151a0fe405b817680db02ec8a1806929762a54098832102160454036951482172a541e280731f624b8c4238b33066a206c9e2937102f214c4368810a80db0f1419085d923062d542c8806d21e643d45ad81792d7a498a036c0730dd2519c599826f2bf501a609880bb2286034403981350362070c2c3820f04562c4c109831f0be621248eb86c322a61a045ad85db00d204549228e1f03162ccc1bb8ab30826565a034c5870be621248eb915316b60c7c36186850d0e407c427878f108e206c4218fff125224b42e582d716c24214352853726da01b403484af0ab206e493a86d30e050b5e2f9884f0f1e211c5ec892b096212cc5aa8075260e03bc1eb422b841e161c38886f1248a04542e58fb110e2210c423884f109242ac5ec878f23ae407cb968cd50d3a2c2c5868dfd09662744584420f8b0e1f5c5138a130b960454b279245142d06c609a80bb22861c3c0d88b13152a06d41e2845a836302ec379819509562a0209ac0bb2286034437a80bb01a204c450c831f22862d0409a8b27106e09bc19b413581a2450c5a086f30b0e070c50c8b05121a24449689245022a3ec44218847109e21247ff91f52156206c5ec878f23ae077c90091530e062cec59c86d1096214142598b370e1a2742098c07301762c040688b1722862c9443885cb1642161cad28a83248a593c7ee40bb8262449c05d80030bb2173c8a180d100e604d4426822f041e21148028fe31fba237c1f4839502f234e209ac1310176000c2ec80d100e606c4209822b05ae1ba41f48469025a0d0409a8e3a85af1764c28812d200204d471d81512fca0a1e32d8f78826b1764293872b20ae04d2096c5d90a4e4fac9f38c7f01ae1cbc39584d7025a5e52115c5d9109a2114424908123ae0a1cc2882d72dfe0d0411593e6868340040529057043e19ec82396f885af38ec9f5872f2e86578a143c5d90a4e0fa493c8c7b02f20a1c05a8e3b0d164faa143c5cf29aa088c108972d171d06c6a8a8131800603448a180bb02621ba42ec85cf00e60fa41ca8179036234e4117c6a1152d083e55694a317a106c60689143000602ec09880730bb20fa4374839502f2094c2e78e5d036208448b041b184a606c42c8917683631764c518e6d0cb62abc24890f30c8e03a4a31955f05ae0a646c3413184a62acc2e780731fba06c4415813083632aeca518c02817752ec05d80030b2649142ec80d1045e3e1a05dc0030bb2164c92280732286034405d822f041e06c47ee422f93062abc37f86472b85083e05d8413000617640e1818b0b264914039836f0a4e373466b81ab03d6563c2a084810c4e0e8c0eec3bb2c2d06c6209924500e617641b784c5035504d666997d88177000c92280730bb20dbc8a180d122ea105405d817905f62acc7ee81350b0e50fcb28879c826b2decb28975c82170e548038f1681a3450cb7a810b00e6034409a83c715ea42a48609121276e4b441b38309060e47649fc8ab0826b0344085807310ee519ca938279289e150c01f8fcb28520cd409a841102ba0c2c4d941358216034403983350a86549c12e40d181a20f1c1a2838d071e05e436886e910aa0452068c07303620f2c09a820f00e604d40d883cb0216604c06883b10e3a100473a840d10a6176439294fb0e7618c43688341164a2c0454189050de645bc2608067045104d606881b102165fbc206813481a306c41e5807301a20774107c20f0b9e2c520eec0d10362103c20883cb0216604c03981dd0006107408a41dd876217641178341164a2c0454186f303ba460ca858179163641ac58e422f8da24f0c1cb8e1081a306c411781150b960f2c0d480030822034439783ff1972505c1cc839b04de0dc465593e91be508be0d8840f07960a1c117437184de38e2143c4110e3a01cc068872f22ee))) (q (q (ReplayFast.packedGroup 6 0x222c38883f90bc6070c108896712ca25a44b585d310323a3c5f0859507aa03a45f380c3095202fc6cf430d841e012458c806d055e070c1228b7704462f3cb49831e817f02fc75542af81de088c1078049163201b45e783c7055e2ddca68831e855f083c0248b1900da259c4b598af17ca2adc08b83c51cb907461078049163201b44b3896b078e0744c578be5022e2974a994117841e012408b885283a3088c153820f00922c640368bcf04220f1c5bb830d03a22fb41578bf507f21c4495c888b0fc60f8419d83a4855f400437e93b527e215d498d41d1841e012458c806d16ee0a9c5e78211066e2fd490986fd27e207445228253055d0cde1fc89af257107460248b19066a074433c831683a32c641e382c109e60e9420a94bb000e2adc42983c503a26252186d001054e2f3c0248b19060e0c24186831fa2862fd2186c21100922c641e383f90e224ae437995a511162adc3f181c307c20cec1868bed0a1e15cc6bc430d80922c6498194bb1489088e1078049163243041e39121068a466c1848f192dea4edc9cc806d2fb6290c99382bf057a293c144830727f2143c3718853086e2ddc5f68bc5148a03d4b2a8fcb2abe3782107c20f15062c8c2c4822316320b5e9de85f2844701b4591420f841e088c4a38b188447088c59282d7041e0fdc1fa8b012f722c5a111c20f044648f4580422385ae450c58c8717041e241448183f3162e485402c822325e10b5e591806d16462c6439b94ce841f2c8c10782d700da2c6412b8117033e172ca7e94bd164a4a7458b42d7861a2c9416b8c85041d0c365918a15061a2c040368b1907ee154c204430d964601b484f8b192e6e2c5a16bcb23045e083c200876105ae618c58042d785ae1ebc58b42d78dfa5744107cb23041e08be0368b18841f2c8ca678843215608bc592820f2a4a2c5a107cb1f045e2c9450a8b23041e2c04a67884f0f1e211c40d919f01de0b5c9bb8b1a85af072c2008fb3213e2414481861d162a1bcc1db9157022e067a117cdd5163e2c8c115c5492ab5088e34e8b1523ee067a107c4ff2d024b9c34e8b2507e6595c58b41a384b6091208bc1171646068c036924504b5068e08b8b2300da045c5918a1503462c742e68b1531762c620d1c117162a2c8c0368b1904b6068c58b962900b22c920d1d3691206467ca368112822f012404d8b190f92026c5228049163217a4293820f0b22072c9cc83c7129249545e795f517ce084404d80491632259c4b585e90a4e030c2ea811710de472c2ec86e917ea05e40d18619191e1cfc38882230cda19bc3d1823b311a04745f6420f8136012458c824b156e29145f0809b00922c6408b8bf50de625fa0cfc11516320124590415f85923c12085c481091e15e205bc689016101668fe81c30e2e067c02c40b198aa01245ac4059841e070c8e591fd0e2e0164392952c80b31c5c97886fd0bce083cb3181c32b46472c2c991fd01a2450c05b85d90a4e48143ac8c43112234acc2290f30d9e2bb402c847d2ac6057cb7c85030162042a0afc0b70dfa179c10796630e2e47f406881c32b46310c8e592f111222bb4ab185270b2648142ec984508fa016436787591a56450ca5980af0217042cc3484752689042e1cb81ed061e057c0858338841f46142938593240a034423686fd0bce41240e18c6323fa1764a9892450eb21bac1d681ed2909062e2ec86e5261a111c31e410b81a2062c10e8237043a062c1e580d1041e1b7c085420f843a083c0c592450bb21bac068914d0e7e07c4af5902b174e0e5ca42421d8bb258b2107c18b0bb20f2c068859303da4534a7986df021609ca0c5c5d90386062c39e819f07961d820d8c09b1225067e30a86032a59062e0e190990796176492286eb0dfa062c0f881ed0ec2099c6a8418b8bb209ac92286eb079645343979769031325e4024890682ef0e6c1f34131b1424122085d1030ec1034609885270b26070c068925529ca149c2c981c31a4a4952068c607248a042c0988189031603441ab857b02ed034606880b70386164c293946d0e3a1bfc304830d08d615bc2bc418b81a21bfc30480b70386164c29385e90af211ac0c5871d28da0c320c5c0b70386149c2c986ff0bd215e4235810b011a062409892450c16182430395ed0eb22f52068c13102160ce4068418983863a720bbc25724b904c61e581c303bd042e06883350c1618242c9810b269e1d643b0410ba48a17640e186ff0c0e164c293810b02621cf42db871d0c9e05da098c10b033249140e1860b0c121bfc30380b702620a249e581770e3a08743f6915b2e3905de0e195ed075660ec01541359dde3b441498d76826303441998c868217182430385fb0386042c39581308217182430385fb038617640858729026354b43b0410ba5661cfa068c1c30b26149c0688e1f02160a2409893d51b9904c61448cc882170a241e58d270796034470f86ff0386164c92285d90a4e49549ea857908ae04c4368810b026a38ec29f94dd00ce07c42a0842929ea2c6cb37880f08ed04d606885270b26070c9ea81311c3e04d43948ed11e760a3c7774135816e0344293859303864f5437f857908d6387c30586090bb2029cc1080210332150426d8dd6821702dc06885270b26070c92a93d50dfe15e423581310c1618242ec872d02160aa405391910a81042e05b80d10796) (ReplayFast.packedGroup 6 0x2e7a258c003182d041600181048957000c5d34435800610d2254c00309ed1236001848c846b000c11a449d8006310a23dc0032b7111de001872088eb000c3ac446d800634aa234c00330711176001888688b7000c3d0444780064852220c00318d510de00191a8884f000c81c442580065952211c003252d1086001859e883b000cbba43ff80065a721fcc0032a590f8600190ce87b7000cb1943d7800653da1eac0032bd50f4e00195608757000c80143a580064b921d1c00329650e6e00190248393000c0e4439980064d9a1bbc003191d0dbe001915a86d7000c8d043698006453a1b3c00320350d96001867686bb000c7dd435b80063ed21a0c0030c3100860018020867701cc19080be867313c40a984e8866f18b405d433391e65542110cec304423c9a00fccc3003d0ac615880be86630d64080431f86d23b0217bcb9b00922c2a17ac64f07550bc66e58dbf0a6236120d8c51b1d9106962918d8e81cf039c0d28f3f06ca3d9a0d2c0e706d60d747a440e79c5a384c1af8e188017039c00581a512f206c447283bd1226026ca09893a8363039c00581a50362002c073893b034a25e44898fe5109a26fc422908105ea1b4402c82f085eb5b1c8a642f18016039c0d289cd12262134423881b0b0e4dec1d897e883130124486411983860eba005c1890016046402481a51256067c47f4189809209a41358189044624320c4c0e70312002c024962912550b368a585f280170b34005804901ce062415788ff2cf2016446642cd834a161c02480e7031224341db96fb04d658d400cd3ff017d002e02480e7003a002c00c80130312550436d9688856f012447f42af8dfa099c13581cb075d09bea0680be84470864c0a41a581ce2492097c26904ca13349f580be82430bc49f380be82330624073c00d01ce09a48a18073017e099413381192a5e0c3c9c2850130050466134826b07ce01cc05f82650016004c19a88ad04de5fa41e588dd011201c46a940e7801a01cc05f826904ca09ac073811902423ac4166956d271e103c397836282430464006826904d60f9c13283d31c36103c7b74119801a09a4132826b1dee3a8c1ad8efb081e4e3a073c073017e09a413293e72bd209a403980bf04ca4fac9f384e5001a09ac9c7872f26ea567c36b8ea481c74c3c05f40bb8b5e5072045c00304d24e7a00fd44f04f200fc127400d80da003200dd04d2bda1b3439f400d966201243e48c0c8007007c1a0801f00da000c00f800d134e006c92290a913a5006e3e4801e801b007c006894f0006450c4fd95a511ee00569228100801b000c00f914300e602fc073800d0036005419d80e3118a0d9c19380c102020dbc6de8da3023e4914209808b10d9007e00f80bb009224f404d89ca8177007c00185d901ce109448a890111de244405d881f023224744e589192aca210c8559525066e24ba05dc0bb122a000c2ec81a48177088c00185d9003e240448a80e70bca108c29484250b264914c2281bf12121b442bc83b70dde02ec4e5401f803e0adc0978121046504be0248003055e47f400185d913ce0bd44da812f13950ade00f80030bb2245409081a593ce0bd448c9449139504868fe8002803f048400f90d71229007e09086f3045a000c006801f0092082c15b82af04ae272c3b0895b13320bdca8281a505ea4fdc4be42f78b9e161c02480030bb2039c21186170b2661142a086d102f24ec483d89b9096226d215bc04902421bcc11680030bb2108c08c806f136a09544e598450b9e1b52090c9cf009224ba08cc0030662039a001c37700920ce4199800d0c02000c4e5893d139e270c2e7884d12b6161c7f28845063e26644be8fe3068a0f2409082b680070ddc19c8333001a007c30b8073017e045408c800307320bdc073860f0c121804289851513be1a6ca3c86530d12031c6e34399929e082c03980bf01ce109c21288c501825b144c483990a1e0f1c03980bf064e46944d383f911510e661e3894f01de53449cb89a686ef0ce4199800d003e006c00a892f2a822404493806d06ee226c48a806f11261a74bf1814527f10dde7d8884f00da1fec48a83f708110dc6bd693e7082660f21b7d3ad01cd0ce60738423001a109c00d86090c020ce403980bf0676038c1a0809b118a03041b3941f0a22194c6db436780e602fc060809b0c1e18044ef869b07b50d060368926867701cc073800d0c1e007c212801b0c02005440f896d28f21a6c19a94cd049d0ce64e58333001a007c00d8015013624bcaa085cb0136161c48a8fb1253a211c488881b022e4e0c48443378c26185c3008891001a007c30b811327f10cce38b968501cd0c7e02489cb013624f42c082f5046602e4157430d866602fa17bc42d13e50bd6474804911a10abe44d8049116d093e6ce82f5017d08bebaf85f084472454197889a841f0b9493841d185ee517c05f419f8aa60fdc7de412f825e52c208bc6f322b103a60ef9130817f083c0248b192286083c07480bf020103a61078049045d02fe157820f00922c6403680bf01d22ddc0e594ab022e0912074c20f00922c6403680bf156e088c5e795a517ea01248a18b18817f0744107822300922c640368bcf061a092c1278b77063e02fc922819e817f083c0248b1900da2914a6886f326062fb407895030f46202493281bb0372155c2a8854d2b26)) (q (ReplayFast.packedGroup 6 0x37421146798a7e037c34f87c311e5088ec578223169613f43c7867b0e7218d433c853e8cf71e3c31c867901be1a6434f46798c2a00aa111c2230bb61e3c1998223315e026c5a685db0f1e14fc06f867b0c022d1c59a87c30cf213c45a184a52add088ec57809b169a039c2ed878f04461e64386c53f01be1a7c34c873884471c34388873b166a0e041114799b15e026c2ed98430f3231142e88c7c8f332d3421792c7111e475c41240e781ce171466f46998b82176c39686e909e2615c80940e78f1e176c086879901ce17a439e873b07021a6469186528d3308649fe40e78d32001c8cf80e68f331e3c29f950d19bd1e3ec5787608ee31b0c3b7d4990be51d7e5b386a716bd066e0cd85f28eb3181425a83a48177176cc2187ad0176560a3a7c0d7042e50da3a6c38506f249f229bc2991da90b0e1618536881f0b0c207401f8586007a073c2c301cd1d1e16196248e6f0b0cbbd433385860cca10ec2c328b902fe10e80be846f08dc05f428d851a02fa279c4f3017d132626480be8983130405f407380e602fa390c2c314111c3e16191ea895712ac05f470785863bfa381c2c313911c061618d028def29d405f46f58586387a378c2c325ad046e161811a8dc70b0cc0f46d98586308a23dc47b017d076e0ed80be8dab2b9c05f445d88ba02fa369cbeb017d1b3657780be8d4b251405f46a1924202fa34fd40f017d1a6e16196268d330b0cc0e469785864fb234ac2c330311a4616192608d1f0b0c643468b8586516a343c2c327491a161618e528cf7473c05f4679ab0e02fa33bc2c32d2119c61618de28ca70b0cbec464f8586327a313c2c31cb5187616195e28c330b0c6ff46178586416230ac2c31921184e161926a8c1f0b0c4184609a48202fa303d32b017d1806c0d80be8a870b0c2a145fb858619ea2f6c2c31ec517ae16193de87af0f5c05f45e3ab4e02fa2f0c2c32b6d177e16195e887ab0f5405f43d387a602fa2eec2c32abd17561618ccc8b5f0b0c9a645a58586549a2d0c2c3289d167e16193e08af70b0c88045758586418a2b9c83b017d15be16190008adb3f4405f435b86b602fa2a9c68f017d0bb617680be85d30ba405f428185860a02170c2e1017d0b9e17380be85cb0b9405f40e181c202fa171c2e3017d0b6e16d80be85bb0b7405f42b5856a02fa159c2b3017d036606c80be84f70b0c13d40eb858603aa160c2c305810be617c80be8aa31a5c05f454f8d2a02fa13ac275017d0bbe17780be81ab035405f40db81b602fa2a4d029017d14fe34c80be84e709cc05f40df81be02fa1fec3fd017d14de2df85b90b8a028ca2d91eb03f914cebda80be8a5355ec05f44cda4ee0082225cce719de0b1466743f187e20294090440f829647aa1f4d54d17560b248af8f7486633494821427d80d20cec7538073017e02d471d8a691e2a0a44a4490551da901a603980bf081e01a431c8c911a0609e4397827d2f960cc41f482d5054235c21f4c073017e5f2c6b082991daa5e2412e4331881e01a413c872f00e618e468180bf04fa5f2c6488da3054234f213ec06904f21cbc03986391a06519c3748ff9081e02fc20983a716d909e603980690c72324401540e7abc65e2a034c27900e6401c073863504fa010cc248007081e01a4c4885d1017e045429983452bc509e603980e70c6a3244803827d0086612408a8a0b13dd039e13280730e722f6c0738d030bf617f42ff827908260cc438e84cd29360fb2198c073017e5dec3cb427980e602fc0738d030bfa17ec2ff82792ef634140afcf2702be3e0a13cc2650e3a3f2c266949b2851039e5ed806900e6401c05f80e704f21c748cc8ce5066109e60738073200e02fc13c804307d109e60738073200e02fc13c83e9b0920cc213cc07301ce093c13e85fd058201a42078279128e51f42ec83e884f301a41bf807301ce093c13e9001200e53e420791a3049e01cc13e85fd058202ac3179001246a3de2073c73917b601a403990070826039c021837f04fa4ff403980bf16da401c17f82fd20020cd4a7c92351cd5039ec24895e80d301cc05f8877289e51740348cc316da104c127406980e609e48d5827b089617fc2fd944f10ee5174207900704ca02fc38e84cd022a01a428d8413066a039c09e8fb71661103e03990071bfe5894294944f28ba103a294c0731bfe401cb1298490a5204541bc9171221210444f7452980e637fc8039625309202fc2948007007e103caf181150a6610344f74533ae46553447082c71c1214c4780440fb09201cc05f8739081e0cc2294c0731bfe401cb129849017e09f4ac585fd0c6a103c20887972ef60cc628d811481cf099403980bf06b221dca27854304f609e48d594670ebe17ec2ff80090896045407383570e3a01b4266833116b21b6c3448fa481cf01cc1ac946723565174a278877200e039c66191711f95039e03980bf049e103c0738e05059e2382199d007289e5174199451baa9a238416a8e211eea14c47c5450b80e613dc05f45039ef6140c760450580e602fc9f38e3b1dfe13dc0a88ec10a0a35c414e8f288a0b01cc05f850385a63c9227bce6f1c6a0b4c72640e98cf20d02001c00301d1027e001809e846f000c11b4273800609ca146c00305190ff600183fc823b000c08e44f380065e72266c0030a09131600194428983000c37b44bd8006) (ReplayFast.packedGroup 6 0x56c65b488d8cca0f4c1c3856b09d23fa42ae856709360cfc0398cef196e056c12d44e9867e13a44a68cee89d30f4c31c8615067e0f4c31c846f1a1633bc68c82e7313a32542748ce6867f0cfc68984951a1d0cfe33283d30aba159c24f833f0c723254380833f192a0c6c1768625a8ee18921e9c3d3111a088c2b3855d1a1a0b9c24f814b10050f4e677888d0556223c1e98151196d0f4e132852d0ace157424d84990baa0f4a447c52721450f4e03e83d2911b19941ee85ab0aba159c446849f044616f439f85dd05d12236332888d129a0f72446c223107f149c15589bb1a3220fc64a483b8b7e16ec296807d028202cc01046658a56149c9e886650072574c1634665907601cc332483b8aba159c2a1849e8ccb15742b3849f04ca16f42d592cf0cca4a8439d87cfa5e21d82332c55d0ace127c96782c689d3199440042c78b7a16ac39f4223844613a428b85bb0b561f3c27882c700d21662163c635058e339c5ef80690f5a189c003861d2c361d8467c46259a32189467747cf89d213841118517107629e43e7483b8b32104c69142c7992a0b1c67742238b7616ac41d822290ef2d2c1978a24907713a428b82650a4e14b4279883b10ee01cc12b82e700e633bc195832d0f3121dea9e8fe7070a5d9a41dc07309d2145c275c25b196d13a62dd85670b56157427484eb093612642ea82ec8837045456e804915210d561098abc836306c403983551076106a13ec41300e600ac4a69468836309f4034883b06aa01cc0d8835510760bba0d8c4130361214e2098832907719cc1aa8073293a5e3c31488330ce601ccbc7862908263e1a419d48900e51c1ebc2802a8d6f202c03944b99e062b14792441b882601a4a34435580e6200c34b8355006a0524258807310060d54383814b0ba220ca1aac5d100e6200c19a841b082e106c0398803301e1a3c096820f2a2a00f48158c8110ee0cec75b8354883720ec03985d11006106c0a884b90bba01ca20dc0730d1e40ac41d80731006106c01584112549106e41d80730ba2200c20d841102ca600c18394dc883701cc8a1868f0ba2200c20d81392c7a19cc82b978f0d6e1c74318831713f21cea419d63d025b214c397841300e6112c1778c7f10a604b4419841305de1ccc01e87ca91171ccc337978f110f1cac821487585de0b16b6182c4825b21d409683c7072904b620988751996251c20982ef007a1044a888073089631fc4298887025a1ccc395869a910f430443ac94708260bbc0398887207a601c43a488790a6104c39987ca90ef251c03695c490eb0bbc2bd812d03511f2e1779795058b0bbc039811508aa55345d582c50f95216e1ac8363207e33da429c41302410d9e9688366906f32f46508531198d104e41b841310a6216c32d849500d2486242dc4131cd9046e17e941b0235214e2098e6a90a34124044484b8ac215940324837906e0bec209879700e520ee19a880300e5207640e958f0072074241bc41320aa39b2419c803137a139c39580a6906318d402187ac9057200c64a8823306506c60d88da09043084c5944401880258f240fc4e11005205e052870e880349ec86d8ce8821301b4084422b86120482109c04904562c0c20088210666084c1f9881f142e205c38b92f10d6a436459648218092207c50b822b1606205c38b86fd25e2574434e8b2d2d1a48c240fc0491662012440f869d045610045818233102e01646948b2e903f45ac40bc049166608ac86b8b0284570124115919f01de207c5998817150a2cc4a6788432ec22f7459648178092207c599822b233e03bc40b8a17078652f49198b2c903f46c4115481984323f22115c819009208aca7e8b2c8457012459888190e2e4bc434e822a90330124200833316625cdc5994817809248f4542804916620b5e2c482d68eb317f43ac428d87920a32409c71d07d9203e1ac93ce85d701a41754809aeaa0bba0c5c693031507660ec800a8fe7002c1bb403380665a9202ec26700b903a613480e885df4fac17747ed93ca002a3f4d31300151f8e13586cb0681076e03981da8957153c25542b980e60ae23f0c3c1223519c629686708c1f2794307449d8e2e12723eec9bb16ba4cc45a842f99c760be23ebcc4b00922d3a3e7cce719de0b2468c47c9836e2cf23ddc24f0d0e04823d9c2bd00411eae86083ce8f53333c68c82d319dd022e029808a8f4f393c6e981291a9508fe11f8d6c8f4b35c46b082d31aa51e8e055826901160eacb7b47a18c3a0b8a1f7c53f09d90176050805d00410e6e1cd83ee8f3f15743d340e98c8203a23cdc34507920e323ccca6b0136286a047c46f011d1e3e0f5825a8ea70a6c6b1474f80e60f3a386c4dd21990ebe37e83ae8d3314b4010467b9c9e363c0938dd28cf30da487e42cd8b0e0b3223bc3b729cd0ce60248a9486672c9c0248bf6847f58bc6be81251b4908766178049167d007e10e80e7021a1aac35889eb221e337c3a985b10b8609941f0801f0f86037c111c53f09e10876073810d04ca0c3417f874f30860874111847711221c0411f872f06924afa11fc4ed02b6090c2d885c30671088e086826504ee18d40e48db10919087618698430b420874276815b304d039e3c780e70e1a19e2073c5db0f1e0ccc11183250f1e3cb43c780e7047e2534015423f8bb6099439e87392a1a49ec34c823f01ae))))) (q (q (q (ReplayFast.packedGroup 6 0xf94821403787e206c4209807302fa149c2eb8171006e17a412680c105de1394bca803d0d16439c2d785c5255103060b8803708220fc40d8817d0bae01cc34f80c121ce15941ef8246806f05f41f8812d006e0306039869f0362175c293841309ca1354669872b0b8d00de1f8872b02fa0fc40d885d721ce157c2a38073025a1a7c060817104a6104429384130e1a410c32983df02c20d1401b417187e206c40be80c1082601cc0ce817108290676272880a82e3175c2a3817106f640f4405417d87e206c40ce84e509ae139c0be8115018201cc125812d20ae0f9434f8cb90ce2171cb61883684970fc40d8819d09ae139c0be80c1082601cca0a88750d3e415c1f28d34833b05f420986b682fb03041f88073082206740be867d072905f60d48cf700da05f4598419d81820fc42098073025a0bbc1268677058903061f8873307e21cac1f881b104960b0c20982ef00e6334c168826b0e1a217432986950dae1adc20880c12aae0e540ce841d0cb620ca060c947022a104c039985d00da104c03983cb0db62cc419380c11b490f2e36d8a5085870fc412581b109ae0b0c82b80a507ca49fc36490430ae20f2a364c56b0797251c039870f0de207fc2088202858706c4125841300e631fc22588868497251c20980730b621a7c09682ef04960f2c161469f8b8a16e42df85b107c6194a34ac0a5255d19f6a3e83450c3914161b68e0e87e3104c17c807307e2176c282880287730ee415088808cf31d54b3f401f803e4bc4073466580da2cfa327ca8901362b7a322c64504223092322cc65160d189600780112e2a0b02307c76922d517ee95f82be877b0edc1de8a888b67251c0d441a383960eba02fc05f034515a66de82d51f19159e1d583ae83c7159c1c4800b0e2e57f483283cf0e5e078c37e849d25e2557417f83af0f0e07422b3c38900161c5cafe83cf03c6419424e92f10e5e048417c83090f0e0eba29bc30b13d913ae37286df01a20d02274c69f0a7e23ca24cc327064a061a216cf1506be3c4a15ec26504d2048213bc67d0b8d0326b7a80c9069a4b62064d0fd0a525bd411a83db09d213ac15e85650932574429496f50e460d2c2ca81ef03f207dc28c839504ee0324216869502c113ae12b825b1f8e5ff215ed6f521fa0f6c391834b0bce0af413b8635019210b47e58bdb001e12342d5917119ca0954824837928a90af629495d121fa5bd411a83db09d21d5c86082bd2dae1ccc27582d12e7e59841f1838f19520e4a275c1510aea0e4c1f18d0f2cc113a62cc82ff02b6053ca148fcb0c6a520224ccfb304a9061e0c388bb14d629b450d879904ae173c517887114aa009c2f88587108e206c89b8a4b0bb21c74a7586d107764dea0c3c187149629ac7d888451fc6478c50d4187804e29ac2e58a6d030e29544388799145d061e50d8a6b0792555c459809b04ae061c0ce93270f6643020c3c3450792573c843402781a629ac50d8799145e5b845258499108e2f642e78d39030e22ec2ec8179004e21bc50e44bda5a20d6a24cca1b109a29aa20cc2c1061903163a580c487f70fec64e8c2087bb1b241ee87f287d7552c03286451ff90f7606886ec87171c742fd40c5943603145a242bf84d20afc33c438585fa074205dc03f01750cfe00387ac823304641e742ab85fe07420c9c70100e5050e6b085371e29034e4fe8049140e01b450740c78832104c20a406b9186226403680491169000e2938003022a031c03580030a4e16ec2d58223202613c44dd856701a614642ae85690ad616cc29181430a1e4bf41118527202631da069cca3193101ae1748831129a01ac411806b129a1e7c00185270835000e00180d30a4e088c80982ab0e5e348a069c00310620ba2001c5270a5a034c0c980d30a4e088c809800307020aaa001c0d319b601ac2938223202609942df856b055618e4001419380860dfc0d640d39a3216ac06385bd0326034cafe873e81a70bec673833f0b7616ac2938223202613c4035838501a632521c2c2fb00d6088c40e8ecf02aa5552069c0730a4e088c809879f01a6342c41196a681a7149c111901300921e7c685882301a5064e3b5806b80d6031e6868d1280d701ac293852d03265c9406341938a56149c9e840c780d60e2c2d082e880d7149c111901306b20e141bc838707160ba40c98ce700d6012468f8d0b0556325467e8ca50c9e188c08a80c702d6313403b879487a7045461641938c6a0ba43d680070b7e16f41f5861c80d718d43d680230a4e088c80982611a160aac64a8cfd194a193c20f8b51013205ac035807703250e2e2d585270446404c2dd84f1107d0cfe68c82cf1929088e1e9838b067e088c2448527263214fc24c862487170f4c2748223008e149c98c85bb0a5a159c2b4856b0aba0e2c250833f0a7e514406c947509790e2e1e9852704464c6424584d909d216f42b591bb0c1e0e2c7f482230a4e4c6426d851707ba104c275460f8a4e088c31d934889d3149c295948c8933149c98c85bb0b5632fc17384ee87a7088cc21852704464c642de8548867f610c111c66504460dfc1c2876b0b7a1994111833f071616ac39f82e305da0994295835b0086159c2ae8647093e126441d938108710cfe3328223070a0e2c1bf8d130c5e183a111c88d0cca0f4c1c3856b09d23fa42ae856709360cfc1118cef1056) (q (ReplayFast.packedGroup 6 0x4f5c7bd4033806600a40168a1d04ae1e640248a250efe52c2019c0291f1200cc7948f7b009637ac0948d7100d63b140198f29009637ac0948d711cde15dc01680bd05363d4a025c0291f120c2c019824f1f063dec01680291f123e34a0484d309be140429085771a32346c3208483092639bc12b823b047a20a47f6403384c200a47c4804b006636e40148f89024a3dec6b8804f00d71e2c7c1404f80520aac7c4404b860a37aa019c04b1ae200cc773802d04be1664173404b9f1a39bc0198ee700960b9c01a802d1a32346c02791b91f0607ec098404f9d8a0a447a9404b805a1662019c02906063e22014c033005a01ac01c804f04ca39bc03b8029009602240f283648053013c6f58033005201ac1a18db91ef600b4130859905b63c1c82787d10f0a025c03b822d01fe13d4016851f0eea3e0a03bc0291cde00b4130825680d700a4019807700d60b6c783406b806600a40278deb00d601dc0398d711b720094092804d005a0274827977f0f9a1f4427a87770efa1e147bd963901f612fc116851d08de01e40e783d880d700b414c4029806600a4027869d1f0618c418a40299e5200cc132802d011a35c40148f53052a3e0c773974f0baa10e432381c312920ff2014c033011a35c401c804f1bd63ca46dc8127005a031403980e515a257fc1ac83791c423d0c01480490f3239bc0fa8250805305ac1318029024e01ac04b90310ef61e4c3b381910096073c04440e5806618bc7c140c5a22e36e4794802d0c2a1864c21831d0b4a146c45d8ca70aee0312046c04f1bd63ca46dc8127049e00cc016804d05420a5c0128f531f063b9c31786472bfe023413d831d078e0f24013408d9c42013c6f58db9012e00cc132869d00e60ac415a8341072e3dac016806b1e86098c0b587650f0603ec11683fb0d8e43fa027c033011a35c4072804f1e5215c4127404f806602346b880e5005a15dc2cc8d7106023b9c027828f1b720bf4783866901320ab414287cc81cb00b40728f2905330a6417340e5807e02840168d191a360a8414b8f531f063b9c317987f00ba191caff839f073a4a3c32c93d708fe2694072434384c21354173408d9ef600b4019803900a6023424a8f8280673b140198f7b068635c40298485070b0e1417c448594463e0a1a1c29d05260d0a147c63f051d0d0e794828f86023b9a03bc02d053100ce0198f2900ee35c414e8ec480ef3dec0198f291d8a01dc1478ee680ef01dc2028f8280670d0c6b880770b3e0b747838deb209e3e0c3e687bd006a3b140168d191a3616a4323958f090a125c2488aa11eea409ca8980328b531a7418c459f868635c413084d500ed0d0e7628f83053e3d4c1498ee7073a346468d839f2f1a3dea03bcec505f207447bd834300ee35c21ecc2511cdd0d0eafb8f8285331664130c4131f19033623783d880ef0a4c17d8ee6805b16cc066802d00ee07442d982fb1dce097e1498ec480ef16cc03b80cd8b3e35c203bc5a91bd600b46dc80970b6601340128f830c5e01dc78382db05f60bfcc2185430f5a3b9c7c48f75000e010c12f82990c7e107c7108f530e8e0de47c58f430c4605ac36292750eda197c3ec8343058101de7c1862f005a36e401285a91bd6013404b81232f123b9c14c8f532bfe388403b852f0bee3e2c2988f750f864c641bc84bf1e8605acc218261019917de1c3866680ef01dc18685b280ef3e0c31797891dce0a647a995ff1c4209840168db9004a16a46f5804d012e610c2a187471eea0d641bc8f8b083e3d0c0b587630f221ffcbc1807700610336066877b0ef21d9c80885f68b6716cc17c802d805a3dea2d9cf290b663b9c14b8d711f0657dc7bd4631b08e0b822d9d7891f0516be31587e28b533dec0a28e6e8b3f05547374571852e15c22bbc0731f1a104c1908f288ae30c1c773437b86f63e2a1dac81924dd069602480c5034901b6512806d01a6096c50d8a250aee30d4b2b869d0b121c8c2f39685144217cc421884f1ffe47d43fd90bf0ae2167c18d82ff21820ed4410459fadfa5e5cb1a82b12bae00622b8ccbb1cee449428f82090e1a0fb44ae82b105fe06720b7c5211cd500f62cf803d0e5e523a01ec59f0c6200f4396873502de1a3cbc785710ce631fc34d416f8e5a167c0b780a30de10cc663f844b0d15028e05280a318fe112c821416f8e5a1cbc2cf963d04d2035c2d4852d02de0cc22d4c5a906de00aa2d4d03d227e5b0a2b8c52b089609a43398340825b04b412682c4827704ec0a5884a8a8f095cbff450b8e72409c9ce960d0b52027c39e441188220b120f6c1ed04b5139e1b4904889af4c54ab242cd876e0b3226ac14b0b3110763ac84ea882b3ea47d386b91e750fc62d986f081cf0954073825a87cb40ac0e843df8c7251fa1e5c5691e590ee625a80ce80bf017c2bc437b9e560b546dd433b9b6e603479342c588260b0e19d8e4c84971e5cbfc85d11c6906767378e4d05aa362a0bec5fd050105c6034803681d3175c86f4037882600dc07481398e5e0be2074c0370e5e104c285807302e2104c0d88121100604e401b86cb033a18ac07497090ca905c620880370d9609ac209807302e2048482387a902fa0f8c3ac819d0c5603a43f18647062e1a141dc87a4833b01cc209822082fb104c0b8812100e61cdc2fe8605082601cc32a822082e31cbc01b40c1a0ae) (ReplayFast.packedGroup 6 0x1ccbd681af014a0312019c00f00e60d642bb8033005600f42d287d32f5900f62008f2d07960b4c39b803502fa3b22019c359001601cc2098411058a00cc09082f90f52411c01b81dd06c6029439b85750de20fc43ac81510a7a2692019c411082615dc1ac80730c2600cc14085eb0bfe00f4af683570d22005c127935301d60fa42f68114807b0d6401982810bfa17ac01e873726a610b41648efb06be3bda01ed7cb06f610b41af82d51b5500ce1ac8007001200fc021824f2f960b0430683571de60b543da400f80e600cc0078413082205c4034802d83ba00f41b1400f80660d64039802b005a415c30e800f000e005c2f0948f06360cd473a8a6927de152a016c03300560d640d88073080209f40a5894d005900ce0d880730bb600cc209872b00d2028c82b861d0ade0b4466980ec806706c42ed8073006601a4390403383621a4c03980dd081a01a405183350236415c30e8007015e00cc1e687068067450c03980330cca2e94524403380662cc45998195160500ce0398069014615bc13487b7005634946918033308256541d240dd80d206c405182fb2f81028e051801c817b0b1473a4061882205c4106401d803a02f403080dd09c239ac270814f300503fe627809b1685018603085f5003903ee024809b18b5018605e80610ec254a48b54061803a58f406e80610039037600e80dd01f602f43958077003a176c2cc833119024624bff40fb803a1664b1e40dd8b320bba060c891018102f609081d1017a053c00e8599024101de07f802d01ba0072016c02d00ee03ec051802f003a176c089872f0e5600b408c84991d4e1414c2c402d814600b208cc33105dd044e00e81210146166207fc0a301fd03ee05180fb01ff00bc3b040fb803a028c04e8bd701bb0184b1e40c5881e00aa051c0dd018a00742ed872f025a104c39582ef01461bc43e540dd818a00740c09468818b0dc400e40bdb07a0072017d143005d01deb1e801c805f01dc01780bd0a8e007205ec00b005e0bbc00e81210e2e028c06e83ab00ee1a4c22585e7208602f4b2b83e706a20d74320948a817b048438b8efd2c7a1cbc87f83f880ef00bc1778121003a1c5c05185db248602743978077247a0f3c42d4077813a0bbc198870f06c233dc1cb816880c300ac0a59468805f1c5c00e92f10d6200bc1f285f4805f1bf438b955d003a00b401781c3075e179c005814f00b21e1c10392030276196c22086710fcd00be00583cf1d360eb43ed81cd038e1102016c599003b01cc29f81d10242037c05e80fb0e2e152400e8d0704b600bc37e871725e2002c0df8073005a61a41818fc120120462017c7170a921b9c370802e80bb1c5c2a486e10dce130415d402f855e0ffa00ec53f03a2048403b80bd01f61c5c2a4802f0dd21b9c370807301c20184296801d00ba179c06c80ff018a0e3477e875906d24a2c21240ff8e2e1304aae406181c2036403980ff04ce13cc03083f881ff03143f483ab27690316368837d272208748da85670f9223748c0890c80bb017455a837d03450176a0a826700ba0722017c0fb0e2e152405e807700e600bca0a80c5013900be00580fb0e2e00bc05e853f03a2038406c812100e6176c07f842130d2179c3e783030eaa046466d8efd12ba39aa07fc0731d3633b207dc02f00e61d82072c3c12e4d038e80486e706fa0d9a017c5db0a7e1cf403b81d101be12fc7858073176e1ce471380291d92188481d802f10b21ef413883591f0e4e741ee40c5a012505a05ec0bd018a01dc039879b0f55031605e8077228d02f638e853f03a2038400580bd00220d3c1cd40bd81c61b4403b853f03a2037c03980bd018a0394128874f2c2620841aa821314962df44168c0a81cb031407180bd0a7e074400584f30c0201dc07080d901be048403980e5266603ec2b18813134a1484ae8876081f71c741f681c10b7e16e4683820103fe05dc82440e583824c44a9e8595206e204c0bb94c72c29031629f81d101c61b7c3728077017a180403980c500b21d82062d06b0016037c03982510ec2595c1cc816e817b1c74046c21907d901de29f81d101c2023405e85e900ee002c0d6903d2e96031407182190839031603b80bd0a7e0744070808d035a002c236903c81830da44f64077817a023429f81d101ca0e241c190710dd21b440bc80e101b201cc03b8013124a026c42a954080ef176c29f80730ec21cf438d826f01c201dc06c80df09e61094235811329c6497c3c79552817b14fc03980c10a7e074404680bd09e601cc06f825701c201dc0e080c5035a5d2c2c9818b0dbe03ec2f387171122078cb3584e7040903ee039853f03a2037c2ad40c58a7e0744070808d00ee02f4279807301be095c1c48fe70a7e074405e807301be095c090865b0ab61c5c260955d1c8902f629f81d1011a01cc492800b002605e407080d9018a068405e80e58a7e01cc06040c581c214fc039807701831ce49598548817b1b4442a81b72a81023629f8121011a1c5c2a4807302da078cc34409d9042084c04d8c0c811b14fc0e880df00e605b400887610ab650549f781ed04b607bc285887e80ef4b740d3406b829a1c0a027c69f0181012e9e6803d2ed100ce2c9982c805315dc0148e6e805b0c1418583db02425874127402980663e340148f89005a346468d8f8304b6095c0df87610eaa))) (q (q (ReplayFast.packedGroup 6 0x5c60068b7c82df003454e416d801a303a0b5c00d186104ee00686130272320c42e41398a4e088c809412d801a2d3404d8c60810f021c0374127801a2cec0248c2a823716b42e0873c81ff1bf40e5920881a3003402c80d10ec208da07dc20b0b9e12b4118854d0aae4d7c2f740c98192038e8fd8da88193395474481531b2d017e006979a805f5b7cc55401f801a210441a4005800a01bc8b5869d001a53f407d801f0f32407c40691e0803f0034a7e80fb247a193c1e296dd0ab21632002c00d00de012402f916b0d3a0014549923d144a21dc360886b102253f48f08b5e800b0034925805f00de032402480ff16c645ac37e81cb124a1c5c1e885e7039e165c08d825b021a3f0412382090b7e085c2bc864929fa1aac5af8c631a1215fc0d180050162038c1f0801f0a921894017411b8bce0914093824080bf003403780ff023604e47d8884923ae211c5ec884323ea162c02485e729fa04b42cb979b151e072c37e916b0b6208242df84590d3a15fc02f84730d822a34214832501be34ba09cc0ff083604b6a7e923d0a420a1a08dc06f01fe162c0248717078649a4a5886ef0aaa210c423884f0eba47d440d8bd9278a1fec34e952b08e6102c3688531064a1524a7e87dc81ff01bc07f811b025a5bac2c5876e825b176438b8403296249a442388490dde4924b3e91d70eba14ec094c69d2415046e32d8f6881ff1764024871722d6016434e8a9307860cac20587f50fee206c8eb870524361af2064d1b1001a0324024806f01fe30eca7e8b3b043a52c44218847109247d45ec91d71baa422207fc0c9009203fca7e8b3a81ff0034064804901fe092454383c300de08742c584590336211c40d8bd92a565c649e240ffa47a032402480ff30c62cea07fc00d01920874024806f0336210c8fa81cb22d64a1c12240c9801a03fc3cc910f019103fe0068123076a03fa07dc00d01f62d1a08ac00d226503fe00680c9966a026c10e406f801a045407f804916aa0324006806f143a04b407f811500922d54a6788431ffe47d438b92f12d0a1a748ae811a81932e64a7e812880df04ec0068139173201bc07f804901921ebc59b40c9801a045407f804901922d5209dc00d022a03fc0248b550e2e084c09c8b9904664bc402c869d23ee2d4209cc0ff022a01245aa810d02521d6c3a886b511d504c61928406822b045407fc00d026204b45a180ff1732173c4d8813918a2256c613813b170a301209dc00d0386111c146843704ae200c0d24139801a04c40968b4301fe2e64426884923ae210c8fa8fff0dfa1c5c02c89ed2d0a313434e811b1fca45744128c0508ba2872098c00d15ae03fc5cc81b504aa04b45a18107108e442c03790cb14c504560068115009204b448b813b166e04e4bdc8b99033e04c209dc04907ea42b4b1485cb042649145a84139801a045409685870e861d842f988430272248c5cc413997ba04e4bfe4115822a04ea09cc0ef027104ee006813b009204b459b8a8b04b655e484f8b98822b003409d8049166e08cc08a413b80925e9c5454139aec2046a08ac115173104c62238212825b0034627804916a504a6024811b025a210c09496e716a904b602494cf16a504a602490ab2ec2250c077919f166d049e2df8678823700343eb4119801a096a08ac00d2389044e2158f7081931bf406440ff801a03fa084c00d13b21d72076c00b09610376713836d1f21031e796812b1b7903168049768817b0acc7f040af801a2d1404d80b080e706f40cb820280d30124439887d21ca17bc7d8859d0b36422c5b2404ba1ae012a030c00d2de5012e0068587009201840378a27065e17cc42491d707821ebc934955b0dde012c3614061801a1d84116825700c20c347984061801a0124219830d056214a442f8c4120561a92027c00d076e5bcc3b0802b244607d47ab404b801a1a74340804321fa49442b64043a2d62d0201fc03f19d21cbc127403f807e18e430a802b001a00fcc21863904f604bc2ed872f09e21d8411a856e807f04e4a474037801a095c4f1401d801a0994134801c805b3d647af84c31b5d0036034803f066a0034016803700c2290a01bc00d005a1c741a5803f128e0be48cc96c3006e105cc52837d0e7100de2088037071900b68a1800d0212010c161803f128e01cc208803722e23c64016836303ba0be40d4853d21de15ea021c0732c7a010c6918d25291e012c02781b0807f01a401f8411058a00dc00696f507ce4ff4a1780c5036219cc34980af10a6195421386472c1102be01f8411058a0034034803727fa50bc03983e7015e02f2062c03f058a0034034803727fa50bc1f380af0822104c03982f9017b1bc43878e06807f031405e840d00d201cca4780c7014a00fc03940c780d203140398cdd2c7903160348073018a5eb4062806900e606bc052803e818b031c0d88069018a105c1d380a2818b00340d885db221201a405183e3082e47cc00681b10d261a343f1806901460bf436586ed233e034412940439e5a00ce0198ec8807f1c3c015403db08618643a3851a80670b4c014400f805236dc16a8f26801b01a401e84110066003c01b803f071a003201fc413024201cc17c8737014a411c3d482bd058a1bc42ba824d2eca1d6201ec03d001e00fc03995af0aed00fe0078073007a49ec1e587370bfa064a01ec279001e) (ReplayFast.packedGroup 6 0x28c134869f0ca6116c17d84652aa651ec1c9819510290a8617e80a2850318cc110843f0f5908860d08633006e1a3c85d931903f740ac2fa41a18c66139415484550b221a3c2ef80c706ee00ac13e86e280a3127c0374037806e068402840a183f601245af4051806e003411080511ef20284314802b064e33c46778e4d111608ec12b42218142207c01b40a1863a00dc05098471e4d0286110803f02d21e9482387a9014200340da8075073a01bc1cf93d6814300fc006803700a2028434382c50f75050e1ae816e807b0ddc01e411580523c9428182c929363c0a055d49b24f500fe0d0803781560afc01b88f3007e00f62ed873e806f02ac1e5803d022a02ac0148689007a02dc0ce82f905ee095437a89bb006e068c10594c905aa196c7934037815600a405b80370d1200f41508519033a095417c86f513760bdc0a282bf00920c947938f23080e56749b98726807b02ac01b803d02c2093c1408028807b02ac17c803d0a86003a01ec0370a2e02ac0148689058226ec05582f9007a0974190978902850b0615f85910dd2628a15fc0ab30860be2150c0ab049e00a401b816105030c2c11b427784aa0572055c0ab067609dc0558037050202ac1779789061d0a060a289e284ef02ac25c40c78e6600aa055c0ab1ef202ac097802b0542137401f82770c6a1cac68982811a2a031c38642818c6a19cc1608653000e0a1414042a1a93a09de05581aa82575274a4740ab8c5219cc01b984b00de04ac0b080ab0616187415f8181005504ae31485172f1d031e34f85fb030100de00682a1018e003413b82c3060a1344150812b05be0db464b89e30e5600dc386436d8ce602ac160800d2a3a095c1938e4c860b003416f824f01560b0c01f85db07161cfa161c00d05be0b0c13b851f023e095c0ce42c3801a0b7c16182ef058b0c1c0b442c3801a0a84161812b99de04ac64a42c3801a18d415082df293a325cbc789a30e6619bc1618da3006e2782161c00d0256362c01bc23b006d0a861938d60853b060414dc7170e7d03fe07f8f8484ef35b4792812b1b6908661c385a682c7058c33d800c838b0a846bb415d82ba34fc00641a1834205447bc8219029e06840a481c502a20254131c029046f08dc7924219829e06840a481c50052054409081690612086411bc6b91ef908660d0814f02a23c920e2c5d102d241540d541b5836a07144408d60838b0a8414d8d52836b359c759829d1e2906860d08d49029a39aa0d0c14f02a7393414e82971c6a39b4bc48e40829f053c0a98e6a8327065c1e49087068e57720c3c7fd1dc904c66678c890526338a08ac005030103fe35c8f2681a7071426640938126096c6db8153029e3a0a049c2e71b6d023617484ec80db1184037402786da3dfa006c027001a061c0248a27144a0234161806d02290236098804a80db01b4837802680db00340c3806d04260edc0c08049144e1bcc013871d144a0c1412b907d043222ec29385d90b265be436997fd17ba023439d80ad0db209dc17e803e80db009c036938304ad01b60068060804f00340c380270426012451396290589009e162800d030e012451280271176172c94e8a26804f00340c3924506f9003600682c301fe034c0da8027009228940368589058a024c1f996791ffe2214109884324c63ec438b8a1f11761ba4b8f8548804f009c07fc0ff034208dc426884923ae016445d8fe503264b441e487170dfa070c131986925e20fe4b0481df0d3a2094184835b04ea048207fc04901fe28921abc3b72d1500361ab8049144a003407fc05922d622ec34e8d28801b0d5c0248a250bce1bf40e5916b0d3a00342b0961f06f5003608c90b90b7e003407781cb0dfa0d5c0248a2501a6162400285e701fe15e4510845726be17ca1bec0d30786012444b81cf06fa046483b85d9058600142c8838321ce2a9487a43838092225c24e437d80922904513437ba9623ec4037902d1175081e103804916190dc6546804903c90a467ae82911dd50d9e090814b03a10036006976e81cb003407240e7801a039a04ec00d01390d8e006864486c300341de435f801a1f3a1aec00d0c9d0d5e0068798830f00340c34027801a009a1aac00d10410d3e0068e9a868700343c74335801a32a210ec00d04390bde00682f6866700343f84331801a0cca18ec00d0c4d0c560068924816300340584305801a531a05bc00d016d0b4e0068ba285a300342174233801a08ca162c00d18750b0e0068c348577003461942af801a246a155c00d08650a660068afa851f00343a5428d801a3cf2143c00d31410a160068c8284fb0034a72427b801a25ea13cc00d12ed095e006825684e300344894263801a22ca130c00d1275097e00689c684b700342cc4255801a095212cc00d04b1094e00688e684a30034471424d801a2392123c00d18ad09060068c06847b003462a4237801a29aa11ac00d168d08c60068c088447003456d420d801a30aa103c00d173907ee0068c5a83df003456e41ed801a31720f2c00d15b1078e0068ade839b003457041c9801a2cd20d8c00d132d06be0068992835b003461441a9801a2b220d3c00d132906960068b4a834700345a241a1801a286a0cfc00d1511066e0068b4c832b00341e74193801a292a0c8c00d1819062e0068abc830300343b0417d801a2c1a0bbc00d1715)) (q (ReplayFast.packedGroup 6 0x2dc01f80c9291201a4afb800280d300fc06480030baa518201fc0030066205c0538803006700cc03480c9007e18a432a86470c820c5a019c033027e000a01fc033007e03240359488817708e408a406b827a01a60648069001e0324034806b05f101a601f803380661e5c019812b00d20324a4d84f680d3000c01980c900d204ac0a680ba806704ac001803301ae03ac30e838b0ba2053c0a5852d043632e4821414b81ae052c220836f00fa015c0ca80c90cb637320a7c12b0296000c01980eb01ae0e2c30e834b0882015421b40eb806604ac053c5d1014500ce0958003006a03ac10785d1019200cc63f844b014e1cacb1e414b803a1a5a095c0c9033a04ac09ec0b7000504c631a813082570324405411584760d92071c56b1f41032612d80030192055473540c982b2000a055c9ed030101ae2ea8002807f052400140338bb616b401980b5007e02ac06482f903a2068403540c9807e0324001815904b503262ec85db263200cc055803f016a0f2c00187310192055c05a819c819302d41478c3d0a360d0c0ce40ab807e00cc05a85db0b5a1ccc00180ab016f18d430a40aba91e51a40ac806a807f00fc01980b50f7e000c2ea8f788067176c0198803067a176c01988030e66000c0a5814d022900fe3998f80806702ac12d80ab063600fc2ec85db0b9216b40198b49034606947d88689108a21243f791d70996411435f84a700de1a749a18234806702ac18d80e30bb2176c05b8689137602ac18d85d90bb617242be80c9029e1ccc3988179006604f498c8788815702ac2ed85d9007e04ac014414f81363ec43ce8879108a0bdc2d187ef117904ae05b8689015e0bdc0d189bb04165322055c5db0e6604ac674403f8bb600fc00688030646368c01f825a80d7147c17e82ff2b1100fe055814f01560c940fd85db03aa140c090806b007d075619285db29361ec479240e3843e038c3998da702b6370a055c1d50155087e6c981fb8e6603220eac1d5064a16c46c78d89028e090a055c0ab1b1507562d88cdf015700cc12a81eb000500ce2ec803301560754024809b03d9075605582490bb2176c01989bb16c62d246ca8689064a1dc2055c5d90bb600cc4dd85c901562d8c5a485f11092475c34483250d8502ae2ec878d0bb626ec2e4804904161fac0f64033806602ac0ad8db4815717642ed80ab0e660be498c851a8157523c98c82f08067176c39a873101c60c6c01980ab0ad1045e15a8116802f1be401c8011002e0d4c21a911715a257fc57685c5251d061e0c38f2682770da408540dd81ba3b22099c59500dd04c63d0833f05c5045e30281210aa640aca4540ff86ea3adc3a98d5481d3012454040cb9d0a3a1c35c8e4e818f0be403480df029a04840528a7d1cd501a617c8121018e1e9405280690e1d031e033800280d3052427b404f8a5e0124027858106662c4c1fa8b0503023ec4423881b022e031a027c58100922c3c1fb8b6700d2060402780c784260d148b893c90da2442203cc5cb253100de07f8028800f1bfc17a4003806e096c001814f006d000e0018079290204c40018079000e07ec0658dd9024a0034074803680f304c401b80c70d0201e2098c0c7026219cc0fd8003006e0a4c12d82fb0fbe185c0998ee28263001c063800303f60a4c5c39055044103a60ad9650819700dc09d8003018e00dc17e8f7901461772003c037000e048c12d4007806e003400381fb000636640638f79052641546cd40c780061efc00181fb006e031c0d081d1001a049417e87f8818f000c0fd80371b32074417d82931b35001e0ad8d8a8007001c0018131006e031c6d982a101963de42a188311b0224cca3983791b7617746d584bf0db9032e00380c703aa36da063c007019603a431a80c681d300dc7bc825b028e37a2065c1fb006e049400680cb01d23de20eac1330bb9032e065800303aa03bc18c41d5800e18d43b440cb800e1a04136803700f30c6c15382d90faa218c361400783f601e401b80071ef203a40658db681d3056c73640cb801a049417e8de8818f099401580999306060482880c0800f001c03cc62f005600c63078180800f001c0144003806e0bec12d80030502056c3cb40079e0a0b3c6db40039062000c70e803704b6056c6fb4003806e168403c8381072e18d43d68009000e20c412d800303f604c40188dad11c20754140815b03fa0aa4074841a80f30a0401b82fb07ce18d43d68009000e1684142830104b6000c0ad80792f1e031c10f866e80f3096c0ad851700f100c601b82fb0602026431a87ad0046002400385a11062096c091800303f604c41cb83810502056c73980310ef60aa425f80e9019627bc0d942a9850a00dc180978f018e19bc1a2821faa66087a018c301006211bc03ccafd1cd900c68058777006237947a6804d03aa01e204cc0970132376a140d7891ef107ee01b825b1ada00dc0ad8d48826300dc12d8037029e610c09880370f7e06860ad8788826304c40d0828130861a3c0fd4131850204c431984490f5a028a150c25b006d0a060988633006e42ec21d803705f6610c14041318c6600dc0989013089a028c17d82818cb61f7a110ced30596366a09dc14704b504c601b822100561cac140813b05420bec645813110b90a8609d80a2850300dc12d82810b7216fc11084e300561cac01b82a10e5e) (ReplayFast.packedGroup 6 0x64c59e82831f620f0442387c50545001e09e808100f6040c010819707920d1c1c683910c7214b40e18285010e05540ab81f7000e0caca4a8f348207021c081815502ae0cacc258f3482070cac043821d0206012489b8b3d1f62211c5ec85cb0b0a019c7268159135a11e4c55869d08ae14340934305835a15e203cc85500f21b44214829a85eb06fc124810d04890bc626584c70c3e107c9d342eda9fa044413b42df8586044406342d9823e496216ac1af04361502167c01d00b90b2e03795450449048e09192948593048c51b423f824608fa044c12301110b1e091851e84af048c99141678246095a08cc123023100360b3800c82cb05940064213842600320fdc1fb001901f603e800c810f021c00640df81be0032162c30d00190b0e289800c828b0514006415182a200320adc15b0019051e0a3800c82ab05540064141828200320abc157001905660ac800c829b0534006411182220032086c10d0019043e087800c81ab035400640db81b600320a4c149001901ee03d800c84930924006408181020032081c103001904fe09f800c80bb003c02e42c1859e5f4215fc00f08f50ae600783d6856f003c25e40798afa01e2125c24b13c500f6128803c855318443ac40b98b0602e2153c00f057102de04d80b68543003c274429d801e0fba14dc00f0c0d0a4e12894508033003c00c4291801e15b2147c00f06b50a06007853284e7003c300426f801e09ba130c2512375096e007854884b3003c37b4253801e154a128c00f0a7d08fe2378520847711bc226423988de114a119c46f089d01be250806e844b126c03742238a2201ba110c48900dd087e245806e843710ec0374219887e01ba109c51700dd07ee28a806e83d311f403741e7888a01ba0f0c49700dd076e241806e83ab124403741d3892a01ba0e2c48700dd06c6247806e80fb01f4037407f80fe01ba042c08500dd06be2c8806e835b119403741a988c601ba0b7c00b068103a6074816e834f06b40248b38834306a40248a8682ef30fc0bb419d844601245474189867207320b5cd4f02d5058612880491195057e0d780491215053e12680491199052e15b8260827b06240d3413b84a60124467412b83620124487411d801e1b3208ac6f90f45042e15e83fc820b003c0ed40eb801e09ca05fc46727b502de05b820b001e176438e8725017e03ac2b696f50b86035c12a8181109a08cc300827310861bfc7ff81050a3e148cad186b32b2103ae00786d4816f161c05b40d7801e1c7405f80d0816f173c2f7884521020124130800f0e3a14a42b680bf02e20824112818501a205ba00fc04923a608c2002c6fd13da1abc35481cb000a2b0c00792d1084a0d6c5ed801f217204644338c79098902be02480af05ed029e368806b801e176c29f829a80d3003c294405b85fe047202bc0572632011c31d949704321f0a02bc8f50f864c64023863b292e5cbc02b81d300d640542c881390026003c034873f05da032414282652fd6016c053836a80d301a402b81d300d65e2479b8f61052a3bb202bc06b0026015c7b281c51e75015e47a82650c76011ca4b806b0026015c05b873f06ee19346ad40b784ca003c1ea40578026011c98c90150c76525c02b972f053a09f406b80b70301035e007859104ca4104255837f2859032611f80c782c2003205bd319202a11f4816800f008e18eca4b972f04ca16440358057002602dc1bf84ab13da192c6ad406b801e0ba4023806a815b179c37d8578814f0e8c056873b013b09f4b7c4057a6324914023863b292e1baa009c03b0026015c31d9319292e491437540919e9e387202bc0130076015c31b8857001e491400580d080af004c02b92451c8e0b1c0098057012207a40f083948123004c01d8057248a113cb7782850121015e009949f001e002c02b85530a9e391cb5a8527229a122c0f08f9f04fa04ec0c04057a93e015c7bc4091850e042a02bc0130076003c245880508a21764c1285ff017e3f2c407871706aa084c04e8331032200fe0b6895b02e1004e00980c9014e527c007803f06ce015c0a482dd032a38da02bc0a7019200fc007830d05f100fe00980a7293e496c02b8195100d004e06480a70076003c0098451255602fc38e803b08a217f42fc809106ce10640634013850a029c01d848f0902004c2d585d9292e5bbc30186e7007e079c1c9947d07560a1c2bc40138076032400988572dde1b9c14e403f871e48dc1ca403385223b32009c0c9233221bc8e58527091e0a14053800f002601f41b38269007d004e01d801300650326053949f0076003c2a78e472d6a525c2458481019203ac06b410583023a22009c01324b503ae2c882850a4e003c55080eb061a375a075c00f25aa022400983d481af391cb5a80c90dd20a14240848b001e029ca4f87ed298a0f5481681cb0742035c12c8e8281af37340aa8e4481935ad4240848b0076003c2a794971c8e03243978195069e3d5a064c1950b2243d4064834f1eae002c00783d5020a154c395827d1bf10326005800f07aa03248169743075503262da85b70b7232cc66040b7926e5cba053d4c3293e3de2035c63b292e23d414e873880d31c5c0c0403f85660daa019c3770dfe2142007c03f019200cc00182f90baa003a019c069014a000c019870e80d3000c01f80c9024217540af403f8006)))) (q (q (ReplayFast.packedGroup 6 0xbba052c049006a0ccc09684fd039e0f1437980a5054e017a052c0490da21ba4c3c81ec80e3046400b4039801e073c162811900e2352402480350666073c00782c50232097c25880350666073c00782c5023200e4a99800f058a0bf408f80a3058e39aa01ac00f0092029403389b703da073c1168255196e32e406982c504ae06bc06a9049011200d48258d8b0bae030c11e40d5850e39d2069c1cf045a032e12a8016814b073c11682550006352400b80710589025626c8082811f0dcc72640179c9a005c06d82971c81005e00b808f0242352473680952bee032a047ce6d3096023c00b824b01a60cb406a8d49006a036c736807d2c1a1a641968087029a18a432a80f1014a0a140ca40d39a9239b4afb8e4e814b01f40f0860b01a64f52047ce4d1cda352400b82ef2e9e04bc314808f014a19043368341069202e2052c0db065a0294078ce61052a390a052cd49002e036c0a08312811f39b46a4801705de5d3c1bc80b88117595c0034017802e054c6a44017802e036c7084055814a537a00bc0db01e2015400b8caf19620a5465a40559cda612c0f040179cda5d3c14280390c5e005c02a81c301150156736808f00aa022e9ea9494802f39b401c863103a6058c0458f4504d2071c736974f050a175431780db27aa005c08540f5832e06f410040f3a092023a078ce6d2bee39b4ba783c900720a14318816300a6022c047852d038e0784bf540db9cda5e2405340d3806a070c1d5808901a9029e73680a720aa0482053ce6d0c8e0c1c069815d02c6029c0e940d3801e0c241728e6d01a6101406540d39cda0c1c06981b52f02579c04840d38f4e0592068c4c3048102e69c883e7000d029e10a82f8812332e465b8aa08103003c16e82ff058e45ac0c082a0809f01b40fd822480871a9c89c402f8732141a013c3ab0609001e013800705ae0872013c027043a0724003809b039e095473540278392009c10e9169000d009e10e81c9000e026c0bb83bf01de041c42287ef0b9e16240af802f004e02e402780f501e603c4093806d0446143c0d384a50102030c0bd818305e1009e01781c9042607ec0d38127043a1bf401389ed0d3a4be2017c16b008608740e48007013605dc083884323ea3ffc1b19201024e088c0174043800e08740e4809b02ee48740b581071086084c0fd82bb0e8a009e10e8007087a041a006c2d9023e566a003c21d0342001c006816700860182006c0270662024404d81c905b2010c0b5800d000604f437983b720fa0a9c3e486e501a1009e04d81c9000e003401387c906520f0467a409181360724021816b024e533c42491d70cc5010e0038043012205da027c69d0d6a013a048c71722d65a1434e804f89fe049a021c743000e026ca7e812700861a744a5400d801a1f24027813d08da164c00794f301a10036027809b0392161c7d88847103600340b586f32fe501e603f8468801b172c027809b001a0722027c00702ee013c03c8059009d01ee053885480f31f242e586fd0e2e41ccb428126809f05ac379804f07922324198404f800e059c2c381c3027a2acc19891370f923ec442787fb00f604cc03f820102f2065c03c81a70102013c204408183920d8c9d84079801e13cc03c407b8f923ec44238bd91036001c99488690da2069c0c082510e7100bec3881a6805301b40fd850c804f164c5e540258bb24534375811709d500362c394bf22d5001e0068249000e000c1628027004a00ac0e48177043a04f41e4833503f20cc40c087e508ea0f4a013c00d0492001c00182c5043a04f4024802b004a0ec419a81f903020cac23a8cf5167900960e181df04ba508c0da400d801a05dc0869532801b00340138060801b001c10e8d4900060b14095815f034e037c0ae82df001a362c077812704260094a58858508b2210c27c91f51fde4ab40dc81bb095e430a013c4bf000e352400182c51c9a009c09386b5022239c40ae8dd10d72036c02680292efe083c7244027843a17342f888452102210c7268007094e0cac11681c906c64d6411380ef016a0572003c067010e001c198821d0b0a009c0d39565108e206c5ec986c804f009c043806705860874093802f2961009e03d8049004e001c198808700ce08740408ab303e2024409398ab107a197459e887b00590246259800f01be0a4a040c081029207d40f580912ba65a6a03dc027010e019c0e4807b027e087408185852dbe5b3a03dc027000e0cc40e4813d00f6087455981f1010e16140bb84bf2d9e211c40d87e5036600b66fa9164804f08740d380070662009c1d980d31cd602040aa81f503d6202404881310f8600b2069c1491cd5009e0438585034e17342f788452102072404d836321da069c0038331010e07240c783d30b26026c0bb85850b9a17bc423881b0102009c06995d302261b442a2831f03324df40f88e60822759bc19840d38b2632b40aa81eb05f227d42a240278b0a020c3e186371d82009c98b4007810e020403380070392034c09f8157043a1614b67884717b2040c0d3924507a608cc08941038b0a62ac09384b323fe1422069c0070392021c033821d0b0a5b3c4238bd9226e0f4c0698103058662ac1064103834e20142158e6881a70bcc043407b80f602040df810d01a5001e024807b0102019c09e821d0792040c0108347032e0e341368007226e) (q (ReplayFast.packedGroup 6 0x1a841dd82b51ef218ac333876900d208dc7af40778cce612c10d406989d6065200dc1191cd5004600a801b001e034c368835500220b843e182a107761c1443d91d70bb60944ad980cf09660ee44fa863905b6002c0c0836900d2084c047808480d3407c34e89ec80230054008835501a61b4403483bb00ee1ca4382887b23ae407c34e835e80ef00541aa83bb065a034c368801b04a2003c382887b23ae407c34e80810446024cc2580768103098438c85bd01a6006c128800f010214f447982dd1e5901a6128800f00d10046128800f002201a606f80688023034c008801506aa07741d886d12ed20604382887b23ae375480f40938bb6094411f80cd270d023e047815d056a0da429b408f802a21f4872858b049217cc0d283332c960092042c0150b16176c12883610e0a21cc43d887d23ea19748eb90e501ee1164239842911e613c41508d2f094a170c0c0869d255a03bc0848276804f04cc2c9823880470464047401b802a176c12880a3003600fc0678023001e09fcba687c329f2037c1738355002a3c9c19481a5107a2d2200dc01b0146176c128800f2c3a1f0c35084f109660352011c5270046157c2b185652f1a0054011859301a60d541b086df01460bac7a8402381461a8c12885db010a009a00dc0a30bb6006c0d7821b05aa57f4c51401b8036030c00a82130146094400784bf0da2009c01180e1008e093c333831b06aa59bc43d809323ae407c3618661058220047874027ab66028a00dc0a304a209849e987388023176c12880d30022009c139801b05aa02d4069802704e6336c00882230d96020613085b704b2094408d826f0bb6003c37693e30c565244a7c8fed00ef0b7420a40278022088c10980d304a2009c0d781c51ff201dc04e808105f1027600780d30d96004401381af1ff201dc2b981330abe157439482130bb60384269809f023203b2013c0d30e520044109800f013a01dc056802701e225741588cda815b0944056809d05f201dc00882230102084a056c0d300221b2c10d80b6813f171c9628efc813b004406985db04a2027404f84f104363fe204fc09d013e034c31c80110d96176c00584b5096e0d040d481811ff202b4a1c83aa813f176c12885bb027213c204ec0d30e52004400784d3004e02747fc402781c2036400585bf0b7205d42798287004d004606985db04a200442e1817520120f8c03b80cf2b65004600880d304a2003c06d85bd0e3a1c6c394900902e6027c46080df047e12ec2d78f86813f005406d871d06aa034c804817300121c6c3948011001618dc11c809f09d60d840ca8f6481b7098406980f904c2034c13e941927c63fe42d78d1301b503c62f481671971004606986cb002203c437680f9801612740c040f781423eb40ce40f181a60044394855f0aba18e403b80db02ea0f8c80440db84a2003c4ae988f05f2035611f82c480231b2c128800f04e64024008800901b618aca488639118201dc06f82dd082a0c2406a40db84c2094400786ed07ba14e446080df023239d206ac12329b9034e12880d18e72030e0358180816f18dc37640b59ff201da042d4390946074201cc085007102be79d8cf9273a39e2037c44300dd026e16e82e7014501e6184818680d30b1417c4049858a005a01cc07f004100961588006803f06fc0998c8d10ce021403c40158092007c012819111120052012c049003e097c01c807b0049007e01c8717001e007c00c961b056209ac14885c300d20d341478bdb07b619fc2124069803e00e400a8fb1108a3f8c8f1800f056250a400c826b2c36026c38b85d30a5e01240b886fd0eae57441189073058a04743978e17051d007e00a8fb1108a3f8c840809b00720094024800700d2383403d801f02e101ee8b586b10dfa070c38b800f07924b4415b986925e60eb413a822a803f00e4007916b0d3a1c5cb4280151f62211484080071c1a210c7f1804901360d8c42491d704f609e400f80fb01ee1aec07c807b031a05fc3b680af1172532a057d1f50a4a10c499c91390d061c4c22f883880f700547d888451fc615f42e9804900f614d4068879c80d300542be80250ba6002c1e481d8807f16b49824039807200940e183c90302077c44a4039820200542c085d30092026c7d88845108e3f8c40d91e302e205b443886f3006b001c9bf8104804b00542e980350092078c0a18fb104162114840800f004a062443880070a52474c0c54025806a012400a81e31f6221147f1802523c6062a012c717001e00d40248143002a078c7d8884323ea082c09d824d02c21494034800722d64b44b42805d0d3a1ac4448828f033a0794b4680fb0c364ce489c82c501ee03e4389871508be042c38f80b5277d005600a8049006a078c0a181ef016e001c4ad81cd049a176438b884d1092475c978849d02510056024802503da016400a402d8502001a012c0250072001a012c02d007e06dc922800b0422003c42688452102173c8719871058a05e4012403f809206cc057895b00b2091a016c09b009212fc0d980b7248a001c02c803f016e001c42688471036211484085cf21c605e401640a588ae014201ac00f039e00d404d8255002e388c1624039816e06da01ac0a5006a0ccc02483c5039e0a6401c828104be45ac0e586fd00be16c415c8191032a581c0c283a9061238547a8903f19d6) (ReplayFast.packedGroup 6 0x3c0118551006e002447980390c7a00ee373800a807318ac12d4037806e003c00480230aa21d24000925902cd00de011862f1cd9008e0078009003a0944005829b05421d2486382850dc20aa4060818080070b3c0054001800200e473640018076000c011800902a2056c0a281570072084c25f8f271ade36dc6f48f7308e2000404b804d0ef240443c08037049e3c14340904f01fa0ab43358772806f0b8c01b8309052e3b9201dc02302b6055c01c81aa8007008c0ab80028073008cc258212802b00540464033801e0b12011c00f04a2037c162802309d9009e32186548047005417c40138012008c01382fd006600e401d8015002500e60048038802727b437d80a30caa004c0f94033830200247c0402780460b140048011002a002401182c50076009c0208e6b023207d401940418bd218b40ea94b5292a095c29381bf2f85009e01d83190012010401d802700460b1413482b30022123421184b107d602ea020c03b001200540f9403b80123de4316800920a63de201cc62d1ef1009e01182c500120054020803b004e0c0417d81d11ada41546f781251b81009e013862d0076195432180ab0055009e0048015007607ca011c009002a00e4011803b004e5372011c039008e0a2437f80091f36008c32881a904a2020a023c0150072011c6e694dd0012008c08b805500b60bbc18b80530229016e01c80091f360b941884055868205bc09797c7079204da023c0090046005408b826706821be400a80090072008c08b826706823e6c7cf853f06ee1cbc00986cf072e03fa022c52d0a5600841a0828b013208a201cc0090046612c829801503aa05a2013c04100760bbc18380c8804718cc3168f9a802f427c0034009804e0024110821f002a008c00b81672909009e00a80170012088410f802329ba04d4023803905fe011401382c6808f0bf408f82c7008b136426d81d080730024110821f002a008c00b813503d20c647e082690566009c16382190042108c0324027a9fa0602011c017001207a400a8267004e0c0418182fb0072011408c88410b86143c011404583d2090c25885c30432143c1634039802a00240e2821f03d2088400b8167008a353414f8038808b059c71c40398122398a013c0150012087c11081aa8047028c16340178046002410f8221002e0054a424023858a005c00a80a6802f00540a8815b05f2002400b863305de094c0978221043e06041b494dd061202aa00bc009043e00aa004c0151d96005c0a8815b09920bbc158815102b60be40138045001218cc11d812f028a055ca7685d900465ddc07580bf0b8244fc01c40238e5e06048a682ec802f3b2c00a816700b6008c01382330472005c26d860300aa0742011c0471d96059c00a80410592136426784c903a20bf411f94fd017e195c0c0802280b7016c22482c880b70b2401380171d96059c00a84db03a209a402ac2fd00a9011e7658119002a00ec0f581f5004e005c0238637307e074417e803b002a3b2c08c81eb03ea011c31b8027307e074400b87e902ce015602d823e808f33dc1ca80d28073034c06280dc802f00542648016804f18cc04a40239b9237c40928d76803f02dc03b401785f204840208054802b1f0c02b8017003e009c12a810d0c76011c0338239002e009c07380150a7201aa00ac63b008e019c11c8017004e039c07280230df60054a4a8f508047005c0138255003e037c01184b70179008e0238139002e0a1403380f30c7608e4072802704aa007c06f8265084612a401c80bb00c6008c174815b1105008e0118d5a8073011c00b802700720952033c017004e039c02380672e6201aa033c01f002e009c12a82c5021a084c10d80df008e099406394b500fa02ec01c84b70166261c03c8f9a807309942464027803e0122011c13927d1007e00b801f05b6046400a80b906f2397200fc017004e007c011402785ce01c200fc01704ae0a1409c81b1008e0224824821b27b2019c13686ef00e2005418d80a8802f18ec132802700ea087c03f801703d657fc0cb803909e612dc149401784ca009c03a807f010e007c17384f310ce005a00fc26500ea007c03740a9854a1f1c384406f8bb6009c03a8087043e059c037801705d21d0439f401782ce005a037c02700ea021c2ed832d043e445c01c84b709de0ba4792402780de170403a863b008e009c13280a9070e57f403981fd040607040df84f302ce084c14940a9818600aa037c63b008e009c13280a901be0b9c26d80ed00e601bc27940a980ea176c31d8047004e04e407680a90382080cafe825a81db5cc412d40a9850a09940398021096e171c054821701da059c43640ed8426031c174888280eb18ec0239245047100e631d8047004e03d401c406f838218ec0238027050a04e403a81ad00dd00e631d8047004e099401081c101da00e411c80e522e503b60ff95ff040901d619680751ac10396b9895ff21ed036e0998254802b005407240d5802a0d82069c01506a9033e00a875e819b005416840b7802a0aaa05ac01504e1000600a8000815b005411a409f802a2d8a04ec0151525026e00a81a4812700540d1408f802a067a042c0150335020600a8b6680ef00540be401182ce39aa005c01104a2002c034829d052600fc03b80111ef101a6007809a80170944068801506aa0044128800f0016))) (q (q (ReplayFast.packedGroup 6 0xcc0bc86d101a60f240108390801300040028333000604cc04380030076081c00a85f1108621148fa87ef00120b4c007801b002a0b140128043001603bc014869d0115002e0078057004a009c187869d2f12029401840098036013a002c0030081000601c80370002004c01b83332962211c00280110f1900160078005001252c44238bd9002a000c00f80350da200344d6952300161a743408457007e143c0a38f22800300dc19994b1108e000c008878d008e081c00281452962211c5ec881b002a00344d6952300161a7434084570002143a01bc003007600dc01c8333029601ec01e40378006021c069802b0302016401b403d85a60074103403b83f6001201bc037002a17c4423881b00724d2c3c6403980060bd201bc00305ea0cca00bc03d002e00dc050803b0102033c01c800d245d00de007804b0e2e533c42491d721a200da00bc00f000608b400b403da30a003c025803d0101009e00780448003009c000403b80760002025c04b0001002eb29800a809f1f84000404da5f2002a024d2910015011e908800a80871824005403da1ae000201cd5cd000100deaad8000806b267c0054033ab32002a018d139001500bea928000805350140054023a65e002a00fc42b0015006e253800a802b1734005400d86560002002c001003600340198004802317642c9924503ae034a006c00d006600041958f36801b044401486b503010016c25800106563cd2001c01b0003002c0018001010a001403b9829039653f4122800d0d3a52bc056400580020214001822d001e1c5cb42804900ca0042001c09b001600540028001010a095408c80032ef21a74948801e8007002c077810f000602b200ac00b0136001400080850e2e01645da92112d0a02b2002c00b0002021405a809b2cca211c40d80150266036c0d7916b011e2ed434e92e301a6001405692f91161005604d8001010a1c5c37e85e7002a4bc40e5869d0032007ea7e80ac8033002cb32884323ea350c89c80ef08ae038c2bc40158016026c00080850e2e02d40b3825500b22ed400a80ad25e201ec34e80d325f25b6a00ac1c3010e179c03681fb009e4814b2d806303ce16ec017400d8016026c2e692248003002c3a180150e22026c2e6800100ee007c026882e8003003404781bf002a026c00e80ad000201b409985e5016a596c16c85b10b7e171425d8579051e0a1c39e40018016005404d801d015a1734006808f223e21248eb802300ee619408f8249003200049fd40238016005404d85cd2f52447a00ec00b0b9a129ca8c40158016026cb32884710361d0c3798587006900360058015039e046404d82550b125114421884723ea42ac5ec801d004600dc388988d015a017c00685c303f64c043564023801603bc08784fb01590076005809b0b1251144238bd908ae210c8fa8043015a1ab403640198136002c2e687430d7629ec0c08960802b002c00a8077039e1d0c04d85cd0b1251144388e6b10863ffc00e8031003208240779682803300c400c85b10b86008c05f8181008d0076032800f002f0b140654015b0ca005c3888743019a02b4005953301de13ec41398848027019c735400b803a004c005801505ea00f200ac00b00b6014c0e78039002a0f0c0868fc100be16c415c80d325c601448c181af093a50aa01cc05b07861c2a005c05b0072002c9268039001655e400a808b0d3a587c7d6403980a6002c01e805d00a201547d88847103601a400a803900f611dc069403980720d5c06940699f62210c007801b2a06224caba869d01de0b14022405d80a6001c02c9245002a58a40694041837e0924020401b865e006c1e094cf1092475c423881b0b0e1dc436087090e0a1a0434e86ef0da202ac39c4027ac0a00fa00dc0270dfa27b435a8065003600ee18a916b00f6016434e80d323ee027a013c027065e1ee40404027804e00b4199816700220194b428081030259c2009c05b002600f401d8053059a01ec069403b802a5cdc00a8053001e001c028805d108e206ca9c804b01a600ec005400180020b22033c00129d9019600082c680c7000416540578002015a02ec001045d016e00080b080ab0004baf405380020aba028c001137500f60008370803b0004049401580020a32009c01300020b1c0e780b10232003cc3282f7249a012c35a808a8027073c00d400b80020bda001c4d72a3500061288001000601a414e800f002a074417f8012800700047bc801d0016000c320803d20a2109201ec2510bb60074000873f066e00f2001c00104a2098a000c00300d2000200fc3d1003d001e06b8006809b0f441b14047857e001a022c5e3000d006600c800680834414003403ba706001a01cd1cd000d00de8cf800680630a4400340278e3a001a011c351000d00861a280068003008c010984b0046008400582850002003c001807109c20af407084df01b204cc0ed80d120a200ec81380270c8e00c4b988229008a1ca421085788063008c010800309c20af4068803b0002003c0388133065a002c142807309e6070401880ae8043002c000832d06b2003c001807109c20af407080d9001212fc80c8f331e7204cc028861f035a1f040108ead0cea01cc3a681668047000c27082bd0002008c19695f703023cea011c05d0015000e01180030301008e0078037004615441ef8384806f) (ReplayFast.packedGroup 2 0x27400a801701d2000c002803b033a00b400e81890be2211c40d810d0bd2053c0e5925922d61bf42d8869d0572006402680d3035e03548ab841a800b000404e801701d200140c4916b0d3a0124a7e819c800b000404e94b1108642ac00b80e9005e00b2000c01700020014199814b0012001c3c68023006a)) (q (ReplayFast.packedGroup 1 0x604001802b1f02055c0304001800600041e2858f0e2e0034978869d0d822184435886523ea4394408881b0be61c242aa86ad006200ec05040018002) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44720 : (runProg 6 (evenMask 217) (s44720,get4 s44720 0) p44720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h30 h40 h56 h60 h64 h78 h84 h87 h91 h94 h95 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s44720 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z614,Z4736,Z614,Z614⟩,⟨Z1625,(R Z5603 u112 112),Z1625,Z1625⟩,⟨(R u113 Z2509 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z178,Z3866,Z178,Z178⟩,⟨Z934,(R Z4904 u78 78),Z934,Z934⟩,⟨Z1867,Z5982,Z1867,Z1867⟩,⟨Z2734,(R (R Z7382 u16 16) u64 64),Z2734,Z2734⟩⟩,⟨⟨Z328,(R Z4124 u78 78),Z328,Z328⟩,⟨(R u87 Z1180 87),(R Z5058 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2032,(R (R Z6536 u30 30) u94 94),Z2032,Z2032⟩,⟨(R u60 Z3056 60),(R (R Z7598 u30 30) u94 94),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z469,Z4440,Z469,Z469⟩,⟨Z1342,Z5239,Z1342,Z1342⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6908 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3382,(R (R (R (R Z7786 u30 30) u40 40) u64 64) u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4761 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5638 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7261 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3983,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1006 20),Z4929,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1888,(R Z6170 u16 16),Z1888,Z1888⟩,⟨(R u56 Z2790 56),Z7413,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z348,(R Z4166 u78 78),Z348,Z348⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z5096 u78 78),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R (R Z2100 u112 112) u120 120),(R (R Z6596 u30 30) u94 94),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R u109 Z3145 109),(R (R (R Z7652 u30 30) u94 94) u95 95),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z501,Z4530,Z501,Z501⟩,⟨(R u91 Z1400 91),(R Z5272 u112 112),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2309 45),(R Z6970 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3439,(R (R Z7841 u40 40) u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z773 u95 95),Z4803,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1771,(R Z5733 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2602 113),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z261,(R Z4030 u112 112),Z261,Z261⟩,⟨Z1093,Z4984,Z1093,Z1093⟩,⟨Z1950,(R (R Z6272 u16 16) u40 40),Z1950,Z1950⟩,⟨(R (R u56 (R (R Z2865 u40 40) u52 52) 56) u64 64),(R (R (R Z7455 u30 30) u40 40) u94 94),(R (R u56 (R (R Z2865 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2865 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨Z386,Z4221,Z386,Z386⟩,⟨(R Z1278 u27 27),(R Z5147 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2203,(R (R Z6739 u30 30) u94 94),Z2203,Z2203⟩,⟨(R u126 (R Z3210 u94 94) 126),(R (R (R Z7697 u30 30) u94 94) u95 95),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4567,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5435,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2325 109),(R (R Z7022 u40 40) u52 52),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4858,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1815 107),(R Z5782 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2682 49),(R (R Z7356 u16 16) u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,Z4080,Z292,Z292⟩,⟨Z1127,Z5020,Z1127,Z1127⟩,⟨Z1985,Z6364,Z1985,Z1985⟩,⟨(R u126 Z2979 126),(R Z7526 u52 52),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z402,Z4346,Z402,Z402⟩,⟨Z1315,(R Z5177 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2228 107),(R (R Z6820 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R Z7758 u40 40) u64 64),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z593,Z4645,Z593,Z593⟩,⟨Z1492,(R Z5476 u112 112),Z1492,Z1492⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7113 u52 52),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z618,Z4743,Z618,Z618⟩,⟨(R (R Z1650 u16 16) u64 64),Z5610,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7218 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3881,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z4911 u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1875,(R (R Z5994 u30 30) u94 94),Z1875,Z1875⟩,⟨(R u56 Z2750 56),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4140 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1187 87),(R Z5064 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2044,(R (R (R Z6570 u30 30) u94 94) u95 95),Z2044,Z2044⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R Z7603 u30 30) u94 94),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z475,(R Z4452 u112 112),Z475,Z475⟩,⟨Z1349,Z5246,Z1349,Z1349⟩,⟨(R u43 Z2249 43),(R Z6920 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3393,(R (R Z7791 u30 30) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z696 u30 30),Z4769,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1731,Z5709,Z1731,Z1731⟩,⟨(R u113 Z2549 113),(R (R Z7282 u40 40) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4000,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1063 u23 23),Z4936,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u45 Z1898 45),(R Z6204 u95 95),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2827,(R Z7426 u95 95),Z2827,Z2827⟩⟩,⟨⟨Z359,(R Z4185 u78 78),Z359,Z359⟩,⟨(R u20 Z1218 20),(R Z5117 u78 78),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6624 u95 95),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z3185 126),(R (R Z7656 u30 30) u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R Z508 u78 78),Z4549,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u91 Z1409 91) u95 95),Z5284,(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u109 Z2313 109),(R Z6981 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3455,(R (R Z7847 u52 52) u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨Z808,Z4827,Z808,Z808⟩,⟨Z1775,Z5753,Z1775,Z1775⟩,⟨(R u113 Z2613 113),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z268,Z4048,Z268,Z268⟩,⟨Z1099,Z5002,Z1099,Z1099⟩,⟨(R Z1966 u40 40),Z6296,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2924 113),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z390,Z4231,Z390,Z390⟩,⟨(R u91 Z1284 91),(R Z5151 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u43 Z2212 43),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3234 u64 64),Z7728,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4571 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1442 91),Z5442,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2329,(R (R Z7030 u52 52) u64 64),Z2329,Z2329⟩,Z3517⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3830,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4862,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),(R Z5810 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2694 49),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4084,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1134,(R Z5024 u112 112),Z1134,Z1134⟩,⟨Z1990,(R (R Z6416 u30 30) u94 94),Z1990,Z1990⟩,⟨(R u126 Z2991 126),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z406,(R Z4351 u112 112),Z406,Z406⟩,⟨Z1322,Z5209,Z1322,Z1322⟩,⟨(R u107 Z2233 107),(R Z6843 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3322,(R (R (R (R Z7771 u30 30) u52 52) u94 94) u95 95),Z3322,Z3322⟩⟩,⟨⟨Z599,(R Z4656 u112 112),Z599,Z599⟩,⟨(R (R Z1514 u94 94) u95 95),Z5487,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7140 u30 30) u52 52) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u45 Z628 45),Z4750,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1670,(R Z5620 u112 112),Z1670,Z1670⟩,⟨(R u113 Z2517 113),(R (R Z7239 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3885,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z991 20),(R Z4915 u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1879,(R Z6012 u52 52),Z1879,Z1879⟩,⟨Z2770,(R (R (R Z7391 u16 16) u52 52) u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u87 Z336 87),(R Z4148 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1196 87) u95 95),(R (R Z5068 u78 78) u112 112),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2076,(R (R (R Z6580 u30 30) u40 40) u94 94),Z2076,Z2076⟩,⟨(R u45 Z3121 45),(R Z7625 u52 52),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z480,Z4468,Z480,Z480⟩,⟨(R Z1356 u94 94),Z5261,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2270 107),(R (R Z6927 u16 16) u52 52),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3412,(R (R (R Z7796 u30 30) u64 64) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z746 u16 16),Z4775,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1748,Z5716,Z1748,Z1748⟩,⟨(R u113 Z2553 113),(R Z7295 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4008,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1070 87),Z4957,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1913,(R Z6246 u16 16),Z1913,Z1913⟩,⟨(R u87 Z2831 87),(R (R Z7435 u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4196,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u87 Z1229 87),(R (R Z5122 u78 78) u112 112),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2175,(R Z6658 u40 40),Z2175,Z2175⟩,⟨(R u126 Z3196 126),(R (R Z7666 u64 64) u95 95),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z512,Z4554,Z512,Z512⟩,⟨Z1413,Z5292,Z1413,Z1413⟩,⟨(R u109 Z2317 109),(R (R (R Z7001 u30 30) u94 94) u95 95),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z824 u78 78),(R Z4833 u112 112),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1780,Z5760,Z1780,Z1780⟩,⟨Z2626,(R (R Z7338 u16 16) u52 52),Z2626,Z2626⟩⟩,⟨⟨Z272,(R Z4052 u78 78),Z272,Z272⟩,⟨Z1107,Z5006,Z1107,Z1107⟩,⟨Z1972,(R (R Z6316 u30 30) u94 94),Z1972,Z1972⟩,⟨Z2946,(R (R Z7482 u52 52) u64 64),Z2946,Z2946⟩⟩,⟨⟨Z394,Z4250,Z394,Z394⟩,⟨(R u91 Z1293 91),(R Z5159 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2218 43),(R (R Z6778 u16 16) u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3238,(R (R (R Z7736 u30 30) u52 52) u94 94),Z3238,Z3238⟩⟩,⟨⟨Z567,Z4596,Z567,Z567⟩,⟨Z1466,Z5463,Z1466,Z1466⟩,⟨(R u45 Z2334 45),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3854,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z908,(R Z4871 u112 112),Z908,Z908⟩,⟨Z1841,(R Z5831 u112 112),Z1841,Z1841⟩,⟨(R u113 Z2713 113),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z302,Z4098,Z302,Z302⟩,⟨(R Z1143 u94 94),(R Z5031 u112 112),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1994,(R (R Z6460 u30 30) u94 94),Z1994,Z1994⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7568,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4426,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1329 u30 30),Z5214,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u107 Z2237 107),(R (R Z6852 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3328,(R (R (R Z7776 u30 30) u40 40) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z605,Z4689,Z605,Z605⟩,⟨(R Z1518 u95 95),(R Z5494 u112 112),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7166 u52 52) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3670,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u109 Z660 109),(R Z4757 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1674 u94 94) u95 95),Z5631,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u113 Z2521 113),Z7253,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3979 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z997 20),Z4924,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1884,(R Z6078 u40 40),Z1884,Z1884⟩,⟨(R u126 Z2780 126),(R (R Z7402 u30 30) u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4156 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u87 Z1200 87) u95 95),(R Z5092 u78 78),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R (R Z2096 u112 112) u120 120),(R (R Z6586 u30 30) u94 94),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7646 u40 40),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z489,Z4516,Z489,Z489⟩,⟨(R u91 Z1389 91),Z5268,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u45 Z2299 45),(R (R Z6937 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3433,(R (R Z7826 u52 52) u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z751,(R Z4779 u112 112),Z751,Z751⟩,⟨Z1756,Z5726,Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R (R Z7302 u16 16) u52 52),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z255,Z4024,Z255,Z255⟩,⟨Z1077,Z4965,Z1077,Z1077⟩,⟨(R u109 Z1930 109),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2844 56),Z7449,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z381,Z4212,Z381,Z381⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5140 u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2195,(R Z6705 u64 64),Z2195,Z2195⟩,⟨(R u126 (R Z3206 u94 94) 126),(R Z7678 u52 52),(R u126 (R Z3206 u94 94) 126),(R u126 (R Z3206 u94 94) 126)⟩⟩,⟨⟨(R u43 Z525 43),Z4560,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u20 Z1427 20),(R Z5306 u112 112),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2321 109),(R (R Z7005 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z828 u112 112),Z4851,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u43 Z1789 43),Z5768,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (R Z7344 u16 16) u30 30) u94 94),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z283,Z4072,Z283,Z283⟩,⟨(R Z1117 u30 30),Z5013,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1981,Z6334,Z1981,Z1981⟩,⟨(R u60 Z2961 60),(R Z7507 u52 52),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z398,Z4320,Z398,Z398⟩,⟨Z1307,(R (R Z5167 u78 78) u112 112),Z1307,Z1307⟩,⟨(R u43 Z2224 43),(R (R Z6797 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3261 u95 95),(R Z7748 u40 40),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R Z587 u16 16),Z4624,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1488 u30 30),Z5467,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7073 u30 30) u94 94),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3560⟩⟩,⟨⟨⟨Z163,Z3861,Z163,Z163⟩,⟨(R Z930 u84 84),(R Z4884 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1862 u40 40) u52 52),(R Z5856 u112 112),(R (R Z1862 u40 40) u52 52),(R (R Z1862 u40 40) u52 52)⟩,⟨(R u113 Z2720 113),(R (R (R Z7372 u16 16) u52 52) u95 95),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z318,Z4117,Z318,Z318⟩,⟨(R Z1147 u94 94),Z5041,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2018 u40 40),(R Z6490 u64 64),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z7586,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z459,Z4430,Z459,Z459⟩,⟨Z1335,Z5221,Z1335,Z1335⟩,⟨(R u107 Z2241 107),(R Z6885 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3372,(R (R (R (R Z7782 u30 30) u40 40) u52 52) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z610,(R Z4706 u112 112),Z610,Z610⟩,⟨Z1588,Z5599,Z1588,Z1588⟩,⟨(R u49 Z2505 49),(R (R Z7180 u16 16) u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z615,Z4738,Z615,Z615⟩,⟨Z1630,Z5607,Z1630,Z1630⟩,⟨(R u113 Z2510 113),(R (R Z7193 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z180,Z3868,Z180,Z180⟩,⟨Z936,(R Z4906 u78 78),Z936,Z936⟩,⟨Z1869,Z5984,Z1869,Z1869⟩,⟨(R u56 Z2737 56),(R (R (R Z7383 u16 16) u40 40) u52 52),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4130 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1181 87),(R Z5060 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2038,(R Z6540 u95 95),Z2038,Z2038⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R (R Z7599 u30 30) u40 40) u94 94),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z470,Z4444,Z470,Z470⟩,⟨Z1343,Z5240,Z1343,Z1343⟩,⟨(R u43 Z2246 43),(R Z6911 u40 40),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3384,(R (R (R Z7787 u30 30) u52 52) u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3682,Z35,Z35⟩,⟨(R Z693 u16 16),(R Z4762 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5642,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7262 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3984,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u20 Z1013 20) u52 52),Z4930,(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨Z1889,Z6186,Z1889,Z1889⟩,⟨(R u56 Z2792 56),(R (R Z7414 u30 30) u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z353,(R Z4168 u78 78),Z353,Z353⟩,⟨Z1215,(R (R Z5097 u78 78) u112 112),Z1215,Z1215⟩,⟨(R (R Z2101 u112 112) u120 120),(R (R (R Z6598 u30 30) u64 64) u94 94),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R u109 Z3147 109),(R (R Z7653 u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z505,Z4532,Z505,Z505⟩,⟨(R u91 Z1401 91),Z5276,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2310 45),(R (R Z6973 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3451,(R (R Z7842 u40 40) u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z774 u95 95),Z4807,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1772,(R Z5738 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2603 113),(R (R Z7314 u16 16) u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z262,(R Z4031 u112 112),Z262,Z262⟩,⟨Z1095,Z4985,Z1095,Z1095⟩,⟨Z1962,(R (R Z6274 u16 16) u52 52),Z1962,Z1962⟩,⟨(R (R u56 (R (R Z2866 u40 40) u52 52) 56) u64 64),(R (R (R Z7456 u30 30) u52 52) u94 94),(R (R u56 (R (R Z2866 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2866 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨Z387,Z4228,Z387,Z387⟩,⟨Z1279,(R Z5148 u78 78),Z1279,Z1279⟩,⟨Z2204,(R Z6764 u16 16),Z2204,Z2204⟩,⟨Z3211,(R (R Z7701 u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4568,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u60 Z1432 60),Z5436,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2326 109),(R Z7023 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4859,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),Z5795,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2687 49),(R (R Z7357 u16 16) u52 52),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4081,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,Z5021,Z1128,Z1128⟩,⟨Z1986,(R (R Z6366 u30 30) u94 94),Z1986,Z1986⟩,⟨Z2982,(R (R (R Z7533 u30 30) u40 40) u94 94),Z2982,Z2982⟩⟩,⟨⟨Z403,Z4348,Z403,Z403⟩,⟨Z1316,(R (R Z5178 u78 78) u112 112),Z1316,Z1316⟩,⟨(R u107 Z2229 107),(R Z6824 u52 52),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3317,(R Z7760 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z594,Z4647,Z594,Z594⟩,⟨Z1509,Z5480,Z1509,Z1509⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7115,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 Z622 45),Z4744,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5611,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),Z7225,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z189,Z3882,Z189,Z189⟩,⟨(R u87 Z981 87),(R Z4912 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1876,(R (R Z5996 u30 30) u94 94),Z1876,Z1876⟩,⟨(R Z2759 u62 62),(R (R Z7388 u16 16) u52 52),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z333,(R Z4145 u78 78),Z333,Z333⟩,⟨(R u87 Z1190 87),(R Z5065 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2046,(R (R Z6574 u30 30) u94 94),Z2046,Z2046⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R (R Z7604 u30 30) u64 64) u94 94),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨Z476,Z4465,Z476,Z476⟩,⟨Z1353,Z5258,Z1353,Z1353⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3394,(R (R Z7792 u30 30) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4771,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1742,Z5710,Z1742,Z1742⟩,⟨(R u113 Z2550 113),(R (R Z7286 u52 52) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4005,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1064 u23 23),Z4953,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u45 Z1899 45),(R Z6234 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u87 Z2828 87),(R Z7428 u40 40),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z365,(R Z4186 u78 78),Z365,Z365⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z5119 u78 78),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6630 u40 40),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z3186 126),(R (R Z7658 u30 30) u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z509,Z4551,Z509,Z509⟩,⟨(R u91 Z1410 91),Z5286,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2314 109),(R (R Z6983 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3456⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z809,Z4828,Z809,Z809⟩,⟨Z1777,Z5754,Z1777,Z1777⟩,⟨(R u113 Z2614 113),(R Z7333 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z269,(R Z4049 u78 78),Z269,Z269⟩,⟨Z1101,Z5003,Z1101,Z1101⟩,⟨(R Z1967 u40 40),Z6304,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2928 113),(R (R Z7467 u64 64) u95 95),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z391,Z4232,Z391,Z391⟩,⟨Z1286,(R (R Z5152 u78 78) u112 112),Z1286,Z1286⟩,⟨(R u43 Z2213 43),(R (R Z6773 u16 16) u40 40),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3235 u64 64),(R (R (R Z7733 u30 30) u94 94) u95 95),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4572 u112 112),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 Z1445 91),Z5454,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2330 45),(R Z7036 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3519⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3831,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4863 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1830 107),Z5817,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2700 49),(R (R (R (R Z7364 u16 16) u30 30) u40 40) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4088,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1137,Z5028,Z1137,Z1137⟩,⟨Z1991,Z6454,Z1991,Z1991⟩,⟨Z2992,(R (R Z7552 u40 40) u52 52),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),(R Z4352 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1323,Z5211,Z1323,Z1323⟩,⟨(R u107 Z2234 107),(R Z6847 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3324,(R (R (R Z7772 u30 30) u94 94) u95 95),Z3324,Z3324⟩⟩,⟨⟨Z602,Z4672,Z602,Z602⟩,⟨(R (R Z1515 u94 94) u95 95),Z5488,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7141 u30 30) u94 94),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3660,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u45 Z634 45),(R Z4751 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1671,Z5624,Z1671,Z1671⟩,⟨(R u113 Z2518 113),Z7244,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3886,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u20 Z992 20),(R (R Z4916 u78 78) u112 112),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1880,(R Z6028 u64 64),Z1880,Z1880⟩,⟨(R u126 Z2777 126),(R (R Z7394 u16 16) u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4150 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1197 87),(R Z5072 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2079,(R (R (R Z6582 u30 30) u52 52) u94 94),Z2079,Z2079⟩,⟨(R u45 Z3124 45),(R (R Z7634 u30 30) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z481,Z4513,Z481,Z481⟩,⟨(R Z1358 u94 94),Z5262,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2272 107),(R Z6928 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3415,(R (R Z7816 u64 64) u95 95),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z747 u16 16),Z4776,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1752,Z5719,Z1752,Z1752⟩,⟨(R u113 Z2554 113),(R Z7297 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z4010,Z244,Z244⟩,⟨(R u87 Z1071 87),Z4959,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1918 109),(R Z6248 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u87 Z2832 87),(R (R Z7444 u30 30) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4204,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u87 Z1230 87),(R Z5126 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2176,(R Z6677 u52 52),Z2176,Z2176⟩,⟨(R u126 Z3198 126),(R Z7668 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u43 Z516 43),Z4555,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u20 Z1424 20),(R Z5293 u112 112),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2318 109),(R (R Z7002 u30 30) u94 94),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z825 u78 78) u112 112),Z4837,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1781,Z5762,Z1781,Z1781⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7340 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z273,Z4056,Z273,Z273⟩,⟨Z1108,(R Z5007 u112 112),Z1108,Z1108⟩,⟨Z1973,(R Z6320 u95 95),Z1973,Z1973⟩,⟨(R u60 Z2949 60),(R (R Z7492 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z395,Z4252,Z395,Z395⟩,⟨(R u91 Z1296 91),(R (R Z5160 u78 78) u112 112),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u43 Z2221 43),(R (R Z6784 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3239,(R (R Z7737 u30 30) u94 94),Z3239,Z3239⟩⟩,⟨⟨Z573,Z4600,Z573,Z573⟩,⟨Z1477,Z5464,Z1477,Z1477⟩,⟨(R u45 Z2336 45),(R (R Z7062 u16 16) u40 40),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3525⟩⟩,⟨⟨⟨Z159,Z3858,Z159,Z159⟩,⟨Z926,Z4875,Z926,Z926⟩,⟨(R (R Z1858 u40 40) u52 52),(R Z5838 u112 112),(R (R Z1858 u40 40) u52 52),(R (R Z1858 u40 40) u52 52)⟩,⟨(R u113 Z2714 113),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z305,Z4100,Z305,Z305⟩,⟨Z1144,Z5035,Z1144,Z1144⟩,⟨Z1995,(R Z6462 u95 95),Z1995,Z1995⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7569 u30 30) u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4427,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1330 u30 30),Z5215,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2238 107),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3337,(R (R (R Z7777 u30 30) u52 52) u94 94),Z3337,Z3337⟩⟩,⟨⟨Z606,Z4690,Z606,Z606⟩,⟨Z1575,Z5498,Z1575,Z1575⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7173 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 Z663 109),(R Z4758 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1675 u94 94) u95 95),Z5632,(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨Z2522,(R (R (R Z7257 u30 30) u94 94) u95 95),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z201 1),(R Z3980 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1000 20),Z4926,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1885,(R Z6098 u64 64),Z1885,Z1885⟩,⟨(R Z2783 u120 120),(R Z7405 u40 40),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z344,(R Z4158 u78 78),Z344,Z344⟩,⟨Z1201,(R Z5093 u78 78),Z1201,Z1201⟩,⟨(R Z2097 u112 112),(R (R Z6588 u30 30) u94 94),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7647 u52 52),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z495,Z4520,Z495,Z495⟩,⟨(R u91 Z1390 91),Z5269,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u45 Z2300 45),(R (R Z6950 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3434,(R (R Z7833 u40 40) u52 52),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z752,Z4783,Z752,Z752⟩,⟨Z1768,(R Z5727 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2558 113),(R Z7305 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z256,Z4026,Z256,Z256⟩,⟨Z1078,Z4980,Z1078,Z1078⟩,⟨(R u109 Z1931 109),(R (R Z6262 u16 16) u95 95),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R u56 (R (R Z2861 u40 40) u52 52) 56) u64 64),(R Z7452 u64 64),(R (R u56 (R (R Z2861 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2861 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨Z382,Z4214,Z382,Z382⟩,⟨Z1254,(R Z5141 u78 78),Z1254,Z1254⟩,⟨Z2197,(R Z6715 u16 16),Z2197,Z2197⟩,⟨(R u126 (R Z3207 u94 94) 126),(R (R Z7681 u52 52) u64 64),(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩,⟨⟨(R u43 Z530 43),Z4564,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5432,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2322 109),(R (R Z7007 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z829 u78 78) u112 112),Z4852,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R u43 Z1792 43),(R Z5769 u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7348 u16 16) u52 52),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z285,Z4077,Z285,Z285⟩,⟨Z1122,Z5014,Z1122,Z1122⟩,⟨Z1982,Z6338,Z1982,Z1982⟩,⟨(R u60 Z2962 60),(R Z7511 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z399,Z4330,Z399,Z399⟩,⟨Z1309,(R Z5171 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2225 43),(R Z6801 u52 52),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3262 u95 95),(R Z7749 u52 52),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨(R Z588 u16 16),Z4626,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1489 u30 30),(R Z5468 u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7098 u30 30) u94 94),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3564⟩⟩,⟨⟨⟨Z172,Z3862,Z172,Z172⟩,⟨(R Z931 u84 84),(R Z4889 u112 112),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1863 u40 40) u52 52),(R Z5968 u16 16),(R (R Z1863 u40 40) u52 52),(R (R Z1863 u40 40) u52 52)⟩,⟨(R u113 Z2725 113),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z321 u23 23),Z4119,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1175 87),(R Z5042 u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2020 u40 40),(R Z6492 u64 64),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u107 Z3042 107),(R (R Z7588 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z460,Z4431,Z460,Z460⟩,⟨Z1336,Z5236,Z1336,Z1336⟩,⟨Z2242,(R (R Z6892 u30 30) u94 94),Z2242,Z2242⟩,⟨Z3375,(R (R (R Z7783 u30 30) u40 40) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z611,(R Z4708 u112 112),Z611,Z611⟩,⟨(R (R Z1593 u23 23) u27 27),Z5600,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u113 Z2506 113),(R (R Z7182 u16 16) u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z616,Z4740,Z616,Z616⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5608,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),Z7216,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z182,Z3875,Z182,Z182⟩,⟨(R (R Z962 u23 23) u27 27),(R Z4908 u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1873,Z5990,Z1873,Z1873⟩,⟨(R u56 Z2738 56),(R (R Z7384 u16 16) u40 40),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z330,(R Z4132 u78 78),Z330,Z330⟩,⟨(R u87 Z1184 87),(R Z5062 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2041,(R Z6548 u40 40),Z2041,Z2041⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R (R Z7600 u30 30) u52 52) u94 94),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z471,Z4448,Z471,Z471⟩,⟨Z1347,Z5241,Z1347,Z1347⟩,⟨(R u43 Z2247 43),(R Z6916 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3388,(R (R (R Z7788 u30 30) u52 52) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4763 u78 78) u112 112),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5646 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7263 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3992,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u20 Z1015 20) u52 52),Z4931,(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨Z1890,(R (R Z6198 u30 30) u94 94),Z1890,Z1890⟩,⟨(R u56 Z2793 56),Z7424,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z354,(R (R Z4170 u78 78) u112 112),Z354,Z354⟩,⟨(R u56 Z1216 56),(R Z5101 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3150 109),(R (R (R Z7654 u30 30) u40 40) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4534 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u91 Z1407 91) u95 95),Z5279,(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u45 Z2311 45),(R Z6976 u40 40),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3452,(R Z7844 u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z775 u95 95),(R Z4808 u112 112),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1773,Z5742,Z1773,Z1773⟩,⟨(R u113 Z2604 113),(R (R Z7315 u16 16) u52 52),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z263,(R Z4032 u112 112),Z263,Z263⟩,⟨Z1096,(R Z4986 u112 112),Z1096,Z1096⟩,⟨(R Z1964 u40 40),(R (R Z6276 u16 16) u52 52),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u49 Z2902 49),(R (R Z7457 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z388,Z4229,Z388,Z388⟩,⟨(R u91 Z1281 91),(R Z5149 u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2205,(R Z6767 u16 16),Z2205,Z2205⟩,⟨Z3224,(R (R Z7703 u30 30) u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u107 Z551 107),(R Z4569 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5437,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2327 109),(R (R Z7026 u40 40) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3510⟩⟩,⟨⟨⟨Z139,Z3828,Z139,Z139⟩,⟨(R u113 (R u65 Z866 65) 113),Z4860,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),(R Z5802 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2688 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4082,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1131,Z5022,Z1131,Z1131⟩,⟨Z1988,(R (R Z6368 u30 30) u94 94),Z1988,Z1988⟩,⟨(R u126 Z2989 126),(R (R (R Z7534 u30 30) u52 52) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z404,(R Z4349 u112 112),Z404,Z404⟩,⟨Z1317,(R Z5182 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2230 107),(R Z6828 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3319,(R (R Z7762 u52 52) u64 64),Z3319,Z3319⟩⟩,⟨⟨Z596,Z4648,Z596,Z596⟩,⟨Z1510,Z5482,Z1510,Z1510⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7138 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 Z625 45),Z4745,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1668,(R Z5612 u112 112),Z1668,Z1668⟩,⟨(R u113 Z2515 113),Z7228,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3883,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u91 Z982 91),(R Z4913 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1877,(R Z6000 u95 95),Z1877,Z1877⟩,⟨(R u126 Z2768 126),(R (R Z7389 u16 16) u52 52),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4146 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1193 87),(R Z5066 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2047,(R (R Z6576 u30 30) u94 94),Z2047,Z2047⟩,⟨Z3105,(R (R Z7607 u52 52) u95 95),Z3105,Z3105⟩⟩,⟨⟨Z477,Z4466,Z477,Z477⟩,⟨(R Z1354 u94 94),Z5259,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2251 43),(R Z6925 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3395,(R (R (R Z7793 u30 30) u64 64) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z724,Z4773,Z724,Z724⟩,⟨Z1745,Z5711,Z1745,Z1745⟩,⟨(R u113 Z2551 113),Z7288,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4006,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1065 u23 23),Z4955,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u45 Z1904 45),(R Z6236 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u87 Z2829 87),(R Z7429 u52 52),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4187 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u56 (R u20 Z1220 20) 56),(R Z5120 u78 78),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6650 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z3189 126),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z510 u78 78),Z4552,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u91 Z1411 91) u95 95),(R Z5287 u112 112),(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u109 Z2315 109),(R (R Z6992 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z811,Z4830,Z811,Z811⟩,⟨Z1778,Z5755,Z1778,Z1778⟩,⟨(R u113 Z2616 113),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z270,(R Z4050 u78 78),Z270,Z270⟩,⟨Z1102,Z5004,Z1102,Z1102⟩,⟨(R Z1969 u40 40),Z6312,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2937 113),(R (R Z7474 u40 40) u52 52),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z392,(R Z4234 u112 112),Z392,Z392⟩,⟨Z1287,(R Z5156 u78 78),Z1287,Z1287⟩,⟨(R u43 Z2214 43),(R (R Z6774 u16 16) u52 52),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3236 u64 64),(R (R Z7734 u30 30) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4586,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1451,Z5458,Z1451,Z1451⟩,⟨(R u45 Z2331 45),(R Z7055 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3832,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z883,Z4867,Z883,Z883⟩,⟨Z1833,(R Z5823 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2708 113),(R (R (R (R Z7365 u16 16) u30 30) u52 52) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4092,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1140,Z5029,Z1140,Z1140⟩,⟨Z1992,Z6456,Z1992,Z1992⟩,⟨(R Z2996 u124 124),(R (R Z7556 u40 40) u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4368,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z5212,Z1327,Z1327⟩,⟨(R u107 Z2235 107),(R (R (R Z6850 u30 30) u40 40) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3325,(R (R (R Z7774 u30 30) u94 94) u95 95),Z3325,Z3325⟩⟩,⟨⟨Z603,(R Z4674 u112 112),Z603,Z603⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5489 u112 112),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (R Z7144 u30 30) u64 64) u94 94),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 Z657 109),(R Z4753 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1672 u94 94) u95 95),Z5626,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u113 Z2519 113),(R (R Z7248 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z194,Z3976,Z194,Z194⟩,⟨(R u20 Z994 20),(R Z4920 u78 78),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1882,(R (R Z6066 u30 30) u94 94),Z1882,Z1882⟩,⟨(R u126 Z2778 126),(R Z7395 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z341,(R Z4152 u78 78),Z341,Z341⟩,⟨(R (R u87 Z1198 87) u95 95),(R Z5089 u78 78),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2082,(R (R (R Z6584 u30 30) u52 52) u94 94),Z2082,Z2082⟩,⟨(R u45 Z3125 45),(R (R Z7643 u30 30) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z483,Z4514,Z483,Z483⟩,⟨(R Z1359 u94 94),(R Z5263 u112 112),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2277 107),(R Z6930 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3417,(R (R Z7818 u40 40) u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z748 u16 16),Z4777,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,(R Z5720 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z4011,Z247,Z247⟩,⟨(R u87 Z1072 87),Z4960,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1924 109),(R Z6254 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u87 Z2833 87),(R Z7447 u40 40),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4209,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u87 Z1235 87),(R Z5138 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2177,(R (R Z6688 u52 52) u64 64),Z2177,Z2177⟩,⟨(R u126 Z3201 126),(R (R Z7673 u40 40) u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4556,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1425,(R Z5298 u112 112),Z1425,Z1425⟩,⟨(R u109 Z2319 109),(R (R (R Z7003 u30 30) u40 40) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z826 u78 78) u112 112),Z4849,(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1782,(R Z5763 u112 112),Z1782,Z1782⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7342 u16 16) u64 64),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z276,Z4069,Z276,Z276⟩,⟨Z1111,Z5011,Z1111,Z1111⟩,⟨Z1975,(R Z6328 u40 40),Z1975,Z1975⟩,⟨(R u60 Z2950 60),(R (R Z7503 u30 30) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z396,Z4317,Z396,Z396⟩,⟨Z1299,(R Z5164 u78 78),Z1299,Z1299⟩,⟨(R u43 Z2222 43),(R Z6788 u52 52),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3242,(R (R Z7739 u30 30) u94 94),Z3242,Z3242⟩⟩,⟨⟨Z579,(R Z4604 u112 112),Z579,Z579⟩,⟨Z1481,Z5465,Z1481,Z1481⟩,⟨(R u45 Z2338 45),(R (R Z7063 u16 16) u52 52),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3859,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z927,(R Z4878 u112 112),Z927,Z927⟩,⟨(R Z1859 u40 40),Z5842,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2718 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z309,(R Z4102 u112 112),Z309,Z309⟩,⟨(R Z1145 u94 94),Z5036,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1996,(R Z6472 u40 40),Z1996,Z1996⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7578,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u65 Z449 65),Z4428,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1332 u30 30),Z5216,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u107 Z2239 107),(R (R Z6869 u40 40) u52 52),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3339,(R (R Z7778 u30 30) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z608,Z4691,Z608,Z608⟩,⟨Z1576,(R Z5502 u112 112),Z1576,Z1576⟩,⟨(R u49 Z2491 49),(R Z7178 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3677,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 Z664 109),(R Z4759 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1677 u94 94),(R Z5633 u112 112),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2527 49),(R (R (R Z7259 u30 30) u40 40) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3981,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u20 Z1001 20),Z4927,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1886,(R Z6108 u16 16),Z1886,Z1886⟩,⟨Z2787,(R Z7406 u52 52),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z345 87),(R Z4160 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u20 Z1212 20),(R Z5094 u78 78),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2098 u120 120),(R (R Z6590 u30 30) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7648,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z499,Z4524,Z499,Z499⟩,⟨(R u91 Z1394 91),Z5270,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2301 45),(R (R Z6962 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3436,(R (R Z7834 u40 40) u52 52),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z755,Z4800,Z755,Z755⟩,⟨Z1769,Z5731,Z1769,Z1769⟩,⟨Z2574,(R (R Z7306 u16 16) u64 64),Z2574,Z2574⟩⟩,⟨⟨Z257,Z4028,Z257,Z257⟩,⟨(R u87 Z1082 87),Z4981,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1939,(R Z6266 u16 16),Z1939,Z1939⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R (R Z7453 u30 30) u94 94) u95 95),(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩,⟨⟨Z383,Z4216,Z383,Z383⟩,⟨Z1261,(R Z5142 u78 78),Z1261,Z1261⟩,⟨Z2201,(R (R Z6722 u30 30) u94 94),Z2201,Z2201⟩,⟨(R u126 (R Z3208 u94 94) 126),(R (R Z7688 u30 30) u94 94),(R u126 (R Z3208 u94 94) 126),(R u126 (R Z3208 u94 94) 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4565,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 Z1429 60),Z5433,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2323 109),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4853,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1793 43),(R Z5774 u112 112),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z7353 u16 16) u30 30) u94 94),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z286,Z4078,Z286,Z286⟩,⟨Z1124,Z5015,Z1124,Z1124⟩,⟨Z1983,(R Z6348 u64 64),Z1983,Z1983⟩,⟨(R Z2971 u62 62),(R (R Z7522 u30 30) u94 94),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z400,Z4332,Z400,Z400⟩,⟨Z1310,(R Z5172 u78 78),Z1310,Z1310⟩,⟨(R u107 Z2226 107),(R Z6805 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3263 u95 95),(R (R Z7754 u40 40) u52 52),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z590 u16 16),Z4628,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1490 u30 30),Z5472,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7109 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3566⟩⟩,⟨⟨⟨Z174,Z3863,Z174,Z174⟩,⟨(R Z932 u84 84),Z4893,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1864,Z5970,Z1864,Z1864⟩,⟨(R u113 Z2726 113),(R (R Z7377 u16 16) u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4120,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1177 87),Z5046,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2021 u40 40),(R (R Z6498 u30 30) u94 94),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u107 (R u91 Z3044 91) 107),Z7593,(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z465,Z4432,Z465,Z465⟩,⟨Z1337,Z5237,Z1337,Z1337⟩,⟨(R u43 Z2243 43),(R Z6895 u40 40),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3378,(R (R (R Z7784 u30 30) u40 40) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z612,(R Z4733 u78 78),Z612,Z612⟩,⟨(R (R Z1594 u23 23) u27 27),Z5601,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u113 Z2507 113),(R (R Z7183 u16 16) u52 52),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z617,Z4741,Z617,Z617⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5609,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),Z7217,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z185,Z3880,Z185,Z185⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z4910 u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1874,Z5992,Z1874,Z1874⟩,⟨(R u56 Z2747 56),(R (R Z7385 u16 16) u40 40),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z331,(R Z4138 u78 78),Z331,Z331⟩,⟨(R u87 Z1186 87),(R Z5063 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2043,(R Z6552 u52 52),Z2043,Z2043⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7601 u30 30) u94 94),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z472,(R Z4450 u112 112),Z472,Z472⟩,⟨Z1348,(R Z5242 u112 112),Z1348,Z1348⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6918 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3392,(R (R (R (R Z7790 u30 30) u52 52) u64 64) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4767 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5708,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3998,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,(R Z4932 u112 112),Z1042,Z1042⟩,⟨(R u45 Z1892 45),(R (R Z6200 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2795 56),(R (R Z7425 u30 30) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z356,(R (R Z4172 u78 78) u112 112),Z356,Z356⟩,⟨(R u56 Z1217 56),(R Z5116 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6604 u95 95),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3151 109),(R (R (R Z7655 u30 30) u52 52) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4536 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u91 Z1408 91) u95 95),(R Z5280 u112 112),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u45 Z2312 45),Z6978,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3454,(R (R Z7845 u52 52) u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z776 u95 95),Z4812,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1774,(R Z5746 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2605 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z4046,Z267,Z267⟩,⟨Z1098,Z4990,Z1098,Z1098⟩,⟨(R Z1965 u40 40),(R Z6286 u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2921 113),(R (R Z7459 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z389,Z4230,Z389,Z389⟩,⟨(R u91 Z1283 91),(R Z5150 u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2206,(R Z6769 u16 16),Z2206,Z2206⟩,⟨(R Z3232 u64 64),(R (R (R Z7704 u30 30) u64 64) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4570 u112 112),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1440 91),(R Z5438 u112 112),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2328 109),(R Z7027 u52 52),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3515⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨(R u113 (R u65 Z872 65) 113),Z4861,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1827 107),Z5806,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2693 49),(R (R (R (R Z7362 u16 16) u30 30) u94 94) u95 95),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z296,Z4083,Z296,Z296⟩,⟨Z1133,Z5023,Z1133,Z1133⟩,⟨Z1989,(R (R Z6414 u30 30) u94 94),Z1989,Z1989⟩,⟨(R u126 Z2990 126),(R (R Z7535 u30 30) u94 94),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z405,(R Z4350 u112 112),Z405,Z405⟩,⟨Z1321,(R (R Z5186 u78 78) u112 112),Z1321,Z1321⟩,⟨(R u107 Z2232 107),(R (R Z6839 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3321,Z7764,Z3321,Z3321⟩⟩,⟨⟨Z597,Z4652,Z597,Z597⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5483 u112 112),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7139 u30 30) u40 40) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u45 Z627 45),(R Z4746 u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1669,Z5616,Z1669,Z1669⟩,⟨(R u113 Z2516 113),(R (R Z7229 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3884,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z990 20),(R Z4914 u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1878,(R Z6010 u52 52),Z1878,Z1878⟩,⟨(R u126 Z2769 126),(R (R Z7390 u16 16) u52 52),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z335,(R Z4147 u78 78),Z335,Z335⟩,⟨(R (R u87 Z1195 87) u95 95),(R Z5067 u78 78),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2048,(R (R (R Z6578 u30 30) u40 40) u94 94),Z2048,Z2048⟩,⟨(R u45 Z3119 45),(R Z7613 u52 52),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z478,Z4467,Z478,Z478⟩,⟨(R Z1355 u94 94),Z5260,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6926 u16 16) u40 40),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3399,(R (R (R Z7795 u30 30) u64 64) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z741,Z4774,Z741,Z741⟩,⟨Z1746,(R Z5712 u112 112),Z1746,Z1746⟩,⟨(R u113 Z2552 113),(R Z7293 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4007,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1068 u23 23),Z4956,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 Z1905 45),(R Z6238 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2830,(R Z7433 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4188 u78 78),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u56 Z1221 56),(R Z5121 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2155,(R (R Z6654 u40 40) u52 52),Z2155,Z2155⟩,⟨(R u126 Z3195 126),(R (R Z7662 u52 52) u95 95),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z511 u78 78),Z4553,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R u91 Z1412 91) u95 95),Z5291,(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u109 Z2316 109),(R Z6995 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z820,Z4832,Z820,Z820⟩,⟨Z1779,(R Z5756 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2617 113),(R (R Z7337 u16 16) u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z271,(R Z4051 u78 78),Z271,Z271⟩,⟨Z1105,Z5005,Z1105,Z1105⟩,⟨Z1970,(R (R Z6314 u30 30) u94 94),Z1970,Z1970⟩,⟨Z2942,(R (R Z7478 u40 40) u64 64),Z2942,Z2942⟩⟩,⟨⟨Z393,(R Z4236 u112 112),Z393,Z393⟩,⟨(R u91 Z1292 91),(R Z5158 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2216 43),(R Z6775 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3237,(R (R (R Z7735 u30 30) u40 40) u94 94),Z3237,Z3237⟩⟩,⟨⟨Z565,Z4588,Z565,Z565⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5459 u112 112),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2333 45),(R Z7056 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3522⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3847,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u20 Z894 20),Z4870,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1837,Z5827,Z1837,Z1837⟩,⟨(R u113 Z2712 113),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z300,Z4096,Z300,Z300⟩,⟨(R Z1142 u94 94),Z5030,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1993,(R (R Z6458 u30 30) u94 94),Z1993,Z1993⟩,⟨Z2999,(R (R Z7560 u52 52) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z437 65),Z4425,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1328 u30 30),Z5213,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2236 107),(R (R (R Z6851 u30 30) u52 52) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3327,(R (R (R (R Z7775 u30 30) u64 64) u94 94) u95 95),Z3327,Z3327⟩⟩,⟨⟨Z604,(R Z4676 u112 112),Z604,Z604⟩,⟨(R Z1517 u94 94),Z5493,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7158 u40 40) u52 52),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3665,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 Z659 109),(R Z4755 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1673 u94 94) u95 95),(R Z5627 u112 112),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2520 113),(R Z7252 u52 52),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3978 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z995 20),Z4922,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1883,(R (R Z6068 u30 30) u94 94),Z1883,Z1883⟩,⟨Z2779,(R (R Z7396 u16 16) u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u87 Z342 87),(R Z4154 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u87 Z1199 87) u95 95),(R Z5091 u78 78),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2088,(R (R Z6585 u30 30) u94 94),Z2088,Z2088⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7645,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z488,Z4515,Z488,Z488⟩,⟨(R u91 Z1388 91),Z5267,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z6931 u16 16) u64 64),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3432,(R (R Z7822 u40 40) u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z749 u16 16),Z4778,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1755,Z5724,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z7300 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z249,Z4012,Z249,Z249⟩,⟨Z1076,(R Z4961 u112 112),Z1076,Z1076⟩,⟨(R u109 Z1925 109),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2834 u120 120),(R Z7448 u52 52),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z380,Z4210,Z380,Z380⟩,⟨Z1241,(R Z5139 u78 78),Z1241,Z1241⟩,⟨Z2178,(R Z6698 u64 64),Z2178,Z2178⟩,⟨(R u126 Z3205 126),(R (R Z7677 u40 40) u64 64),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u43 Z521 43),Z4558,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u60 Z1426 60),Z5302,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2320 109),(R (R (R Z7004 u30 30) u52 52) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z827 u78 78) u112 112),Z4850,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1784,Z5767,Z1784,Z1784⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7343 u16 16),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z277,Z4071,Z277,Z277⟩,⟨Z1114,Z5012,Z1114,Z1114⟩,⟨Z1979,(R Z6332 u52 52),Z1979,Z1979⟩,⟨(R u60 Z2960 60),(R Z7506 u40 40),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z397,Z4319,Z397,Z397⟩,⟨Z1305,(R Z5166 u78 78),Z1305,Z1305⟩,⟨(R u43 Z2223 43),(R Z6792 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3260 u95 95),(R (R (R Z7740 u30 30) u64 64) u94 94),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R Z586 u16 16),Z4620,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1487 u30 30),Z5466,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2360 109),(R (R Z7067 u16 16) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3860,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z929,Z4882,Z929,Z929⟩,⟨(R Z1861 u52 52),(R Z5846 u112 112),(R Z1861 u52 52),(R Z1861 u52 52)⟩,⟨(R u113 Z2719 113),(R (R (R Z7371 u16 16) u40 40) u95 95),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z315,(R Z4104 u112 112),Z315,Z315⟩,⟨(R Z1146 u94 94),(R Z5037 u112 112),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2017 u40 40),(R Z6476 u52 52),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u107 Z3037 107),(R (R Z7579 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z455,Z4429,Z455,Z455⟩,⟨(R Z1333 u30 30),(R Z5217 u112 112),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2240 107),(R (R Z6877 u52 52) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3353,(R (R (R Z7781 u30 30) u64 64) u94 94),Z3353,Z3353⟩⟩,⟨⟨Z609,Z4692,Z609,Z609⟩,⟨Z1582,Z5598,Z1582,Z1582⟩,⟨(R u49 Z2500 49),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3679,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z665 u78 78),(R Z4760 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5637,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),(R (R (R Z7260 u30 30) u52 52) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3982,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u20 Z1003 20),Z4928,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1887,(R (R Z6134 u30 30) u94 94),Z1887,Z1887⟩,⟨(R u56 Z2789 56),(R Z7410 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4164 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u20 Z1213 20),(R Z5095 u78 78),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R (R Z2099 u112 112) u120 120),(R (R Z6594 u30 30) u94 94),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u109 Z3143 109),(R Z7651 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z500,Z4528,Z500,Z500⟩,⟨(R u91 Z1395 91),Z5271,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2307 45),(R Z6963 u95 95),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3437,(R (R (R Z7836 u40 40) u52 52) u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z772,Z4802,Z772,Z772⟩,⟨Z1770,Z5732,Z1770,Z1770⟩,⟨(R u49 Z2588 49),(R Z7310 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z258,(R Z4029 u112 112),Z258,Z258⟩,⟨(R u87 Z1083 87),Z4983,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1943,(R (R Z6270 u16 16) u40 40),Z1943,Z1943⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R Z7454 u30 30) u94 94),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z384,Z4220,Z384,Z384⟩,⟨(R Z1275 u27 27),(R (R Z5143 u78 78) u112 112),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2202,(R Z6732 u16 16),Z2202,Z2202⟩,⟨(R u126 (R Z3209 u94 94) 126),Z7693,(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4566,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u20 Z1430 20),Z5434,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2324 109),(R Z7021 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4854 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1801 43),Z5778,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2681,(R (R Z7354 u16 16) u95 95),Z2681,Z2681⟩⟩,⟨⟨Z289,Z4079,Z289,Z289⟩,⟨Z1125,(R Z5016 u112 112),Z1125,Z1125⟩,⟨Z1984,Z6356,Z1984,Z1984⟩,⟨(R u126 Z2978 126),(R Z7525 u40 40),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z401,Z4344,Z401,Z401⟩,⟨Z1311,(R (R Z5173 u78 78) u112 112),Z1311,Z1311⟩,⟨(R u107 Z2227 107),Z6819,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z3294 126),(R Z7755 u40 40),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4632 u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1491 u30 30),Z5475,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7112 u40 40),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3570⟩⟩,⟨⟨⟨Z176,Z3864,Z176,Z176⟩,⟨(R Z933 u84 84),(R Z4897 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1866,Z5972,Z1866,Z1866⟩,⟨Z2731,(R (R Z7378 u16 16) u52 52),Z2731,Z2731⟩⟩,⟨⟨(R Z326 u23 23),(R Z4122 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1178 87),(R Z5050 u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2022,(R (R Z6534 u30 30) u94 94),Z2022,Z2022⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7595,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z466,Z4436,Z466,Z466⟩,⟨Z1341,Z5238,Z1341,Z1341⟩,⟨(R u43 Z2244 43),(R Z6901 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3380,(R (R (R Z7785 u30 30) u40 40) u94 94),Z3380,Z3380⟩⟩,⟨⟨Z613,Z4734,Z613,Z613⟩,⟨(R (R Z1598 u23 23) u27 27),Z5602,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u113 Z2508 113),(R Z7185 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44720 ok44720)
