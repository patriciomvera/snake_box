import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s40808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 8191291214212866113584) (lf 57349)) (node (lf 95119098552453) (lf 98967723868206) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007083520135) (lf 9372081032898448162936) (lf 127007083520135) (lf 127007083520135)) (node (lf 132507057873069) (lf 936825693675831308) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 900812294652502150) (lf 3424615) (lf 140752387571806) (lf 900812294652502150)) (node (lf 892973) (lf 6862900447727854010392) (lf 892973) (lf 892973)) (node (lf 14698602707) (lf 2023438) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 129751768203276) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 954846693215076376) (lf 1269787) (lf 1269787)) (node (lf 417827) (lf 9150422815860589019164) (lf 417827) (lf 417827)) (node (lf 139103053766869) (lf 1112511167039520838) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719085) (lf 15972810766) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 52228882915343) (lf 1117024658312331376) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389140533) (lf 9372062976718496792620) (lf 8389140533) (lf 8389140533)) (node (lf 141302345474209) (lf 7305604282303086018568) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224686273) (lf 8191147090228696973344) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1204359) (lf 3522871) (lf 8781713125362212110384) (lf 1204359)) (node (lf 11342766243) (lf 116560715481146) (lf 11342766243) (lf 11342766243)) (node (lf 876611) (lf 990866692798906376) (lf 876611) (lf 876611)) (node (lf 110621361578709332567834702) (lf 6051252709085342334988) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1215997190170861574) (lf 3482023) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 96768634421388) (lf 8264925054926368129048) (lf 96768634421388) (lf 96768634421388)) (node (lf 1108007568553951382) (lf 1112485875721568288) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566565) (lf 738678302235164686) (lf 8389566565) (lf 8389566565))) (node (node (lf 120409073885339) (lf 1008893187278503966) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 9298275991627431346204) (lf 1564857) (lf 1564857)) (node (lf 69825364418591) (lf 14764925020) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985951) (lf 90170288537626) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 53328528793629) (lf 125354526933016) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575599) (lf 8265006135112823734324) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 8781370829800298774536) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 9445669802431304302624) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 129755660517446) (lf 11074117765)) (node (lf 10920724719606218145800) (lf 16913072252) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7449731143) (lf 806232303625043980) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762097385646) (lf 8707601870102859120652) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10182981046451145162756) (lf 3309953) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 104465417232550) (lf 8265096191712208519192) (lf 104465417232550) (lf 104465417232550)) (node (lf 1794139) (lf 936847139790258212) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 1062939679260966926) (lf 2040055) (lf 2040055))) (node (node (lf 1946378253) (lf 1080958477897957420) (lf 1946378253) (lf 1946378253)) (node (lf 4362543145) (lf 9297969753449839362088) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194654) (lf 15972810803) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841377) (lf 8781541976481743814682) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 106113677910169) (lf 136349911810076) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268019740704) (lf 8412724209487914467392) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443547813) (lf 8781442887394336833544) (lf 16443547813) (lf 16443547813)) (node (lf 3211535) (lf 8117360116132747804708) (lf 3211535) (lf 3211535)))) (node (node (node (lf 891803995751907463) (lf 3244381) (lf 130855843250256) (lf 891803995751907463)) (node (lf 3959808045) (lf 138554572243056) (lf 3959808045) (lf 3959808045)) (node (lf 1513271053890756686) (lf 1071955127001006092) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507192107185) (lf 9445624755439914237964) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429708439) (lf 15033524320) (lf 14429708439) (lf 14429708439)) (node (lf 11216124835161333661736) (lf 8855193845887406506012) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14698569883) (lf 1112511165563125808) (lf 14698569883) (lf 14698569883)) (node (lf 16980598971) (lf 1153030364848504846) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682637) (lf 1008911878976176192) (lf 121506840682637) (lf 121506840682637)) (node (lf 1531963) (lf 8264979109117012951084) (lf 1531963) (lf 1531963)) (node (lf 6510321697) (lf 8707493781512778776584) (lf 6510321697) (lf 6510321697)) (node (lf 70926620958785) (lf 129752707727386) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11208532131) (lf 105564391079976) (lf 11208532131) (lf 11208532131)) (node (lf 15369674953) (lf 8265105231896812109908) (lf 15369674953) (lf 15369674953)) (node (lf 16040960235) (lf 8707854069482969071624) (lf 16040960235) (lf 16040960235)) (node (lf 3326235) (lf 120957285662756) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 155655) (lf 3440943) (lf 8191345257408394657840) (lf 155655)) (node (lf 125906229502117) (lf 123156980039726) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035941177416278150) (lf 630578722608611336) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 139104396091621) (lf 1062926485121253388) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 3195245) (lf 130857722298476) (lf 1155085)) (node (lf 59926672416805) (lf 7895918115857467949080) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 806232304564568090) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 9445795892225754628108) (lf 2023651) (lf 2023651))) (node (node (lf 50029859659795) (lf 1134990677303123992) (lf 50029859659795) (lf 50029859659795)) (node (lf 1466531) (lf 8265006121918684200988) (lf 1466531) (lf 1466531)) (node (lf 139103322218653) (lf 1153057307581481030) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131228) (lf 1153052355081388046) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 122606352326811) (lf 1144052853146370172) (lf 122606352326811) (lf 122606352326811)) (node (lf 8389042221) (lf 7084387489496965791790) (lf 8389042221) (lf 8389042221)) (node (lf 1153045214564941984) (lf 84671522357256) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141303419248833) (lf 9445525687243228184608) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1335443) (lf 3309885) (lf 8707800060372300988486) (lf 1335443)) (node (lf 11745419427) (lf 138550948364346) (lf 11745419427) (lf 11745419427)) (node (lf 1925327) (lf 999873892053663752) (lf 1925327) (lf 1925327)) (node (lf 140203907735787) (lf 8117288045344570212364) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961593105864873598982) (lf 3252619) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 129753983254668) (lf 9297969744653746339864) (lf 129753983254668) (lf 129753983254668)) (node (lf 8120885333) (lf 936847139521822752) (lf 8120885333) (lf 8120885333)) (node (lf 16712114389) (lf 990879885126008846) (lf 16712114389) (lf 16712114389))) (node (node (lf 8043492070650799079562) (lf 774711504212951080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564851) (lf 6862945487022662680606) (lf 1564851) (lf 1564851)) (node (lf 123710025195735) (lf 14898937907) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358756543) (lf 7305703371390492999706) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 35736342732825) (lf 86871887822876) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325087) (lf 9298167918430513791028) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520101) (lf 8117306057544056471560) (lf 59930162520101) (lf 59930162520101)) (node (lf 3211529) (lf 8781641058972081029152) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3440975) (lf 9445795924111591833670) (lf 1006706695)) (node (lf 97318121824393) (lf 138552693194836) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731087) (lf 1112485874379390988) (lf 7449731087) (lf 7449731087)) (node (lf 62129856946257) (lf 8117360102938608271372) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182981059645553180676) (lf 10469531676) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 130854635823270) (lf 8265105198911463276568) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241869851) (lf 12013830180) (lf 6241869851) (lf 6241869851)) (node (lf 13872528070710259515448) (lf 990888681219162126) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 270365) (lf 864786795295408174) (lf 270365) (lf 270365)) (node (lf 8120639529) (lf 7896161319033439420456) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 1071986465699643500) (lf 1843297) (lf 1843297)) (node (lf 70927023808577) (lf 114359544709146) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123705863938201) (lf 95668115193886) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115288670369) (lf 9371954901322555981888) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400238163494748198) (lf 108860778528776) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3326223) (lf 7674737337554715590692) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1188963496369373188) (lf 3162463) (lf 122060555403356) (lf 1188963496369373188)) (node (lf 1342130966160048162) (lf 139654889193596) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 132505178595529) (lf 98417028366350) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347153) (lf 8707800028486463782924) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2214797321) (lf 16644137080) (lf 2214797321) (lf 2214797321)) (node (lf 132503030849705) (lf 8264916049926136627228) (lf 132503030849705) (lf 132503030849705)) (node (lf 68725987057749) (lf 1112518862144634928) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 1062963868517138446) (lf 16846250171) (lf 16846250171))) (node (node (lf 990879889489084556) (lf 1144019867797536832) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1126004372998078618) (lf 8265006130714777223212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838161) (lf 720650709317566472) (lf 8657838161) (lf 8657838161)) (node (lf 116061638501487749844697152) (lf 9445795899922336022554) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 29140078370853) (lf 138549740404776) (lf 29140078370853) (lf 29140078370853)) (node (lf 14228717700) (lf 9371954913417183887446) (lf 14228717700) (lf 14228717700)) (node (lf 16846282987) (lf 8707863076682223829000) (lf 16846282987) (lf 16846282987)) (node (lf 3211553) (lf 8781650068370359042084) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548883) (lf 3244337) (lf 9445723854422925869104) (lf 548883)) (node (lf 8412526037914533249156) (lf 136351119769646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512009) (lf 806241099449761800) (lf 13490512009) (lf 13490512009)) (node (lf 1135039063399416036) (lf 7305604284502109274124) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1206988891270258692) (lf 3342701) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 3020201997) (lf 6420241640352802766872) (lf 3020201997) (lf 3020201997)) (node (lf 134155184283858) (lf 891811142845382682) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056403) (lf 792718200033984526) (lf 2056403) (lf 2056403))) (node (node (lf 10404368998033204142098) (lf 864776899690758172) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 434213) (lf 8265105201110486532124) (lf 434213) (lf 434213)) (node (lf 1135030266232520860) (lf 16577593424) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1139548161054703836) (lf 8117288053041151606810) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 999887088878043286) (lf 94568200896536) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4362592303) (lf 1080973873409556526) (lf 4362592303) (lf 4362592303)) (node (lf 7181475939) (lf 6051252706886319079432) (lf 7181475939) (lf 7181475939)) (node (lf 9482770506746634698944) (lf 108862389141536) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 73733) (lf 3547567) (lf 120959567364166) (lf 73733)) (node (lf 1384489) (lf 131954281152576) (lf 1384489) (lf 1384489)) (node (lf 1925259) (lf 1062947927477813256) (lf 1925259) (lf 1925259)) (node (lf 140203907735759) (lf 8781370831999322030092) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 679955) (lf 3219847) (lf 679955) (lf 679955)) (node (lf 7449485359) (lf 9150422813661565763608) (lf 7449485359) (lf 7449485359)) (node (lf 8120885273) (lf 10737836064) (lf 8120885273) (lf 8120885273)) (node (lf 16980549813) (lf 1071944679626637326) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286173) (lf 1080956278874701864) (lf 1286173) (lf 1286173)) (node (lf 1564823) (lf 9371729702649489375262) (lf 1564823) (lf 1564823)) (node (lf 123710025162911) (lf 1062971569863491678) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099734106334) (lf 96767358402586) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10625756950164884652056) (lf 98966515908636) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325151) (lf 8855301948771138011194) (lf 17114325151) (lf 17114325151)) (node (lf 1603345245797105700) (lf 8781388844198808289288) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3326217) (lf 129753110380576) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3260753) (lf 8707854109065387671632) (lf 1543626759)) (node (lf 101716705222793) (lf 139652339056726) (lf 101716705222793) (lf 101716705222793)) (node (lf 16040730831) (lf 936847138179645452) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 8781442889593360089100) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5838725143) (lf 11678081070) (lf 5838725143) (lf 5838725143)) (node (lf 35737416622121) (lf 9150593950447406153752) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584825608357357961242) (lf 891811144321777712) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905708437688) (lf 1071953475719790606) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6241394717) (lf 1135002772938129454) (lf 6241394717) (lf 6241394717)) (node (lf 12416622745) (lf 9150548923247225389096) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051105) (lf 5903588682303826657288) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889590897) (lf 8191345245313766752282) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1008894837821505688) (lf 117658348077086) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 869299194036617376) (lf 9298276011418640646208) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108016365720846502) (lf 8117504215927661133832) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277077) (lf 8707755005684329529380) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 129757136912476) (lf 110511187370119)) (node (lf 3288703013) (lf 6641530511643681980440) (lf 3288703013) (lf 3288703013)) (node (lf 123159329751240) (lf 96765009592334) (lf 123159329751240) (lf 123159329751240)) (node (lf 1153054011731837104) (lf 120955675049996) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88520954929289) (lf 711652313336627224) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607913) (lf 6862999529118679597084) (lf 132504104607913) (lf 132504104607913)) (node (lf 12839492374438441861204) (lf 1153018270221000752) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889492573) (lf 14764703758) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18144022454295) (lf 1008922874092453972) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362559517) (lf 8265096202707324796972) (lf 4362559517) (lf 4362559517)) (node (lf 123710025212113) (lf 936823494652575752) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304359002305) (lf 7674584212968361459744) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88255274414891845003001860) (lf 105564659515436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 9298240000213807661152) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 130851011411976) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195173) (lf 9445795905419894161444) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 9445732861622180626480) (lf 1138821)) (node (lf 3154452519) (lf 123157382692916) (lf 3154452519) (lf 3154452519)) (node (lf 647235) (lf 936847137911209992) (lf 647235) (lf 647235)) (node (lf 1135039063399366828) (lf 84671790792716) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 94568470126730) (lf 3309935) (lf 94568470126730) (lf 94568470126730)) (node (lf 97318390243469) (lf 8855211858086892765208) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631495) (lf 10335182874) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 10334978062) (lf 1728691) (lf 1728691))) (node (node (lf 87421711769747) (lf 1116978478823964700) (lf 87421711769747) (lf 87421711769747)) (node (lf 134152566751396) (lf 9371954881531346681884) (lf 134152566751396) (lf 134152566751396)) (node (lf 69825498701911) (lf 1153057308252569680) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634747966) (lf 7305649328194964455450) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 999903581552459926) (lf 105563317338136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228243487) (lf 9298167915131978907694) (lf 4228243487) (lf 4228243487)) (node (lf 15504023779) (lf 8117288043145546956808) (lf 15504023779) (lf 15504023779)) (node (lf 3195139) (lf 8117504229121800667168) (lf 3195139) (lf 3195139)))) (node (node (node (lf 303109) (lf 3260743) (lf 122059079008326) (lf 303109)) (node (lf 31338833158153) (lf 14362935382) (lf 31338833158153) (lf 31338833158153)) (node (lf 6376005711) (lf 1153019920025387016) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762366017742) (lf 7674584201973245181964) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 945853788618670227) (lf 3441023) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 7449468943) (lf 963880281621315608) (lf 7449468943) (lf 7449468943)) (node (lf 8120967193) (lf 1112518861070893088) (lf 8120967193) (lf 8120967193)) (node (lf 991351) (lf 936838887815544846) (lf 991351) (lf 991351))) (node (node (lf 51129505521691) (lf 109962706640940) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023575) (lf 6862963506918730334248) (lf 2023575) (lf 2023575)) (node (lf 140202699612319) (lf 15838576691) (lf 140202699612319) (lf 140202699612319)) (node (lf 9408965512754617893054) (lf 7674737332057157451802) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10625756967207516209176) (lf 117658213859356) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362477601) (lf 1008916280579457088) (lf 4362477601) (lf 4362477601)) (node (lf 15369789605) (lf 8117360100739585015816) (lf 15369789605) (lf 15369789605)) (node (lf 3260685) (lf 9445795903220870905888) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 8707863116264642429008) (lf 11208302727)) (node (lf 828755251310133384) (lf 138553498501216) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712209) (lf 9395658764) (lf 1712209) (lf 1712209)) (node (lf 70926083956785) (lf 8191246158425383026700) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14429659287) (lf 12886040640) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446953) (lf 6641539521041959993372) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832853147) (lf 936845487502917680) (lf 14832853147) (lf 14832853147)) (node (lf 8523833435) (lf 999907975236206606) (lf 8523833435) (lf 8523833435))) (node (node (lf 6241361933) (lf 109963646165050) (lf 6241361933) (lf 6241361933)) (node (lf 16711688377) (lf 7084333445201925619756) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 7674476113383164837896) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889525313) (lf 9445723842328297963546) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1008911880453062808) (lf 94569274638376) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933327044768) (lf 1117015866312949856) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449976939) (lf 8781587002582412951560) (lf 7449976939) (lf 7449976939)) (node (lf 3195163) (lf 8191291207615796346916) (lf 3195163) (lf 3195163)))) (node (node (node (lf 756688309476966532) (lf 3391845) (lf 9445795936206219739228) (lf 756688309476966532)) (node (lf 368677) (lf 8264843990133075312664) (lf 368677) (lf 368677)) (node (lf 6107586579) (lf 114361222430734) (lf 6107586579) (lf 6107586579)) (node (lf 958563) (lf 122055186694156) (lf 958563) (lf 958563))) (node (node (lf 101165808427158) (lf 837753102903230488) (lf 101165808427158) (lf 101165808427158)) (node (lf 1080969475564880040) (lf 8855247889082935050268) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12839492374438441811996) (lf 936857582130823238) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389501021) (lf 14898937870) (lf 8389501021) (lf 8389501021))) (node (node (lf 18144022421519) (lf 1117015862219309152) (lf 18144022421519) (lf 18144022421519)) (node (lf 3959791645) (lf 9150593961442522431532) (lf 3959791645) (lf 3959791645)) (node (lf 123710025113761) (lf 1062924286097997832) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358772929) (lf 8707601881097975398432) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 99517413499043) (lf 131952938975276) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 9372081019704308629600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590572) (lf 9445804897225986129928) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326245) (lf 108863462883376) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 114361021104176) (lf 155653)) (node (lf 125905692598437) (lf 102266258800686) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044231) (lf 1466487) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639781) (lf 990868890009583628) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 900812294652502148) (lf 3457383) (lf 8781713150650979549278) (lf 900812294652502148)) (node (lf 7315234829) (lf 7084261376612771282968) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 130853897093134) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 130851279847436) (lf 2007251) (lf 2007251))) (node (node (lf 32437673631771) (lf 1008889888743620632) (lf 32437673631771) (lf 32437673631771)) (node (lf 417811) (lf 9297996768450533867548) (lf 417811) (lf 417811)) (node (lf 121510733455517) (lf 13289021510) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719069) (lf 17180917774) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86441664369572614550798358) (lf 1135039056821846128) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362444829) (lf 6862999539014284247086) (lf 4362444829) (lf 4362444829)) (node (lf 141302345375905) (lf 7674539163777948139528) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304224555201) (lf 96767761055776) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335431) (lf 3178813) (lf 8117504250012521594950) (lf 1335431)) (node (lf 11745435815) (lf 123157785346106) (lf 11745435815) (lf 11745435815)) (node (lf 876635) (lf 1112510063367127048) (lf 876635) (lf 876635)) (node (lf 110620845065368920025317422) (lf 6493974566855176880140) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1216014782356905990) (lf 3391859) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 129754184655012) (lf 6862999526919656341528) (lf 129754184655012) (lf 129754184655012)) (node (lf 1108003719927611542) (lf 891800691847618592) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852564565) (lf 792721498568917006) (lf 7852564565) (lf 7852564565))) (node (node (lf 120407194820755) (lf 1116979578335592478) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515687) (lf 9372062967922403770396) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664186958) (lf 1062970470351863900) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358985919) (lf 8707601877799440515098) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 35736342749209) (lf 131951596797976) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 8855301945472603127860) (lf 12953575583) (lf 12953575583)) (node (lf 15772442787) (lf 9445453616455050592264) (lf 15772442787) (lf 15772442787)) (node (lf 3326211) (lf 8191345248612301635616) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1155205) (lf 3260747) (lf 130855172161606) (lf 1155205)) (node (lf 10920724719606218129416) (lf 17047289982) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5302181903) (lf 1112477078286237708) (lf 5302181903) (lf 5302181903)) (node (lf 9372022478413690945710) (lf 8781388846397831544844) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10182981059645553180690) (lf 10201686040) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 130853696299174) (lf 9150539907251877609496) (lf 130853696299174) (lf 130853696299174)) (node (lf 6376104027) (lf 990882084149420068) (lf 6376104027) (lf 6376104027)) (node (lf 2089207) (lf 1071946878649925646) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069837) (lf 1116987274916986924) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543129) (lf 8264979106917989695528) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161129118) (lf 15973376110) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841345) (lf 9445624763136495632410) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123705863954585) (lf 138548935098396) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691323553) (lf 8855446067257749012544) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820260004) (lf 7674737322161552801800) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244303) (lf 8191147092427720228900) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3277149) (lf 140751448047696) (lf 1122313)) (node (lf 3959808035) (lf 139654083887216) (lf 3959808035) (lf 3959808035)) (node (lf 1513271053890756686) (lf 1153019920293822476) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303419363537) (lf 8117504218126684389388) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14429642887) (lf 15033172035) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783085) (lf 6862963500321660567580) (lf 106114751783085) (lf 106114751783085)) (node (lf 16846119067) (lf 12013928496) (lf 16846119067) (lf 16846119067)) (node (lf 17114816747) (lf 990906273405468686) (lf 17114816747) (lf 17114816747))) (node (node (lf 87971467575436) (lf 1080969473014235200) (lf 87971467575436) (lf 87971467575436)) (node (lf 483355) (lf 8855274919476792344620) (lf 483355) (lf 483355)) (node (lf 70925010313297) (lf 8781280757807751200776) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926084087873) (lf 130852219371546) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 15235063971) (lf 13423149096) (lf 15235063971) (lf 15235063971)) (node (lf 14295834757) (lf 9150548947436481200212) (lf 14295834757) (lf 14295834757)) (node (lf 15906726115) (lf 8781641045777941495816) (lf 15906726115) (lf 15906726115)) (node (lf 3359007) (lf 8707854084876131860516) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286727) (lf 3457327) (lf 120958090969136) (lf 286727)) (node (lf 6641602578041397330052) (lf 125356003328046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789254) (lf 98415417606152) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132507057823917) (lf 1152998479010840588) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 147336437276676) (lf 3244397) (lf 140753327095916) (lf 147336437276676)) (node (lf 3288702989) (lf 8264852997332330070040) (lf 3288702989) (lf 3288702989)) (node (lf 761941) (lf 806234503587856410) (lf 761941) (lf 761941)) (node (lf 2023635) (lf 9445804899425009385484) (lf 2023635) (lf 2023635))) (node (node (lf 50031738740763) (lf 774704907143184412) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466515) (lf 8855301932278463594524) (lf 1466515) (lf 1466515)) (node (lf 139103053717661) (lf 990906279244038224) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606975724) (lf 6493974574551758274586) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 122606352326807) (lf 85772107743256) (lf 122606352326807) (lf 122606352326807)) (node (lf 11658630516849915559964) (lf 9297996778346138517550) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1153045214564843680) (lf 8707556831907562078216) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9482770506747171700960) (lf 7674737335355692335136) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 729663413244969092) (lf 3350935) (lf 8781587036667273412678) (lf 729663413244969092)) (node (lf 15503515811) (lf 13423345728) (lf 15503515811) (lf 15503515811)) (node (lf 1695883) (lf 1112511162878771208) (lf 1695883) (lf 1695883)) (node (lf 132507192090799) (lf 8191075021639542636556) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 1062946280693858444) (lf 7822257240352062128152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167513) (lf 1112503467907874848) (lf 5839167513) (lf 5839167513)) (node (lf 16712114357) (lf 999887084514967566) (lf 16712114357) (lf 16712114357))) (node (node (lf 8043618172539944263818) (lf 783718703467708456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1466535) (lf 6862963501421172195358) (lf 1466535) (lf 1466535)) (node (lf 140202833862875) (lf 14899634270) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204578824415) (lf 7674638252865355120666) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 53328528777241) (lf 92369446043676) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325179) (lf 9298239976024551850036) (lf 17114325179) (lf 17114325179)) (node (lf 64328745918501) (lf 8191093033839028895752) (lf 64328745918501) (lf 64328745918501)) (node (lf 3227913) (lf 122056528871456) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543577607) (lf 3178833) (lf 9445804931310846591046) (lf 1543577607)) (node (lf 101716705222821) (lf 123159664394326) (lf 101716705222821) (lf 101716705222821)) (node (lf 100949364644900102929432590) (lf 891789696731340812) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946225) (lf 8191147079233580695564) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080579607) (lf 10604339230) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 9150548914451132366872) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 11006828580) (lf 6376087579) (lf 6376087579)) (node (lf 140754200477940) (lf 999895880608120846) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6241394717) (lf 963865987097739310) (lf 6241394717) (lf 6241394717)) (node (lf 8120639513) (lf 8265096200508301541416) (lf 8120639513) (lf 8120639513)) (node (lf 6510338141) (lf 1153057310265835630) (lf 6510338141) (lf 6510338141)) (node (lf 70927023743073) (lf 8707800036183045177370) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 123708011454621) (lf 102265185058846) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695665) (lf 9150666030031676768320) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 8707754990291166740488) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178773) (lf 8117459195324550135844) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188972292462395396) (lf 3211615) (lf 8707863122861712195676) (lf 1188972292462395396)) (node (lf 1342130966965370924) (lf 5829873772398985314328) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 132506252353743) (lf 98417296834574) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347121) (lf 8781587004781436207116) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 270361) (lf 16912572540) (lf 270361) (lf 270361)) (node (lf 106114751766697) (lf 6641611578635998052380) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332555767837) (lf 1071955129416925232) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 1071971067906097166) (lf 16846119099) (lf 16846119099))) (node (node (lf 120956816408716) (lf 123158725222496) (lf 120956816408716) (lf 120956816408716)) (node (lf 137451504287898) (lf 963880282963492908) (lf 137451504287898) (lf 137451504287898)) (node (lf 6510223393) (lf 738665108095483912) (lf 6510223393) (lf 6510223393)) (node (lf 141304359002361) (lf 9445804907121590779930) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 55528894308389) (lf 95669054717996) (lf 55528894308389) (lf 55528894308389)) (node (lf 15302459524) (lf 9372026971011221946454) (lf 15302459524) (lf 15302459524)) (node (lf 1126030764565946594) (lf 8781650052977196253192) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3244321) (lf 129753378816036) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548899) (lf 3260721) (lf 122057602613296) (lf 548899)) (node (lf 8412526040113556504708) (lf 138550143057966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614601) (lf 1112485874110955528) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080994218402152620) (lf 7674539165976971395084) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 774704907278172292) (lf 3162479) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7315234853) (lf 6862963498122637312024) (lf 7315234853) (lf 7315234853)) (node (lf 1761367) (lf 936847139119169562) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 891797393312530446) (lf 2056371) (lf 2056371))) (node (node (lf 10404369013426501156891) (lf 109961632899100) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101167217918116) (lf 8855446047466539712540) (lf 101167217918116) (lf 101167217918116)) (node (lf 1135028616763703452) (lf 1062963873282097232) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153060609204256988) (lf 87971265249306) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 8191210140627843104918) (lf 95667712540696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523358271) (lf 8265105211006091182126) (lf 8523358271) (lf 8523358271)) (node (lf 6778806307) (lf 6493974564656153624584) (lf 6778806307) (lf 6778806307)) (node (lf 9482770504547611443392) (lf 8707755003485306273824) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 8707854103567829532742) (lf 2483101701)) (node (lf 22542605918217) (lf 136352327729216) (lf 22542605918217) (lf 22542605918217)) (node (lf 128657491869834) (lf 1112518859460280328) (lf 128657491869834) (lf 128657491869834)) (node (lf 140203773485287) (lf 9445453618654073847820) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 61026184060943) (lf 9297996766251510611992) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120967253) (lf 12013797408) (lf 8120967253) (lf 8120967253)) (node (lf 16443547861) (lf 1153009474127265806) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214830107) (lf 783720902490964012) (lf 2214830107) (lf 2214830107)) (node (lf 2023615) (lf 6862999530218191224862) (lf 2023615) (lf 2023615)) (node (lf 140202833862863) (lf 1112518865231642718) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445881521099734106302) (lf 8707655920994969059354) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 87046201075363972919820312) (lf 102265050841116) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9371810785588751483038) (lf 9298167921729048674362) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1603345246266892324) (lf 9445471630853560107016) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3178765) (lf 130852622024736) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3293521) (lf 8781641085360360095824) (lf 2617368583)) (node (lf 6789194545579406164104) (lf 125359358771296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14966972615) (lf 990890333708189708) (lf 14966972615) (lf 14966972615)) (node (lf 70926084186193) (lf 9445525676248111906828) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10268893331) (lf 12080734260) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688745) (lf 9298239960631389061144) (lf 62125695688745) (lf 62125695688745)) (node (lf 14967087323) (lf 1112497971423395888) (lf 14967087323) (lf 14967087323)) (node (lf 140754200477880) (lf 1153018270220419086) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 237581) (lf 837768491234181172) (lf 237581) (lf 237581)) (node (lf 16711622837) (lf 8855446054063609479208) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 6051162634893771505672) (lf 6510338129) (lf 6510338129)) (node (lf 70926889590881) (lf 120956614574106) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 8265006124671624773784) (lf 123155906297886) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1153027620231119024) (lf 9372062987713613070400) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1108012517094375590) (lf 8191291192222633558024) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3293461) (lf 8781541981979301953572) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110512261111943) (lf 3342687) (lf 130856648556636) (lf 110512261111943)) (node (lf 401453) (lf 7084252369413516525592) (lf 401453) (lf 401453)) (node (lf 131955422773448) (lf 108863664209934) (lf 131955422773448) (lf 131955422773448)) (node (lf 1085498367919390896) (lf 8707854071681992327180) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 101715631349897) (lf 774702708119928856) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855301943827497320616) (lf 7084360458003596869660) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12839366271999406669852) (lf 1153057306105086000) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067565) (lf 1062970465587003406) (lf 8658067565) (lf 8658067565))) (node (node (lf 18144022454287) (lf 1117009265149542484) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389140539) (lf 9150539918246993887276) (lf 8389140539) (lf 8389140539)) (node (lf 141302345490653) (lf 990866690986328072) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358969537) (lf 8117306070738196004896) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 88255274414894044026257412) (lf 13423181868) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504854511682) (lf 9372026976508780085344) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314408036) (lf 140746616209416) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227941) (lf 7674737344151785357360) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 129754184122416) (lf 1204357)) (node (lf 6912548903) (lf 131953475846196) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 1112503466297262088) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 8707556834106585333772) (lf 1957999) (lf 1957999))) (node (node (lf 774704907278172292) (lf 3342703) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304007577765) (lf 9150359763266782461976) (lf 130304007577765) (lf 130304007577765)) (node (lf 118211661586583) (lf 12013748250) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 1062934181702746126) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102815008792731) (lf 783713205909569566) (lf 102815008792731) (lf 102815008792731)) (node (lf 466983) (lf 9150666010240467468316) (lf 466983) (lf 466983)) (node (lf 53332690001951) (lf 999920075568562268) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634616894) (lf 7674584209669826576410) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1318945) (lf 13423018008) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 8264979113515059462196) (lf 8523341871) (lf 8523341871)) (node (lf 15772459235) (lf 8191075019440519381000) (lf 15772459235) (lf 15772459235)) (node (lf 3227907) (lf 8191291205416773091360) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 8707863110767084290118) (lf 9463472261)) (node (lf 31339370061833) (lf 15034024032) (lf 31339370061833) (lf 31339370061833)) (node (lf 7449747535) (lf 98415686041612) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017710) (lf 8117306059743079727116) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3556974611) (lf 3473791) (lf 3556974611) (lf 3556974611)) (node (lf 91277957943850287122137102) (lf 1008916277895102488) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1549291054145634328) (lf 1153019921635999776) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1040503) (lf 990882084149297166) (lf 1040503) (lf 1040503))) (node (node (lf 1946378253) (lf 963864887586111532) (lf 1946378253) (lf 1946378253)) (node (lf 9076653869361316282518) (lf 6641611585233067819048) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699579551) (lf 15839158380) (lf 140202699579551) (lf 140202699579551)) (node (lf 2105473) (lf 8191246166121964421146) (lf 2105473) (lf 2105473))) (node (node (lf 88521357631641) (lf 123155772080156) (lf 88521357631641) (lf 88521357631641)) (node (lf 8657575985) (lf 1117002671636545600) (lf 8657575985) (lf 8657575985)) (node (lf 16443613413) (lf 8191147077034557440008) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 9445804910420125663264) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 8781650092559614853200) (lf 13355786375)) (node (lf 828759099802173576) (lf 139653010145376) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1513271053890756686) (lf 12013633548) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577380161132323242032) (lf 108861046964236) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10671546515) (lf 1638539) (lf 10671546515) (lf 10671546515)) (node (lf 11215908654132681343016) (lf 900806797361922076) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967070931) (lf 1112503468981616688) (lf 14967070931) (lf 14967070931)) (node (lf 17114833147) (lf 13288128526) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521223397517) (lf 1008908580441292858) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 9150368781461153497132) (lf 12416524441) (lf 12416524441)) (node (lf 53332689952801) (lf 8117197971152999383048) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889394241) (lf 122056126218266) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1335331) (lf 95668786282536) (lf 1335331) (lf 1335331)) (node (lf 1153027619828400288) (lf 1135030264822464608) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8255283307) (lf 9445669789237164769288) (lf 8255283307) (lf 8255283307)) (node (lf 3244315) (lf 114360215797796) (lf 3244315) (lf 3244315)))) (node (node (node (lf 900803497552822404) (lf 3424613) (lf 9445804943405474496604) (lf 900803497552822404)) (node (lf 3020201997) (lf 9150287705672744402968) (lf 3020201997) (lf 3020201997)) (node (lf 14430150867) (lf 135803645329422) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 8707863078881247084556) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101165338640520) (lf 837753098071392280) (lf 101165338640520) (lf 101165338640520)) (node (lf 1080969475564863656) (lf 9297969746852769595420) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709890978005) (lf 1112503470458011718) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224768237) (lf 1062971565098647566) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 52229017165839) (lf 1135030260728823904) (lf 52229017165839) (lf 52229017165839)) (node (lf 8389091373) (lf 9371954890327439704108) (lf 8389091373) (lf 8389091373)) (node (lf 141302345490593) (lf 1071931485486956552) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224751857) (lf 7305703374689027883040) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486189767) (lf 9298276037806919712880) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314358828) (lf 693631310173945868) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3375401) (lf 8707755012281399296048) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 8707800048277673082928) (lf 286725)) (node (lf 125905424130181) (lf 105564793733166) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575865450695) (lf 630578718045208584) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 130307900350637) (lf 999876089398542348) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1155211) (lf 3539303) (lf 9445795937305731367006) (lf 1155211)) (node (lf 3288703013) (lf 900806797093486616) (lf 3288703013) (lf 3288703013)) (node (lf 14698569875) (lf 140749501890574) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 140746884644876) (lf 2007219) (lf 2007219))) (node (node (lf 50029859676187) (lf 1116976279800709144) (lf 50029859676187) (lf 50029859676187)) (node (lf 1482931) (lf 9371783744745506291740) (lf 1482931) (lf 1482931)) (node (lf 139103322218709) (lf 16577511494) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224653533) (lf 1071986461069115406) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88521357615255) (lf 1135043454868357240) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389140525) (lf 7084360467899201519662) (lf 8389140525) (lf 8389140525)) (node (lf 1153045214564942032) (lf 8117261021547782684680) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141303956250817) (lf 8707655924293503942688) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1204363) (lf 3195197) (lf 8191291226307494019142) (lf 1204363)) (node (lf 11342766215) (lf 131953878499386) (lf 11342766215) (lf 11342766215)) (node (lf 1486246157188972610) (lf 999873890375589896) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 110621361578709332567638062) (lf 7305631306099873546252) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1216014783430647814) (lf 3506547) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1062946280693858444) (lf 900818891721572376) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108007568553853078) (lf 891811143248035872) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980582645) (lf 891800691847462926) (lf 16980582645) (lf 16980582645))) (node (node (lf 120409073901723) (lf 1134993976845107230) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515671) (lf 9372080982320913285148) (lf 1515671) (lf 1515671)) (node (lf 105784551419033653416149022) (lf 1071977669606621276) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358887647) (lf 8781388854094412939290) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 53328528793625) (lf 136349643374616) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114341567) (lf 8265105214304626065460) (lf 17114341567) (lf 17114341567)) (node (lf 1053968771944571042) (lf 6493992579054663139336) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3383707) (lf 120957017227296) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1351813) (lf 3293515) (lf 140750776959046) (lf 1351813)) (node (lf 97318121824421) (lf 123159530176596) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449862223) (lf 806234502648332300) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 7305703363693911605260) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645284696068) (lf 10201096216) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 130854635831471) (lf 9298113859841822457880) (lf 130854635831471) (lf 130854635831471)) (node (lf 6241869907) (lf 990882085961695268) (lf 6241869907) (lf 6241869907)) (node (lf 2023655) (lf 891809487940616206) (lf 2023655) (lf 2023655))) (node (node (lf 6241361947) (lf 810743599766863918) (lf 6241361947) (lf 6241361947)) (node (lf 8120705081) (lf 8265006128515753967656) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918370892693662) (lf 16577839214) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808625) (lf 8117504225823265783834) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 123708011454623) (lf 139648446742556) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744817) (lf 9150593972437638709312) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 8117459179931387346952) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 96768029491236) (lf 3260687) (lf 3260687)))) (node (node (node (lf 22541666164743) (lf 3293533) (lf 8781713142954398154832) (lf 22541666164743)) (node (lf 7181131823) (lf 138555109113976) (lf 7181131823) (lf 7181131823)) (node (lf 184725470445649) (lf 1153057303689166860) (lf 184725470445649) (lf 184725470445649)) (node (lf 141303419363505) (lf 8191291194421656813580) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1253401) (lf 16107266160) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 7084324429206577840156) (lf 132503030849709) (lf 132503030849709)) (node (lf 9224371956933029675162) (lf 16577331248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816731) (lf 999913472794427406) (lf 17114816731) (lf 17114816731))) (node (node (lf 990879889489084556) (lf 1116998270033264704) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 104466155454618) (lf 9297996777246626889772) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332555735073) (lf 9445363544462503018504) (lf 53332555735073) (lf 53332555735073)) (node (lf 116061638510497148659695712) (lf 140747824168986) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 1017911383462019235) (lf 123156577386536) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15369674885) (lf 9150593983432754987092) (lf 15369674885) (lf 15369674885)) (node (lf 16846266603) (lf 9445723832432693313544) (lf 16846266603) (lf 16846266603)) (node (lf 3440927) (lf 8781641061171104284708) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548871) (lf 3178801) (lf 8707854091473201627184) (lf 548871)) (node (lf 8412526040113757855906) (lf 126455514972206) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575865442438) (lf 806229004821676040) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 139104396091565) (lf 5903651734897633214476) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 147337511018500) (lf 3260781) (lf 140753461313646) (lf 147337511018500)) (node (lf 7315267629) (lf 9150296712871999160344) (lf 7315267629) (lf 7315267629)) (node (lf 14832804051) (lf 806241100657721370) (lf 14832804051) (lf 14832804051)) (node (lf 2023603) (lf 720660604922314766) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707987) (lf 810733704162213916) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 9150449837458353291292) (lf 1482805) (lf 1482805)) (node (lf 1135030266232520916) (lf 999913478498795600) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153060609606975708) (lf 7305631313796454940698) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 122608365609119) (lf 86871619387416) (lf 122608365609119) (lf 122608365609119)) (node (lf 11658900736126495326236) (lf 8855301942174068244526) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 1153045214430625952) (lf 8781343808202534502408) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 9482770506747171700928) (lf 8117459193125526880288) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1089541) (lf 3375425) (lf 9445669823322025230406) (lf 1089541)) (node (lf 15503581351) (lf 117660629778496) (lf 15503581351) (lf 15503581351)) (node (lf 1925339) (lf 12013600776) (lf 1925339) (lf 1925339)) (node (lf 140203907735783) (lf 87970325725196) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 188435) (lf 3449251) (lf 188435) (lf 188435)) (node (lf 1433647) (lf 7896044216647034552344) (lf 1433647) (lf 1433647)) (node (lf 8120967255) (lf 990890335050367008) (lf 8120967255) (lf 8120967255)) (node (lf 16980549861) (lf 10737680398) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618171440365453450) (lf 810740296400142376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1466519) (lf 8486285987109820284958) (lf 1466519) (lf 1466519)) (node (lf 123710025195679) (lf 14899142750) (lf 123710025195679) (lf 123710025195679)) (node (lf 140204578824383) (lf 8117360110635189665818) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 53330676293657) (lf 94568469331996) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226783) (lf 9298276004821570879540) (lf 12819226783) (lf 12819226783)) (node (lf 1603345246266892386) (lf 90169080578056) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3260681) (lf 8707863089876363362336) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 8191345275000580702288) (lf 2617319431)) (node (lf 97318121808009) (lf 131955757547606) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448519) (lf 891811141905858572) (lf 14027448519) (lf 14027448519)) (node (lf 70926084202577) (lf 96766418878476) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 5838675991) (lf 11275427880) (lf 5838675991) (lf 5838675991)) (node (lf 26941189365801) (lf 9298122867041077215256) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107586587) (lf 16577232932) (lf 6107586587) (lf 6107586587)) (node (lf 1153058410315284664) (lf 11811553294) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214830093) (lf 1008901983371526190) (lf 2214830093) (lf 2214830093)) (node (lf 12953526453) (lf 9150539916047970631720) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051153) (lf 630578715562180616) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023743041) (lf 8781587012478017601562) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 123708011454617) (lf 105563719991326) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695649) (lf 9298239982621621616704) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143297191) (lf 8781541966586139164680) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195157) (lf 8191246171619522560036) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740061028098481635332) (lf 3244383) (lf 8781650099156684619868) (lf 9740061028098481635332)) (node (lf 1342130966965354530) (lf 6346382606463792283672) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 132506252353737) (lf 96760446189582) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 9445669791436188024844) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 204809) (lf 17046790270) (lf 204809) (lf 204809)) (node (lf 132503030833321) (lf 7084333436405832597532) (lf 132503030833321) (lf 132503030833321)) (node (lf 68725987057693) (lf 1112519961656279088) (lf 68725987057693) (lf 68725987057693)) (node (lf 9372081034554964132026) (lf 1153035862406725646) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120957017759884) (lf 131954818244720) (lf 120957017759884) (lf 120957017759884)) (node (lf 4362559541) (lf 1008916279237279788) (lf 4362559541) (lf 4362559541)) (node (lf 8657838113) (lf 792708304429236232) (lf 8657838113) (lf 8657838113)) (node (lf 141304359002353) (lf 6493992592248802672672) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88253503491431971867082756) (lf 98967589650476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125358554284164) (lf 9372062999808240975958) (lf 125358554284164) (lf 125358554284164)) (node (lf 1941613) (lf 9445732839631948070920) (lf 1941613) (lf 1941613)) (node (lf 3277089) (lf 130852890460196) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 9518817198302440767492) (lf 3309873) (lf 8707863098672456384560) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 102266661453876) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399305) (lf 891787497708085256) (lf 14027399305) (lf 14027399305)) (node (lf 1135039063399415980) (lf 8117261023746805940236) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 85771370446980) (lf 3211631) (lf 85771370446980) (lf 85771370446980)) (node (lf 59926403915789) (lf 7822194189957278826520) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376054855) (lf 990890334647713818) (lf 6376054855) (lf 6376054855)) (node (lf 1859795) (lf 936833390257324046) (lf 1859795) (lf 1859795))) (node (node (lf 10404369013426366930962) (lf 954848892238331932) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1098979476296319140) (lf 9150593952646429409308) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1135030266232471708) (lf 1071971072536854608) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2089087) (lf 8707583863400931000346) (lf 2089087) (lf 2089087))) (node (node (lf 999903581619609754) (lf 98966247473176) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4228341807) (lf 8855401021365870575662) (lf 4228341807) (lf 4228341807)) (node (lf 7181492323) (lf 7305631303900850290696) (lf 7181492323) (lf 7181492323)) (node (lf 9482761497348356702400) (lf 8781541979780278698016) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 106501) (lf 3211591) (lf 8781641079862801956934) (lf 106501)) (node (lf 26940786663433) (lf 138551351017536) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 1071955126732570632) (lf 1695823) (lf 1695823)) (node (lf 140203773485231) (lf 6493992581253686394892) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 3154436111) (lf 9150449835259330035736) (lf 3154436111) (lf 3154436111)) (node (lf 6510256153) (lf 10738393120) (lf 6510256153) (lf 6510256153)) (node (lf 16443547829) (lf 792723697592205326) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888236557) (lf 810742500255236140) (lf 18143888236557) (lf 18143888236557)) (node (lf 1368215) (lf 7896017198347805163550) (lf 1368215) (lf 1368215)) (node (lf 140202833862815) (lf 1112519964743286878) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099733975230) (lf 8781442897289941483546) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625756967207516225564) (lf 105563585773596) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1581121) (lf 9298239979323086733370) (lf 1581121) (lf 1581121)) (node (lf 15906676963) (lf 7305703361494888349704) (lf 15906676963) (lf 15906676963)) (node (lf 3195149) (lf 140748226822176) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3342673) (lf 9445723872015111913552) (lf 4764852231)) (node (lf 828759099802173604) (lf 131956428636256) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16040714439) (lf 999897532962947084) (lf 16040714439) (lf 16040714439)) (node (lf 70926084186161) (lf 7674737324360576057356) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10671562903) (lf 12483387450) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446959) (lf 9298275989428408090648) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832853203) (lf 936845484885434416) (lf 14832853203) (lf 14832853203)) (node (lf 8389615707) (lf 936857579513495566) (lf 8389615707) (lf 8389615707))) (node (node (lf 6241361933) (lf 1080962874132160564) (lf 6241361933) (lf 6241361933)) (node (lf 12953526441) (lf 9150593959243499175976) (lf 12953526441) (lf 12953526441)) (node (lf 8657838175) (lf 6493884492663606050824) (lf 8657838175) (lf 8657838175)) (node (lf 70926889590849) (lf 8707854079378573721626) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1008911880453079196) (lf 131951999451166) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1153027620231119008) (lf 1008923977697722454) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1108016365720617126) (lf 114358336749576) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326229) (lf 9445624768634053771300) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110511187370117) (lf 3514795) (lf 140752253354076) (lf 110511187370117)) (node (lf 3288702989) (lf 900805697581842456) (lf 3288702989) (lf 3288702989)) (node (lf 131956429430990) (lf 108859637678094) (lf 131956429430990) (lf 131956429430990)) (node (lf 1153054011731607728) (lf 8781641047976964751372) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 828750302635278472) (lf 783709907374686232) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1080961229026328744) (lf 900818891990007836) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12839492374438441861148) (lf 936857579513495603) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067549) (lf 1071977664975962126) (lf 8658067549) (lf 8658067549))) (node (node (lf 34636831121435) (lf 1080987065200279648) (lf 34636831121435) (lf 34636831121435)) (node (lf 3959857181) (lf 8265105209906579554348) (lf 3959857181) (lf 3959857181)) (node (lf 123710025212065) (lf 999873890375286792) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358904033) (lf 8191093047033168429088) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 95119098552483) (lf 116559775957036) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027664488512300269574) (lf 9298276029010826690656) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429734148749317144620) (lf 8781713103371979554824) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260709) (lf 8117459201921619902512) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 130853695766576) (lf 1335429)) (node (lf 3154436131) (lf 138550545711156) (lf 3154436131) (lf 3154436131)) (node (lf 876623) (lf 990866690986631176) (lf 876623) (lf 876623)) (node (lf 69826572574823) (lf 8781343810401557757964) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 25840603750407) (lf 3375473) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304007577741) (lf 9297933715856727310360) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976533143) (lf 1062947928685772826) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 1071941381091704846) (lf 8121131109) (lf 8121131109))) (node (node (lf 120407194837147) (lf 864777999202385950) (lf 120407194837147) (lf 120407194837147)) (node (lf 93696104730989123072213014) (lf 9298239962830412316700) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701855) (lf 14764703795) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711701987074490430) (lf 8117306067439661121562) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 18144022470681) (lf 116558433779736) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341855) (lf 8855274923874838855732) (lf 8523341855) (lf 8523341855)) (node (lf 15369789603) (lf 87970057289736) (lf 15369789603) (lf 15369789603)) (node (lf 3260675) (lf 114359947362336) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 8781650087062056714310) (lf 11074084997)) (node (lf 10920724719606218145828) (lf 16107765872) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5436465167) (lf 806229005090111500) (lf 5436465167) (lf 5436465167)) (node (lf 8855513644349823500462) (lf 8191093036038052151308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5704687641) (lf 3211649) (lf 5704687641) (lf 5704687641)) (node (lf 131403519221927) (lf 1117002668952191000) (lf 131403519221927) (lf 131403519221927)) (node (lf 12691900407449786155032) (lf 891811143516471332) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 974951) (lf 999889283538255886) (lf 974951) (lf 974951))) (node (node (lf 237595) (lf 1008900883859898412) (lf 237595) (lf 237595)) (node (lf 3825639465) (lf 6862972514117985091624) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194702) (lf 15838666860) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841401) (lf 108861986488346) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 106113677910173) (lf 125354795368476) (lf 106113677910173) (lf 106113677910173)) (node (lf 8657575969) (lf 1144024269400817728) (lf 8657575969) (lf 8657575969)) (node (lf 134706081079461) (lf 96766150443016) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326221) (lf 7305703376888051138596) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3178845) (lf 9445732879214366670928) (lf 13355901063)) (node (lf 828759099802157192) (lf 138553766936676) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 184724396580942) (lf 16577036300) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363565) (lf 8707754992490189996044) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429642899) (lf 14228217940) (lf 14429642899) (lf 14429642899)) (node (lf 11216124826914795126824) (lf 8264852999531353325596) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16846151899) (lf 990890336124108848) (lf 16846151899) (lf 16846151899)) (node (lf 16980599019) (lf 1062958370958917646) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682651) (lf 1080966174479351866) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 9371729710346070769708) (lf 16711622825) (lf 16711622825)) (node (lf 6510321745) (lf 8190984947447971807240) (lf 6510321745) (lf 6510321745)) (node (lf 70926621089889) (lf 8707863086577828479002) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 303139) (lf 98967321215016) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1144037464077221984) (lf 581699) (lf 581699)) (node (lf 893035) (lf 8191345235418162102280) (lf 893035) (lf 893035)) (node (lf 3277083) (lf 8781587017975575740452) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900812293645844612) (lf 3359079) (lf 129757271130206) (lf 900812293645844612)) (node (lf 7315234853) (lf 6346391613663047041048) (lf 7315234853) (lf 7315234853)) (node (lf 14698586323) (lf 120958292295694) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 8781650055176219508748) (lf 2023669) (lf 2023669))) (node (node (lf 828750302635278472) (lf 864774700667502616) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466419) (lf 7084387479601361141788) (lf 1466419) (lf 1466419)) (node (lf 139103322218715) (lf 990900781685899334) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224768221) (lf 1071978764487606286) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 17044242358287) (lf 1135030259721961539) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389091357) (lf 9150666019036560490540) (lf 8389091357) (lf 8389091357)) (node (lf 141302345474257) (lf 1152996279987585032) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224751841) (lf 7674638256163890004000) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 125906229436579) (lf 138550008840236) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 9372063014101892137072) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057873125) (lf 720652908340822028) (lf 132507057873125) (lf 132507057873125)) (node (lf 3162411) (lf 8781541988576371720240) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 548869) (lf 3326251) (lf 8781587024572645507120) (lf 548869)) (node (lf 99517413499013) (lf 13423198254) (lf 99517413499013) (lf 99517413499013)) (node (lf 963883583378350214) (lf 806221308240166920) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 139104127639725) (lf 9395355660) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269899) (lf 3178861) (lf 9445804944504986124382) (lf 1269899)) (node (lf 26941055082509) (lf 7822131139562495524888) (lf 26941055082509) (lf 26941055082509)) (node (lf 981902380739747986) (lf 140754065293326) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2056439) (lf 8781713105571002810380) (lf 2056439) (lf 2056439))) (node (node (lf 50031738724379) (lf 1134990678310223896) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532083) (lf 7896071240443822080028) (lf 1532083) (lf 1532083)) (node (lf 123709890928797) (lf 1153030368271532102) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664527069) (lf 1153051255569743886) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014166282395) (lf 1144050654123114616) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389140509) (lf 9297969756748374245422) (lf 8389140509) (lf 8389140509)) (node (lf 1013431976714698912) (lf 8191047997842755108872) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141303956119745) (lf 8781442900588476366880) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1335435) (lf 3277117) (lf 114362497499206) (lf 1335435)) (node (lf 15503532199) (lf 136351925076026) (lf 15503532199) (lf 15503532199)) (node (lf 1794255) (lf 999897532694511624) (lf 1794255) (lf 1794255)) (node (lf 132507192090855) (lf 7674566187574735667212) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1216014783430770703) (lf 3539315) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 129754184654988) (lf 7822230218754297856024) (lf 129754184654988) (lf 129754184654988)) (node (lf 6510272597) (lf 1112497970349654048) (lf 6510272597) (lf 6510272597)) (node (lf 16712114405) (lf 936836688792256526) (lf 16712114405) (lf 16712114405))) (node (node (lf 6862900449933387776138) (lf 1144001176099864606) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023609) (lf 6420223629252828135454) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664121374) (lf 1071977665580089436) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358887615) (lf 9445471640749164757018) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 53330676293663) (lf 138548666662936) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325103) (lf 9298122882434240004148) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 7674584199774221926408) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 8707854082677108604960) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3342667) (lf 8781713137456840015942) (lf 1105927)) (node (lf 92919941079177) (lf 131955623329876) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989263) (lf 806241099718197260) (lf 6375989263) (lf 6375989263)) (node (lf 70926084202605) (lf 7674638245168773726220) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10182981059645553131524) (lf 10470121500) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1071961176731410598) (lf 9371900836136794882072) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8255152219) (lf 11006271524) (lf 8255152219) (lf 8255152219)) (node (lf 2023639) (lf 936845484885409806) (lf 2023639) (lf 2023639))) (node (node (lf 2214830093) (lf 837765197531136046) (lf 2214830093) (lf 2214830093)) (node (lf 3825541145) (lf 1008916278968844328) (lf 3825541145) (lf 3825541145)) (node (lf 9371950412022486253726) (lf 17181335680) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808609) (lf 8191291202118238208026) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 106113677893785) (lf 94568603549726) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744801) (lf 9298167925027583557696) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400242012121219110) (lf 8191246156226359771144) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293455) (lf 8707655926492527198244) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740061028098481635332) (lf 3342685) (lf 9445795929609149972560) (lf 9740061028098481635332)) (node (lf 1342104577880981538) (lf 139654620758136) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 123709085573321) (lf 98416625664014) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191877809) (lf 114358605185036) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143619768329) (lf 16107044931) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783081) (lf 900814493943431196) (lf 106114751783081) (lf 106114751783081)) (node (lf 1810525) (lf 1062947930162167856) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 13959299086) (lf 17114816699) (lf 17114816699))) (node (node (lf 120957017759898) (lf 1135012668542779456) (lf 120957017759898) (lf 120957017759898)) (node (lf 137451705688242) (lf 7822284272944942678060) (lf 137451705688242) (lf 137451705688242)) (node (lf 70925010313249) (lf 693629111150690312) (lf 70925010313249) (lf 70925010313249)) (node (lf 116061638510497148122693696) (lf 8781713113267584204826) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 1351717) (lf 131952670539816) (lf 1351717) (lf 1351717)) (node (lf 15302557896) (lf 9150593984532266614870) (lf 15302557896) (lf 15302557896)) (node (lf 16040943843) (lf 122054918258696) (lf 16040943843) (lf 16040943843)) (node (lf 3178785) (lf 122056797306916) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 8781641067768174051376) (lf 286739)) (node (lf 8412490009117514285188) (lf 131953073193006) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 806234502379896840) (lf 14027399367) (lf 14027399367)) (node (lf 139104127590573) (lf 6493947545257412608012) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 147337511141389) (lf 3309933) (lf 9445804952201567518828) (lf 147337511141389)) (node (lf 59926672416781) (lf 9297870665461944008728) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443482325) (lf 1112485875318915098) (lf 16443482325) (lf 16443482325)) (node (lf 2056419) (lf 738675003700232206) (lf 2056419) (lf 2056419))) (node (node (lf 10404224882845128286226) (lf 837755301926486044) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 466997) (lf 9298023790048298139676) (lf 466997) (lf 466997)) (node (lf 1008927827197329564) (lf 13960110160) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153060609606910172) (lf 7674566195271317061658) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 855771900802187414) (lf 92369177608216) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11658900736126092673052) (lf 9298023799943902789678) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 6913040483) (lf 9445426594857286320136) (lf 6913040483) (lf 6913040483)) (node (lf 9482770506747171569856) (lf 8191246169420499304480) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 872488965) (lf 3440961) (lf 8191345269503022563398) (lf 872488965)) (node (lf 8486285992611741450374) (lf 123158187999296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794187) (lf 16577003528) (lf 1794187) (lf 1794187)) (node (lf 132507192058031) (lf 8707583855704349605900) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 221203) (lf 3187075) (lf 221203) (lf 221203)) (node (lf 3288719375) (lf 8264979098121896673304) (lf 3288719375) (lf 3288719375)) (node (lf 6510272537) (lf 1112511164489383968) (lf 6510272537) (lf 6510272537)) (node (lf 16980549845) (lf 1062937480237678606) (lf 16980549845) (lf 16980549845))) (node (node (lf 8043618172539877081226) (lf 109962438205480) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564839) (lf 8855220868584682405918) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 16577708126) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 8191147086930162090010) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10625612834976808796184) (lf 95667980976156) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325167) (lf 8265006138411358617658) (lf 17114325167) (lf 17114325167)) (node (lf 1603340847750594596) (lf 8707601867903835865096) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3293449) (lf 8781650066171335786528) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 120960238452816) (lf 4764803079)) (node (lf 101716168319113) (lf 138552827412566) (lf 101716168319113) (lf 101716168319113)) (node (lf 14966989007) (lf 1112497969007476748) (lf 14966989007) (lf 14966989007)) (node (lf 70926084202545) (lf 8707655913298387664908) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 2080563219) (lf 11543863340) (lf 2080563219) (lf 2080563219)) (node (lf 62125695688749) (lf 9371909843336049639448) (lf 62125695688749) (lf 62125695688749)) (node (lf 8255135771) (lf 1062947929356861476) (lf 8255135771) (lf 8255135771)) (node (lf 1153058410315284664) (lf 1062946276330831886) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129505521677) (lf 1080959577409585198) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622761) (lf 8265105207707556298792) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329693) (lf 5682227753418909384712) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023611969) (lf 9445669799132769419290) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 864779649745649816) (lf 13423067166) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197630113) (lf 9372026958916594040896) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720846534) (lf 9445624753240890982408) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3227925) (lf 108862657576996) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1188972293469052932) (lf 3277151) (lf 9445732885811436437596) (lf 1188972293469052932)) (node (lf 1417261) (lf 6420169582758764707864) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670280) (lf 98418102239246) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419117745) (lf 8191345237617185357836) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214797321) (lf 702645114081869848) (lf 2214797321) (lf 2214797321)) (node (lf 132504104607917) (lf 7822203199355556839452) (lf 132504104607917) (lf 132504104607917)) (node (lf 68725718556701) (lf 1153018270220443696) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 999920069864292366) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 136352864755832) (lf 1302559) (lf 1302559)) (node (lf 4362559533) (lf 1117002670294368300) (lf 4362559533) (lf 4362559533)) (node (lf 70925010214945) (lf 891787497707782152) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304359002337) (lf 7305649331493499338784) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88255274378863047984037892) (lf 102266124582956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15302557828) (lf 9150666047623862812768) (lf 15302557828) (lf 15302557828)) (node (lf 68727060930667) (lf 129751499767816) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326241) (lf 140748495257636) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 8781650074967428808752) (lf 1106053)) (node (lf 1368103) (lf 105565196386356) (lf 1368103) (lf 1368103)) (node (lf 114362699792520) (lf 891787500996575240) (lf 114362699792520) (lf 114362699792520)) (node (lf 1135037413930598572) (lf 8191048000041778364428) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 94567463469188) (lf 3285391) (lf 94567463469188) (lf 94567463469188)) (node (lf 7315234829) (lf 8264916047727113371672) (lf 7315234829) (lf 7315234829)) (node (lf 5839052823) (lf 999897533902471194) (lf 5839052823) (lf 5839052823)) (node (lf 1859763) (lf 990876586591076366) (lf 1859763) (lf 1859763))) (node (node (lf 10404369013426501148690) (lf 963856091493089308) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 134152768102578) (lf 9298167905236374257692) (lf 134152768102578) (lf 134152768102578)) (node (lf 1826911) (lf 1112519963803762768) (lf 1826911) (lf 1826911)) (node (lf 70927023726687) (lf 6493992588950267789338) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 999903581619609750) (lf 102264782405656) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228341791) (lf 8855446057362144362542) (lf 4228341791) (lf 4228341791)) (node (lf 6913024035) (lf 7674566185375712411656) (lf 6913024035) (lf 6913024035)) (node (lf 3162371) (lf 9445624766435030515744) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 9445723866517553774662) (lf 2483134469)) (node (lf 26940786647049) (lf 139650862661696) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 1112519958971924488) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452495) (lf 7305649320498383061004) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 4228243471) (lf 9298023787849274884120) (lf 4228243471) (lf 4228243471)) (node (lf 8120868889) (lf 16577200160) (lf 8120868889) (lf 8120868889)) (node (lf 16443416757) (lf 891802890870751246) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214830107) (lf 837764098019508268) (lf 2214830107) (lf 2214830107)) (node (lf 2023591) (lf 963880282023968798) (lf 2023591) (lf 2023591)) (node (lf 140202699612375) (lf 1153043562411065438) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881518900173848766) (lf 9445525683944693301274) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10625756967207516225560) (lf 116558702215196) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362543137) (lf 963880284305670208) (lf 4362543137) (lf 4362543137)) (node (lf 130307497681061) (lf 7674638242969750470664) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244301) (lf 8781713116566119088160) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3227993) (lf 122059750096976) (lf 10134560903)) (node (lf 792726454291169416) (lf 136354475212896) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040845519) (lf 1112511163147206668) (lf 16040845519) (lf 16040845519)) (node (lf 62129722499121) (lf 8117459182130410602508) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893319) (lf 12482797626) (lf 10268893319) (lf 10268893319)) (node (lf 62125695672361) (lf 9372062965723380514840) (lf 62125695672361) (lf 62125695672361)) (node (lf 16846135515) (lf 936847140595564592) (lf 16846135515) (lf 16846135515)) (node (lf 8389615675) (lf 990900775847247886) (lf 8389615675) (lf 8389615675))) (node (node (lf 761885) (lf 864793392365174842) (lf 761885) (lf 761885)) (node (lf 12953526425) (lf 9371954888128416448552) (lf 12953526425) (lf 12953526425)) (node (lf 6510338081) (lf 7305541231908302716936) (lf 6510338081) (lf 6510338081)) (node (lf 70926889525345) (lf 8781641055673546145818) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1008911880453079192) (lf 139648580960286) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620231053472) (lf 1117010368754810966) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1925227) (lf 8707800026287440527368) (lf 1925227) (lf 1925227)) (node (lf 3162395) (lf 8117504231320823922724) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110512261243017) (lf 3375461) (lf 8781713149551467921500) (lf 110512261243017)) (node (lf 7315267629) (lf 7895909108658213191704) (lf 7315267629) (lf 7315267629)) (node (lf 131956429430984) (lf 135802974158862) (lf 131956429430984) (lf 131956429430984)) (node (lf 1153054011597390000) (lf 9445723834631716569100) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 87971199107208) (lf 810731500307120152) (lf 87971199107208) (lf 87971199107208)) (node (lf 1080969475564880044) (lf 7896017197248293535772) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12839492372788973043740) (lf 936857586157355078) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389566573) (lf 1153042459476590606) (lf 8389566573) (lf 8389566573))) (node (node (lf 52229017165851) (lf 1080987063388209219) (lf 52229017165851) (lf 52229017165851)) (node (lf 8389091381) (lf 8855446056262632734764) (lf 8389091381) (lf 8389091381)) (node (lf 141302345490641) (lf 9126920200) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358904001) (lf 90170691190816) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 125905424130211) (lf 123156845821996) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027736546106338197510) (lf 9372063005305799114848) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314407980) (lf 9445795890026731372552) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309861) (lf 8191246178216592326704) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 140749300564016) (lf 1138823)) (node (lf 6912598055) (lf 105565599039546) (lf 6912598055) (lf 6912598055)) (node (lf 745539) (lf 990890333439754248) (lf 745539) (lf 745539)) (node (lf 62129856897071) (lf 9445426597056309575692) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 43433863667727) (lf 3441009) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739076749) (lf 900815593186639896) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568553951430) (lf 1071955127940530202) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131061) (lf 1153006175592333326) (lf 8121131061) (lf 8121131061))) (node (node (lf 120407060603027) (lf 109961767116830) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515699) (lf 9372026939125384740892) (lf 1515699) (lf 1515699)) (node (lf 69825364451359) (lf 14765416540) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358985967) (lf 8191093043734633545754) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 35736342749213) (lf 123155503644696) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575611) (lf 9297996781644673400884) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 8707583853505326350344) (lf 15772475619) (lf 15772475619)) (node (lf 3293443) (lf 8707800039481580060704) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122437) (lf 3195211) (lf 9445732873716808532038) (lf 1122437)) (node (lf 10920688686960707141640) (lf 16644636792) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 6375989319) (lf 1112473779751305228) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762365821102) (lf 90169349013516) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10182836931263069306884) (lf 3277185) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 131404458762415) (lf 7896161310237346398232) (lf 131404458762415) (lf 131404458762415)) (node (lf 1549304248956256280) (lf 1112497970618089508) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 974935) (lf 11006148622) (lf 974935) (lf 974935))) (node (node (lf 6241361947) (lf 1035922481624170540) (lf 6241361947) (lf 6241361947)) (node (lf 8120639541) (lf 8264925063722461151272) (lf 8120639541) (lf 8120639541)) (node (lf 8265145767599913156766) (lf 16577822828) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841393) (lf 8707755000186771390490) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 123705863954589) (lf 131951865233436) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862469153) (lf 9371909865326282195008) (lf 70922862469153) (lf 70922862469153)) (node (lf 15906676901) (lf 8707655911099364409352) (lf 15906676901) (lf 15906676901)) (node (lf 3162383) (lf 7674638258362913259556) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3195229) (lf 129756331606096) (lf 13356032135)) (node (lf 3154485283) (lf 136355548954736) (lf 3154485283) (lf 3154485283)) (node (lf 184725470322766) (lf 1062947927746248716) (lf 184725470322766) (lf 184725470322766)) (node (lf 132507192107217) (lf 8781541968785162420236) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546503) (lf 14362435670) (lf 10671546503) (lf 10671546503)) (node (lf 11216124835161333678124) (lf 6862945485923151052828) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14967070875) (lf 999897535378866224) (lf 14967070875) (lf 14967070875)) (node (lf 16980599003) (lf 1071965570347876366) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230797) (lf 1135009370007896122) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622809) (lf 7084387488397454164012) (lf 16711622809) (lf 16711622809)) (node (lf 8657838173) (lf 76974940848136) (lf 8657838173) (lf 8657838173)) (node (lf 70926621089857) (lf 8781650062872800903194) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 6644080675) (lf 102265856147496) (lf 6644080675) (lf 6644080675)) (node (lf 680003) (lf 1135039060915486832) (lf 680003) (lf 680003)) (node (lf 909419) (lf 120955406614536) (lf 909419) (lf 909419)) (node (lf 3293467) (lf 9445669804630327558180) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7379454317793297612932) (lf 3408231) (lf 130856782774366) (lf 7379454317793297612932)) (node (lf 368653) (lf 6641539518842936737816) (lf 368653) (lf 368653)) (node (lf 14295916691) (lf 1466382) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 9445732841830971326476) (lf 2056437) (lf 2056437))) (node (node (lf 101165808427144) (lf 109961364463640) (lf 101165808427144) (lf 101165808427144)) (node (lf 483379) (lf 8264979100320919928860) (lf 483379) (lf 483379)) (node (lf 123709890977949) (lf 999907980940656710) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067180253) (lf 15838576654) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 34636696870927) (lf 1144037459983581280) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362510381) (lf 9372026947921477763116) (lf 4362510381) (lf 4362510381)) (node (lf 123709890896033) (lf 6493947543058389352456) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304224751809) (lf 8117360113933724549152) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 99517413531813) (lf 139649520484396) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 9372081028500401651824) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104396091627) (lf 891789696731037708) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195179) (lf 8117504237917893689392) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p40808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x66c0438085119622d42b981691142231c1be88d48f0f06a40cd8087032214c480888df11b20e8c3c3818f11d2035425888c2a023066c0d4882f11b13e260438cf1864a0c840c7482f810e45e20d4ccf1105e066c043808511963b4c46181a91e6f05a44634ed3810e066c765c0d5031e394e19080f899e704d409c8e4899e320bc1da819b010e02140b78165033d33be23688da905f20bc677857302fe45843a1875511da23a43618b4899df20bc46ec8cb116b021c45a8f2f02e63b2a45ac08702ee05ec748482f8336021c89f81910ae605fc3a188ec8d9b44a44b2435d8d820d74366482d89960604088471d83960f5a1e0c7b3068722bc3eb8217815e04420bfc087010a05fc465916d22d2231c0df816502fe232c8b6808722d2231c0df81910a62237c679850711ba12a425588e91692230a0bfc0871e6e3b4c0c0901902e63e240be817f19e202147298cef22ee15d48088143118e07240e588c311b20d0c1e0882f105a22b445b881d116a0c7410b82b511a20b0c160861b075e1c744765177810e3cdc7698181203205bc217842b0a86426c8b9516d810e45b48bb88d922f30e8c1ec8325031d45de8b68f89010e064479b842f085614ec29e80e1031e0ea48b9c36311a945b68b681bb22e545d608890ab0f6545ce67988e1118612e425a88e911ba1aa436551718972230a8b7c0e122d545b68b488c6a2d711ec25148f3927a250c25c88f2a2d3021c79b80850276394a8b3c3ad05820cd40c75165906e22a43e1453b8336021c0138019003e10ac8b181910a760ec40c78acb11c206b446151639196069c47051619196068c461515f834e23c28aec1a3035a2482483c97b035a241a8adc3ad05814566284819f918e067c4654dfd810e02147158e0d030237f28abc8d911d21d2447651538742454a8aac6c106ba1b3a8a9c22305ce0b028a8c6c10d99453e36086cea2671ab43048708a2371a443864975875e18f24b1d11b12ea26043b08962a237446c899875d12c144ce3af876112e944ae356912aa25b021489650c38ec223625a6c355074a0bc41e9497f92fe2d3211ec23d063a430c3fd497fa26625fa8a6c1571c29426e1d5909aa29723643af88e4a2931b0c36d8730833f067c46c51478a0e059288ec509039644728a2c305069a1ac418b511f8d8a447a4c1c9830eaa1d444b1498393061d7c4b3514391d61d5446c51418ea223aa89fc0870a6a064284dc087060e426a89ec08505de0a9c042802700320bbc3058211054125fe4b4876112fd44ee7e2828b1c7d44e6356870ca26f08441545135834a247218cc305063144ce3a3874912c122860438307114144c636d870aa25f0c141a68316a25b1834153512b8c121c2a894d12912f61d544b051298ea61d844b3419581aa0ec40c7419183220cc40ca512783621ed4892c8b10fd1448e358870c91430e7c1b248839142220a890c6c10d560d4c366511f8b32174a40cc6e70e691e963d28819063921f645b887ca23b021c0428164a23725943b18978a13b0c1c84e4315860a0c5288cc27b04fa393a4c3c985130e1d0c4b251179f8e0a0c71a51158eb6261254dc2830bba17da162c6db0e650b0e161832f05892a5654d84b31529444e0f0822e8fa3225c3e8511189b204a2389c187030a04b418383670d0e0cea189c30506251c3e389867f0e1d443e18386e106d5443636380d908f61282885c6c10d4e2b42884c6ad0e22441e34785c2a20b0c1c1b250ff8d8243fa881c6af0e212b5e3608ad687b71b1411585a10ba103fe33f8691092103de07f832501ed0f5e1ed832107ad440638287950a1a43fe1ae86a90da12ff65e48bf30ebe2fda5fdc321065e09625e5cbcb17f61d0c5fe50fd82c2010c04a50fb86b6096a87cc04121c543de07e818d067543d61e583c50675025e042829f0082025a879c35504b643c619783d2a1df0d64369480980860faa15dc2bb063a2024456881c969f1b045a74b51810a010c04b4b4f86ba1b4a5a6c98712f21d3c4b248bb8532025a405c6bb07361c7415d88bb1142202a5a5c7250aee18fc216853c84bb089c2ea425784ae0c8c12e4ad186ba1b42565c0d501a614fc564c42f00552b0e5648ac31596129c5684b4986be1b4a56bc35f0da12b3e5678b5116aa129c5a64acf959e2d3c2548b4a959f12b42598b4895932afc56484a915812afe25684b3157d2b1e56b8acf09522b1a876c22d0b321742875c6a70d9543a601b8287011a439e16e90e58f6a22c440750e3810a025a870c8af0ff9437e3dc8805912e218a3d0c7a11009437633684748fef21c43fb50db89b61a6a86cc65f0bc2184a86bc8b10ffd435615980a4a1a70294853d0a70ffd434626f8432a19f08dc027806aa19b177c15882688d9f1a9436750cb86b60952419c8af106543263f888b10f51431e32585f4a18b17742fa50c3916e2062860c24d00f942fe07481b0a17b1ff445787b2a177015405250b98cbe42de2288472a16b0294859c41d04d142c63d990af915e1efa856c0f1067542ae45787d6a1531f64853c8b10f81429644788710f75428e3db87f391521fca850c4570c81427e3628227067542761d5909b8dce0da2102c1f7040a00aa84cc35b01b2128c84980fb08a6016c03b8408a12f0d5c0e380f8a12b089c2e8509381b21282848c58f0b8d08060fa82010055) (q (ReplayFast.packedGroup 6 0x107482491a723ce17da8f5c8b1104947a61b191a7071a1ff44578822a34f10748d351e7a1c2221a8f2c5f723c7223444b886323b947862c18964a3bf160c23a51dd891613da8edc03100d1476601a917ca35f46bc6e751d7883a411c72f91592069475681d8e59232e371a8d6d1ad1b99474e04a809900820a8a8e8cf410cc63d0a8e7c4350836198c23a85490afa13d47c651cd92ca41228e5c41d2052452c72a434388360d0a8e4d0f91fa138960a981491c49471e446838d238b225c41351c3851a0a2c72e5143a312450c71251ab90561ef28cac41d087a09cc8ca8edd0bee221c45787d7087a10e476c91ab1d4a0624749813d087a10e476c81891d2605bc8df51c18282023a8d5c1490772222445887e902de46aa8dfc41b042d46f644b87eca3770d0c2fb51b98ffa22bc40643438686221a8dbc8b110bd46d61b18a24a35715ac0da5195887a10ec1398439086a107420d91951dbe3b7476c8ee123421c942fb8ed7111a225c43191ab1d4a15ec2a184df1d2605142ae84f4a357106c8d551b38d8e128a8d8c363145146be82491971cc146b682391971cbd46ae2b29198a353223440284f4a34f0d8c13551a589a6150a8d0c4d30e4a46828d1c4d3234315cc2a1519d8aea46728cfc56f08c946760b084d30a86143c288872b23371abc385519982a213d28cac41d232a17dc44488b1109a464a8cbc02f22f9465621e8edca32715a42325191829a023a8c7c5091469463620e91872075462e0b08094a31310747c99187851a17da8c2c7b5111210742fb8dcb1cba460e017808ca3031194170917fa032214a8bec41d22b945ee36386c30a8d45e636386c30a7945de19586970ba10c361868210a2e700bc03543c1826a0f0467947dd912e1f728b8c6650c7d45b61e0808ea2d31c942a15167807e01fa8b1c05b082210228afc2c10c85457688e808ca2b31be414b8159229717dc8a1d0a5011d44fe4c08864a26b0f1c1e6833aa2530c2c184802aa23b42942fb4fa38aba15ac7d151158aba39ba877c36313dd40664388814a0232154433845d1f13106c2794f0b9e163e242a9855d20dd3e2678590550a964172785c5550ad2157c826409b804a006c04d4ed3a13e0cec204840b044210ac229802b09061282679c035028e022a677c07d00f60d6c07c4989807e0faa4c3c21b2121261601a8091130742942fa498190e2223a2a2c04507d903f61ad80fc8a831514213854092f710a4216853e8c5318c4314843292d3037425048198d860eac40c47358d861cd24b3c30506a20c5a1b2c087060e0d924b2c66308e925864c3896112ce1cf44b449618e921d544c44927930625944c287591301249603489238f7e22bc3d346cd8d9a44a488a897892430c941908198923b450c47449118aea1442487c049120f02343da88b10f5201a2423c847084923b604688df88ba23763de882b10a90d961d483648f570e941e9478586c60504487437b91521eaa0d4c1a911d60dec0bf876d0efb23a43a988e08edb1b0487741a983521df447546d38d821b4a1bdc1a9114210c404288eb11aa1db40de88cb06ee0dec46988cf05420a9c10486110f0a23a446f88dc8edb1db447548df8efa238445088d50206231c0e3917091bb021c798477d914223540e5876d86fa231a0d4c43108561db43be83d70f1206a416188b5874220be160822d0c7106a60ca8ea3086210ac31f81a88edb065475180871e161db40c08f810d9e1df684d8195010e45cc785476d832a3a8c04388cb032220bc29d86cf0e4a06a646882b91f0d06560d488eb032a066c1eb876d032a066c3b886cf11b91db60d488eb0eda06540cd8783105e232a3b6c195033622d43b688c70342067467988e1118615cc3bac35720311db645a819503521db40cd86cf11d61dc41eb476d832a06a488e88ea8d9f10bc2158543226a14f20d6c7c1034f22c44444195832a069c367819b010e10bc0c8842b0a7a03847c488e111b206b407c88c28d9f06a447586cf034e021c0cd81910a623e240ca876d02fe1df4474901111851db639d914f22ad1b3e76981a68a77021c8b341a7832a06a40cd8087010a14ec3b686cf12ce069c48e46cf82fe06a4217842b0eea22d42a388ed0e921b1c8b088e90d9e23aa3bac927124a1d2449186c10d9e45823b6c53b02fe0654217842b0a8622d4490891d0e9e249a29dc195085e10ac8ae819b010e021446e819f0ae605920caccef0352066c46f913f032a23ac3b78960832b066c46f913f035206543b78577116a24920cac1a911d605fc36186cf032a452c47441a7916a25842b88cf302ca24420cac1a90336021c29d876d0eea259c4bd81a7120e06544924cef91be066c89f916111b114ee0cd853b227e06a44758cef12c3066c8ac858c8a7705fc2b6853b12c11b3e1af86cea2bb150c46e5135810e0e8c070818e91fb23f44b0915d120523f689a915f11f944d60d6913491bf14ec46c41a9835223848b1916911be230a8b4c8dd22c606a40cd916891bb066c043819111b9237e0cd8087034a232c1d1818f01c212bc46f516986ae03e4565c0270032007c21580d91595458e0d4819b11c223648b181ad1f12230c3c3c0d501f106a63c381a911b11e1e3c3819b07ad40661ec833101f1404625888de8f0f06a43c388d899e7021c0428cf31c1e053c79647878f0e) (ReplayFast.packedGroup 6 0x10dc70091911d4d45a60258441088610fc21b84350dde45a28f6c5a70be945a663d8ee51dd6134c8b451e7912e1eb28ebc48b09e54756077806ea3a303ac0dc51cf89e6470e8db884ca35f169c8b7c48907dd450e44488b1109925962bb89649a13054c0474d0786ae1f361e8833101f5027e45887cc80974104025809f0df240c267dc33107a1027e04f8cfb009634243798d070afa3b84223903e9a133b74223903a9a0f1bcc68384351a12111c4b28ee09a13341c21a8965207d341e6838447088a3b7a683ced9089240f2653c48f091a4722652c7b9237a06e240ac04507dd128e286848f06cf12348e5409f99f6012c377857109a61444098809f02c2057c1b38edd1f263cfc0b983b9237e1f5c45787e701d606ba1b3c5710dde134c288815f02c2143409884350de60d9c1dc84a31dc23d0c0b991d10ffa373a251c6ef0ae2134c286843509464684392853d0f9f1b1c8b744a38dde15c4269850d0a22058437983670772057c09882cb086a475c021848f091a03ac251816f239d128e8bd853f0946036406e91ae8a2f03ac060436789a615c421a8f971d4a329c22491431f29027e02586ef19f615c4269850d0912144409891c3013e3b7472e808f0f7621c440a83671f260ee48f782de86cf397409891c3011e1ecc45787d70f7621c440a815d1e7e00d405791bf23aa145a04fc6ef0ae2134c28684890a2204c421a86f3194a066c0b18087091e12342198475013e3b846838d0908924724825409f8cc6021c1dc843523ce464401a80eb0f761ed43db8871116222a440a87e90f9e0b7c0d780c102de027c055854318e604bc390872906cd47a629e86c701c2128a8f3cdff0892397a8d7c19b22f614fc2a184a30e421ca4192832d01c61a6c1e888fd0866168c0154ca58de61bbc2b884d30a1a12242888131086a32940ae848d235e05bc4128475082a479c3319044a3cf475c8df80af0fae22bc3d987cb23c6024406080ed1aad478e01a80311aad46be2b884d3059610d48bd853f09460c9419880d9235e0f4c0eb51d586e60e048ea80c723b322a43e751d79d2611247a051d588361edc3ed808f1c22474e0578114a35f10d42b884d30a7e45ec377850d08f6128c06c854308ea1ddc0eb4ca5886a3a946528ca702c61124247848d010e472c7ca518d81da01be018806ea30b0c1c1b34cfb80961bbc8c29029235e1bcc67d918ca3a303a48e7d1bf239b06bc8d6c7d7115e1f9a67dd02d09a615cc286857309a633ec21a8ed5089240ac8a1d1a10e4a450a8c2c04b087a46148d6491189a624428c2d18523111fbe41587eea3974724219516b8d8e45aa8e4c5e90bce1a6a8d7d0290df2408a8d6cedd0df23b5a8cbc3b9036946561b9826aa31b40942238ed4a31310f421c8ed8a30b10f476e843d0876134c02586ef086a1bcc63b8edf1dc215cc8b4d1a10e4a14348a1d16f0a792b961538ae4a26343f48158445204943f621d843920793c3605780be9c4b134c8d091310a85039e04384328097039c0254849810a3892412c57f08e1039e1378285051a47248e1404b8096106c0738825088e3c34424918d21fa40ba424c04b109210d42bc84750096039c42488251e1a11248a186630e1e27f404282cb083a0a8c02080950262056c8b485f71e7e41248f783bb23d145a622488891162203c15782df0776479c8e85143883a106c82390350bee43f60ab91e29e1b02141658e2582c2474a412c41d08363b742fb888d112e218c3df88251dad2126073804b232a107420d90290bee223444b88630f7e408c412c15723b91efe04290fc8a2f027c16f42ff8af645a2073c04b232a10d407382ff0a2e1124223882510921efa63ac72f0a8527fe01e80f3049e020a3dfc2cb054e1efc46789f913fa27c439d870f0afe27dc3b689fb0e8e27fc36d8629074a134c39a4849a32a039c28b8447086a0eec3df4825886a475c3ffc57f0ffb105423847bf85960a9c46789f913fa1efc331903f0e1e0abc26989eb0c5610ca3dfc2cb05860abc4f545179dba47646ff42ffa30a22c44078517232a012c07382ff088e47542bc8449235a10d41dd8965235d145e16f82af05fd112e153910516c51066392863e872b1a9438842ff9dba37fc8cb8d6e81cf39540a991ca809709cc025814901cd098e370836681cf012c0988e25010a46547c58ea52312221c44488af11621efc3fe880f1e1a3654067c03b0129012e1398e25019e0ee48ca841d01ce47bc2fb88871112223445788b1112e1e5c3f4880f104e218c170838d071e0cf415783b9010a106c1b18e93009600ec04a815f1dae158427a40e7877202148ca8435083a106c16f91e9101e203445888af11121ffc412885f0f7e17dc1c68edd20523cfc1b08449088e09a4823918d0016137c050816f0256057c81984f50ace15248e640cfa32a3e2c7529189089222244468f951162225c4078863239e3e5c1dd914280970e5417f821918ea35bc13182b100963b642ab80ef0371012e20c851708962124456881d063a012c07381af019e00c400a4f0d9e1a450e15782de9e1b01242238f8f08923e541dd8f970e4a15dc2238f8f086a0abc8d380a11e1a05bc26f85429c4b38948e19143077247b4458880f05be10748f785f7111e21c43dd808f055e37fa8f7c2af1db947b620e88890f6a17dc0478e5ca3cf))) (q (ReplayFast.packedGroup 6 0x209e459882690e322cc43c47e3916e1f8a434c871118120a6438882890b7225c45f4859912e21623cdc8a90f35215e4548856906f22a441b481d915e20723cbc8af0f2d21164578892908722bc434467b914e19ea420c8a50cf5134642d84d0884b210c212483f9082109241ec83f0849207e4228424903b20f4212431d903e0c7240dc81d06391e7640d831c802b1e7400a47998f3200523d1c7a300291e7e3cf80148f371e6c00a47978f2e0052929c087032145de0ad8094a177110c85d4969890625a2162c6c305892d363bb8b4ca223021c8884b498d822d22875c6c121d52b463608ad0a1db1b14876425d8d8a0972095c0870255049e0438126825b021c096412f810e04ba398c6c30e610dae183836a8e731b0c39c47338d861cca094c0870251026604280988127021404946d18d821b42365c6c10d951cde361873681730c2c05c4317860a0c5a2e9c6c50ba5173e36285cea12b1b1484a45d18d8a17422eac6c50ba9079618481e4812b021404a50938d8e424a24fc6c7093d128636384a0894b1b1c252468d8d1a45da928c4890a1d21be44b886ea2eb04ec05791750121493e02d803d049a4936208807ca49703b4924c02f009201a43da87a8a48f011424792458b820fba921c4550865483e26b920ea483125421283f5107e22c441a489990e2226291fc41707d548f62ee828313091ed645887b487930f2491b40cd80aa0f743d487c1106a01a403580a3014a0fd40668399043248c23dac7b5247548de02b9236a4770a0c046523987860afc17c523780b20cea8c5c085231548d6141808ea46717643125231a2e601a411ec347047948be1418090a45b115c29f522b88ae134c2ba853e810700c404140cf810a05840675229895601a2913c0ed10aa489603487b190561ec23dec7bd1056215422f5223806a2134903808aa44300bc90fc08b0f6a22c43d4808381da01a2040c081002e020a90ec6ad0e15486e2be8474a4331be427a5217809e45ca90ac0ef0ac206e210ac04f1c29083610a801d0419484e3568710a42311f4272520f89aa1a6a906c00f022944c6898843f0882416a8f9d13f0bf1479e32b90409e1f3c3c0a691f29e1f389c0a08f0e90631e843ef4821863a20c441043958f220e543c947d991621f623f6d1e70fd9482e1aa83d0a24b1fb48f3806890bf449442f52098f52481e45887b4a40b080c12b520381de03dc4d15201806238528ffc04507d53a5e0ab813d1d2d47f6269850ea3f712d427b51f98dca1cd28f2c6f90bed439687282e0a377439416f4b0787462c1c0cb41f583ea09521b4c30707520da2788c7b511621ea470a444b86c6112a70ac0ef00d13836706814d026e054470a4e0d9e2205640a28e0c9e2338a40a08f1090c7107420d86f910c5467634785e90ba6190a8b6ca37145e1d1c5194b07864a0f423ebc6f30df23bda1a1c7d7018222bc3e540bd87720b7a025c0bd0096110c21f84371dca3ba458381891d2a04f421b8443087e3b940c48e9502de0a3420e841b068646ec7714343886e110c21f8ee522da062474a816f051a10740b08343122145b60c48e9502de0a348b68e00960f012c2208443086e3bac21f8ee5017a10d458381531c0246740ab8ee2960f012c22184371dd20a342208eeb087e3b9405e8435083a106c5838e01233a3b8c37c91e4a3eb0eec1c6519da3424672583c28d083a2c1c8ac8ee2960f10d420e91a1160e3bb28ddc6f9237522064568880a2db106c8b651a982a6055c73148179056205a8c7c1d503a20d5c1e94b078de6452a45ec0e50181228e37784a2911311ec34d43438dde0d0c2fb4863a35217da413c8a30cf502f6025843f086e415c02580bd117906ce8fa8114817b06cc0258443086e107420d828d160e0ee48c7816f1dc61be40a885f71112223445888970fd2209c431838f017a13da8fbc3631b0502f605e81aea31f0ee41468441088610dc21a841d083605247718eeb0df217dc4468897104e218c1c684f50a92159c77687250a86137c8fd516986c63d3a63dc02304152c1e14681b3009610dc20e8f990df217dc446889710c6012c21b81b31f32055c025843703663e6420d91dc836731ec8c7858b009606cc45ec443086e3ba20d9c04b18f645a48c782cb07ae47e41dc84d30a92110c21b841d051a3bb437985f71112223445888970fd222f4413876923ee14c40a491f702de15241c681b323fa12c458351f7829202148fb838ca3fb057c8fdc3631d2947e622184371d4d47d6007826ca31f012c63d8437087e15cc2218ee4a2d3110c21b82cb22d215cc1eb8e011dd23a9c776814d077226d4379918ea3e704dc7095169888610fc21b8ee498f7012c2218437059610748b483d723e63ba47538eed051a0ee437985f7111a225c4138149087e10dc2218ee509a611047758c7918f6021421a838d06c20d8c8fa8e94a3ef0d841b18e9502be04aa8fac15f161e04b42878433016e1abc8e451f3888610dc20e8e011dd23a9c776828f0de644748c851f18de647be2fb888f911e21c43dd8d08a2d3012c22184371dd2012c2208443087e10dc21a841d051a45a42fb8887111a22bc44b87d7104e47bc0428c7b18f23b947758ea709a646841dc816f029246fc1c68e9506c2057c0968511016e1c0c8e551ef883a0a348b485f7111e21c43dd804b0886) (q (ReplayFast.packedGroup 6 0x1f7400a48938086224a9f1c22b0b4207929f0c0e10949431e2ec90c6a7bf1ab42e153dd888a20729edc7d510cd4f6625581b0a7af120c8d952f78aa24bda9e8d3d104294f5610a804f256710fc24a92b2a7a7134c28653d18f52481c93953cf805e4e3c10a53cd83c20cea9e5c1770996044299dc147267638529e4c04509c6138494683eea78f0a6c10653c5a6e610ca9e1c4c902e604449e0d1ad03613c460248f10a77f13240b992d502214ef6011821084831e943fd8240a777472496245178916145a9dcd0a7014d4ede0b780a2a76b05ec2ab93b3a7424ec60d893afa37a1f129d6c7a7215e4e829d5c03d00f54ea602f833aa743111c9d053a781ee262a9d2c173237e028a9d1c0af01814e860bd80a2a73f03dc4cd539d80aa110c0b981352163028c858808aa7371784962c08725894e66289812d272f0ea4131539581ee03a44c553938b7e4c029c8c0ef24ed4e3e3d4938da40e33ca9c5c37b1c294e262a784f0a16b0abc0ee90b4a70f00ec04a53858f421e7a05dc1dd04e207b405d879aa7070a7c0208092a7031784921537f853a02629bec7d10f714dee8ec87daa6f30a1c04648b3830222ca9bbc6ab062d22de2238181014d092645b8248a6eb160428853738bca4dc62f1869aa6df1ad418c536d831204a29b5c0af027620b29b4c20b041e16f418b53678cd61c1430a536587ee0ab42e2863ca6c70abc85d87c1240e09d49405361807e16fc14d824d07de083410786b7004601e40798316a6bf20dc430535da0320b729adc49507e94d6613d929d8bbe077494e5357a41e1a6c2f28432a6ab177c41e53539246019a99bc447266d4d4612b89e2a69f00a4107534d8b7e47fa9a5c353062d4d261fb916521754d1e903934584ea02329a1c27b23054d06270869aa6730124017844926714cfe383920f0865085e09d8216a67b013c90fc02f02aa487a912d22510754cee904808aa603178414d9300a6730ae493080ed12494cde0c080a2a66b09ec8c187b3215e4992999d0910f6548fe02285bf247d4cc61978254a65f1e843e9532d90d61492995c49514714ca641a920701214b8601f92e0a64f1c1430850998f761ecc3d090af21314c9620885bf13113b4e01b81dd012242f486648b78cc211542f0805b007e104497083e900fa101c07980f1221a3b4c39782bf0c7d092602d803f08224b844c483e900fa16d412485d1116d4c8e71287c1240e023a990c797263101b611b80ed00d94c7e1a786b7062d4c7614e8b50a6371bbc30853198f66024298bc0450b7e0fba98ac5c507ed4c4e3ca879326231b6c39c530f87561b9c39c530d8b321742985d0b324c149962249264910710a4309431d91060c72984c25713b14c1e3db837b23194c1623d84a0a6071784980c6610c254bfe01d90e2a547112495152fd8fba109297dc6b712cd4be62648114a5ef130c27950ad81e642b2963c4c3258d4bd68d5808a916f22dc20552f38d6e259c03c52f18a4a4bbe4378838a5db16ec30b86af07dd4bae357870ca5d3185c28583eea5cf002c05052e580820a6404952e388fe02e2970c41125bf016c03d52dd8e4a14f296dc0af027e044296cc6eb06d1037e06d80df00554b5e85780a2a5ab1f743e280a2a5a71f0405152d18dde17e2967c0a9214e09a2966c16101314b2e37886550bf54b260ee8268a58f152c27952c588ae4342961c3e925831acc2e152bf80b600aa95ec42d05fd4aee05c802aa57319142fa52b78de219542fb52b5a21a101a937c277055e49bc3e080a4a4df435c2ee82af24de20f23d1c5dd03ba1e8c42352b38f4e20cc1fa52b1855e434c92b52af903a221a956d2a904d14aae91b8078a553201c42352a780860252952c26f16a14a8e02490d4a5431ce43c6529f879e075a94ec2b904d14a6e3d9808ea533190c2a083f98b8a124c1fc5297855e028294ac4c902254a4e1e7866505f14a462fb928f884613d2946c5b90b821a6a945c4df05fd4a263928790a50f1c9c942c0f104a14a0e01f924d80b64932940c155011d49fe40d88b8a4fb42ac26481150022207293dc48b09f149e626491d2a4ef0124034527586c209b21e4c3c3079149ce017808aa4e3125487e526f802609a2936c049014549ae1479182a4d30a3c684526788aa101a932c04924c70ae405252618092029292fc7c124bb481c684525b811a00040525259855e029a92bc5dd24ab0abc13552318dce0eac8c251e1856642ea8d0c181105a467600480a2a2eb17641598624a26315d426984570a8509461248251067543f602a83f4a1ef01141075099814a002c1345091a15e389615790ba98eb124c1fa4b4ba15e2afe0248987855e02924b2c02f24611c4e04387129183115c71248bf81aa43da45dc687233922de23d9098916700d48ba48b1886e117a457c457169522b622891e09153115c4b242ff88ae0bfa453c45718e9229635e8986912f09c488c4893810a22ea43dc4b9157d1b2635e90908b931af42e445c78d7a171a35cc6b90d911c6e35d871a8e331aec38c43f987ba0fe21f9c3dd07e50fde1ee83f687eb0f741fa4263860e098a43cd131086e43f243ac4572341206e456881a905722b443d47a390561e8a403c82b100d1fe641587f88fc320ac3f047d590561f523e4c82b0f9120f6458883c8f3322c43cc47f191621fc2268c87509a1) (ReplayFast.packedGroup 6 0x57ca50558380924cea231c56908c556060a091a0aaff010c1f74b7196f212dc5b8557d8ada06e2abdc45d04de5142abcd1bd2aef214422e557591be022aab9c049010555c60748a71862229c2ab7d46300dd55b61ab83d4aad703648d9556990e222aaab3c9c1136e12a44dc5565809210f4a48d49100d14ef600b93bcaac7113c23855618876557e328845eaabb0124483c02f120d556e4e084b31375556621b95578ad61172aaac0290421554e2ad845caaa34ef403c554f807e0fbaaa6c4932a97110c87e5549887a1172aa3c18124d955160a982910121550e28286af0e1151168d994450941550603b8416aa7f1284255553da51a2052a9dc29b296954e6024948700d554de21c855308b93f1e05780351f8e0452a9ad09d0c7d035e06a819881a7035c069802aaa6710f40525531887a249602489250149303e6358049181d54be425845ea34342ac8578447234154b63ee8850aa571974a5a5529809201546ab552780aa52daa92c0dd00553f1e3ee87b901212f5e36286c30c852f5614582911f8d2af65ea8bd7157612b455e4bd7896212bc5ec4bd597aa2ae425c8bd6aa47015422180a8aa43154ca8fc43908c5547621e845eaa3710b434fc65d0c210cfe34f833eaa3310f47625517885a109ca8ac6c50d8618e2a89c055009236d2a88c0332a1f0124035550d80ba1022a85c049296d515e32b94b697cf10bc1968be580c244a25f1c2df00964064a2b4be185be513485d4ac3916e21ee854882c89572b0c43d8be1095e12ac5f24be197c612d45f3487b896e21ec2588be0aa131144331846eaa0f122ca7c55058bb210ec40e55038cae1182a80c5ef10394b5e02492d70f6545c63929170a9ff0a3c32585f6a9fb05bc29f54fb8286132408854f982aa5344a7bd0df09e553d6426845ea9e72134a7454f1898610e441e54efa4c23afaa76c05507ed25964b29182a9d715ac7bb54e98aba1172973c277055e0b7c407880d21ae42bc9739418a74b04cc9d254d9a40e42bca6c808aa9cf00eca0154e58036025288ed11d0121538e0ae9110a9c3137c0c4853ea5b7132496d54df89164b1aa6ec41308e1536e46e846092cb00bc0249261014645cc034839901960b3410c8964a9b3000405154d78bba09b2a6ac84d29a7481ca68c03502aa022aa67c04f07e9533639b8731064219fc8a854cb89be04aa36fc6dd0dbe10ca38cc39b0e31532600b80230425531e158826aa98b0584287510ba21643fc1f654c38f261e443528ad0a98315fc23a54bf9f623ed43788fa4a97b18a439954bb8d62259aa5cc657116152de21e845f28da0292a5ac5e10c2952ce36d8734a963134ca57c457086552b601b82950119428639290a0a9571bbc28654a9903a221c2fb54a7885225ec29e83b10e6552962f08610a7334e6409454a382ba528626c850ea93f15cc96e538da71a2132a4ec56b29223852a4dc8dd28cd52668d59010a92f00bca4ac14f011551c60179470a92710dc2b582152923518c22e548f82c24dfaa46c36109b204b2a45c37b010552260278082a5bb115c96e5487a5ae1e9a93ad0d7240e1774141883d011a130400292750259041e86b92070bba0a0c41e808f011a041c002826ca90b1094a41c80509e14dc630c86130dba4dc29b6c4df26d952068a2820ca8ff0a6c17d532184f60774990547d806a04ec057808b0f661edc41991d927eb0fd49f784af01810c3696384c327e9031618680c4a8e302349039471109a1172a3dc50d28f317942f1848f28ef123434d5471809e1ecc3db883306f651c2a3ac1dd0f31489e0189226a8e703b4060547180d212bc1fa546f879e0beaa36c7c910a951ae05784c90f454b4e05792d2a8d305cc05154678aca11723fcc7f911215196425845aa8c71ec442a546181561e6299dc02f2675517e382850ca78f16fc9e341ef83ba07baa2ec837109d516e8e184f8a8b32604a2bc85308bd515601785f5214a0232a29c8b128a32374046544f899220f29c5c0312715497622f925d10995136857880ca89716742cc802b081610242298968a893002ca0c544788a64432a22c4530811510e8579424a883008403f543f89be065aa1ec27708864ac2a1dc5e10c7d50e63e48846a86f0fa4203848d09414bf697e8114a86b105c4045433a19207baa18c03327a950be2d3880885eb08c417a535588824d52a16c5990d3550ae26e84db27ed4abe2ee8277255e17d2a14c22903c9509e2ee881ca84b015422180a2907f20dc41f5423834e1fa2a10c7c927414fa607793e8a83f177441e541d88aa472aa0dc2b3014d50662ee827704d1505e2ee8268a72f04b49cb8128a82b00eca0250d588924352a09c6f10ace13e2a08d0af281d0cfe19f86b8a81f0ae485d540ba8160302a06c5110a1e1abc36e869aa817002403446e7815e4f2a1d5c6e707561ccaa04d26d27161f0aa03c4d9032e0ea409650d38572434c94e540582be0252a01c29d21c5500642c8838a7ff11ec24853fd81fe17aa967c2b9259d4ece0bd855127654fee40292f6a7f3138c27093f78b6a16ec34d53f5900a10929f9d2f727421f2443353f1a53a429c85d53a58062012470a87a90f4e1f6485793a4a65b1f6499653ef894e0fd29f6c17324d94fae074803112494fa602493b4a7cf057c95353e5906e1f6a969c3dd00aa05cc3cc92d2802b)))) (q (q (ReplayFast.packedGroup 6 0x5b7e02183e8adbb03648b549698d8e25a21aec6a706b95b6e2148614adb3177c1364a3794ce28dc3aa8a68adaf136492156d580b6104c86056d3889e15e486e56d1889a104c23956cf89b2057428856cd877e0b7ab65c3a1058d5b2642696c78ad65522b62c4c30a495b0e0b7812ead831e6c3e1497592ea18e2b21c03d2c855afe2268413104948de91b807aad7b166484a56bb8fa21eb404156b989a615d428756b78ac61182b5ad1d90fd55ace07480bead6310444c456af882a2622b56c57d08dd4a1621b83f684a3094403d928500f9094602c8057215a094404056ab892a2cdab54c0090fd2027c06056a78aae125421f8524ad4b15c423a56a38f823892860c03d21815a86afa969f91ba5842b4ec84d2d3710f4a7456998ad657aab4bc44d080d54b6aa9952d2d0d5a560b392a6ad270a8c5a855918076016c22684132b215a462298432a893212c857884d21ae0abca248986ad1f1fcc4005229a4520fd2b46d41f109913f627e8432ad1710e42a6845caaa710e4aa9568980924e829d6c049275a3852b43c1330dcd5a1614f8616ad0740443d887d528154e8e09993a2ad03267c2588a4aacff1aa4365567dac561e9a8e5c48d09f6472ab3dc43b0c92117aa38c283086e51c23dac43b08be1ed442642f5855a0bd2b3cc667216d59de1ee84c3087e2072b3ac5a707cd59ce027935aace3522c3db566f898613daabbc4f308722014abb566da8c64632a4cc55d29a205542459498a9e7481ca79566b881e113423956698cda11cab33c03f08220fa296cc0332b91049609292d8a19343240f65665846e09c40248033216a01aab31c131276559860179390acbf10f4a33565d888e028a85ac7a7215e1ea486b90b4a1670abc8598986acb7113c23a5659828e4fa2b2bc57f08ed57f602495fd21a9595623d849eaca7105423953dd89864f72b28c667082a42daaf8c44f2be1585605796148c830704ab6463b8c8210a431d52fd86c6177c97e535b887e4d6ab27c0d901f1451e04380851c191ae60438085228d0d2634e83490d715936218842b105e0b0ab25c0e1033105fe16c875f02fd0e9e1d382c0ac93021c882836b064219fc36856478efe0d648a74e8d86c63a32b22c27d1c5d590e126820eac831a94365563f810e021474f813b1c1552ee04394baac7b0ebc39b563b874e18fab1cc027003244845a78210ac6f10f496bd2d724e558d6043910ea8d700e4a35563382720282b18d0e1215648361358267084648329dcc44927724a72aeac4492ba958be85181f2aa771984a9d534b8d564d2ab16c05100a6206a985c3a307a923f63d990af0f761e8498543538336494c47e431586a61aac18a562b88864d92b14c6672981589e35b912eac4b09ec4765623885e15fc28754bb874e44123d5c087010a058c0e487ab02d54c8e13a93228f5710bc1a8831729761adc286477386b21dcc3d547cd86ae071c3e656218ad61944232561f8d522b5ab0ec22d058d1ca6394818d0a85586e19884a0ac332d245a78080ac2f1f244395615830220b48549522ab8713241b195c31062531ab09d0fd109558460a7808eac1f0b741a082deac1b00d49a2409382be024aab4c55d08c116b62d695690d71582e0ee90cca6f300dc9bc5347a68e2132b04cb4b1095581e0469207109a5582b01c4d3089e580ab02c237050e0b82b01c5710a8557e695182b32bf15806857952eabff0124afed48b0f85551e2239546abf7261cafcd44d05b957de8e494b0abeb159423055f38772054490a50bf829642fa57bc3bb15ed531e2ef94c6abe315e423855ef855e0b72af6c351062557ae07581b0abab575405255e98ad6116aaf3c3630bbe49f20d1c0af013e1f648f580bf021e068c1c555e5891612eaaf1c0af2bc31324ae155dfa38613d2a04c0492811577642b884e82f301440bc80a2abb71aac4b35487a90e01a20e9c16f01ca074aaecc0492401476e02491daabaf1d3c5dd55d58f8e226431255d380460f6c204489b900e226aae8c44d0826016c20455cf8b32173a85ec27b26b242f494055cd909a481caa255cb86222872ae4c43d0092117ca31806aa7174e2c42752638f4e42bc9314af78dea0e32210c49515ed107e20f80110842570c1b195c78fbe57163d0826cab870d8c0a28114814305cc0da87e90fce1f6485780a70142106c0048110ab8302cc0c28128ab7f0d3c18955bd82a2465aaddc24703c2082aadcd0df011d536ea6d94d0ab6f1534a8f55b5857254c2ad9c03f07d956c637c85d9223956be1a880fa8b93086c2c785c8ab5b10ec3248460a1fb110c87e55ab8ad603bcab248b98876117a38dc8b90e354d9602a90af10664d9405244258bba0a041b18425103e1f743d08115001e535aa10d27100aa508441d55a9899204e408855a782a215442619218ab4b053404855a384ee195c2ee8461228617d2ad0c56908b953f620783e6a1fb20cc857805521fa028c24994fc87ef013c1fb559f8ae211c2acec28f011955f61df957cab3716d42dd9599a41e1432acbc41d052a17d29e8c02f029e4f42acac0ef1335564e20783e8ab2301ec2038cef81b233baac7c4f525eb4bd4433558d816e121aac5c5770cd211baac4c6af092155be2b580ef2ade1192a2fc4d30ae6517aa7bd4f7011d561e0179564a75301749d45585806a022c46e88b0a943) (q (ReplayFast.packedGroup 6 0x44e0878113001e60be211826cab53092c122833aa33b05cc8ce95a8ad2f016c2099696b05b10dc22e582b80124d6a032c1ed0012019405f582586466092c14c7a904be1e62c13c36330415f6622785712fb1609619082c8b047012493080a304320e643d247138e2604a2c10c41b083a06cac0fc1771d292fa624a85550e2e2fa2c0ec43b1df9606e4269556b033110c21e8fc8b02f3c4404542f5887a0bd2c0ac6f509f147f6223948696af15c48fe41ab84f63de20d0c1a10356521a5a9d51d0c8a0bd6a8782f524c12d165a98b570e9a2d12c09c17b28495dee2e2977ab0230e9431f53658886115c9b256c9a40e5b22c07c3050612082ac06c16f2849602e85d861f29d95e360b7978cb01304b405b869ab00f453c8a886a90a255e661829798b00b0dec9c841a5811a481c42687b3215e10f4487926d034a5522c01c5732511600614193d8afff0504bfec36329ae003c08757fb887a2134425884f240e42bc1bd927324da067493b519f8ca6467abfcd207109a5baabfbc71522da1d243a78a56afeb142c38857f382d60762bf8c15902823d12bf7d31329862b4433f8738afdb139421957eb879e19bc17b57e990a659eabafc6f12ebd5f9e40284f6afcb016c2054c2d985e30b419d57e394b2072c51a57e18afe1442a43c049290d5f7e361863aafbb130c278562988a258a2bedc42309e15f6626990fcafab191c2ec97d4afaf194cbe557d58de64572be9c5690ca6116abafc6472ebd5f461fe84aaaf9f1b043618792af9b50947e757cb887a5142be4c66f2f755f1e0ae8e98af8b1c543c857c38bb219242fb57c18bb219242fa57bf8572426684c808caf7b4d0409757bb8b0611dabcbc08d0f761ecc3d090af2f2d5ee63e1883724e15e5ebcb80a4af6f05bca9157b582de0752bd9c15d03b1512e0ac944aaf630afc393863a85e70aa417957af86c60504b189318af5b0c8c07d57ab8afa542235dc6bb0d7a1882914c04f24514f4e2b893d2af5304ec04556eb8ca6464a9ecc6492dd5129e2ab974683b7129c9ec40c5801e076c06257a7826a06c2bd2c3632c6146962ba91a4af470574b8e4263873e098abd0c1550de24472bcfc64b20c15c66b8c87baaf3b19142fd579b877e06e2b66c6552d99540626c812ea1cf540427a44d1a1ce5672058c0b1015e1342bccc34d06755e5e0059416af2b03b409f80c0af2715d426988a6a98f0d8ca63579185464b32bc7c0fb03ad5e362498546af175484a2e935aaf13450c22d5787851a1be42fd57858562177c0ee92acaf071be40a284f4ade71dc41624515a5f60c5c358851481e700f407996f2af03450c2fd577f87420f4a786c13701d20c4478653dd8bb24f727d0c3bb1f415cde37c885e8dcf04dc37391ad2e6d4f2e3ec93caa39b05dc8e69686aefb1e241eb5725877252a6075972490830a3437c94a8902746f44094737874a1cda268c4d110815cce1409732aef70ab431d57798e0657dabbbc4332eeb1ba41b557738b9a10323b4c3bf0de21da2bb8d6871e415dbe0ee976d862207b2bb5c1e30b49461e2ee9186aeb70ee4bad576984e64332bb3c13703715d962ae8464a38f0eec8e3438d86c20e32bb1c28d2ec31be4bafc5d90bed4a4614686f902a24a42baec72b0dd95d6e158827305bd2296023920090ff209c43f88a4aeb3132c2125757a1c2506297ec4cb25f95d5639285730f255d4e182830904215d4621b84391fed5d3e2b29008ae9b000cad4517f88be45fc16e574b866a0c8c07c5749849e091c19d5747892a5c8a05ec28d01795cde0bb9736ae8b177413e92c8ae332264b8c57438992051421257418c924072b9fc653203d5cf63289088ae77156c7d157198bbe5c62b9cc56b1c555cde09b9196ae630a244c085dd2e624312b9ac28d23c95cce37985f6a18b09dc86257318f421fdc0f782d325915cae264972a90bf06e442f84f8ae5f0ac431254a98bb2192ca5451c7851a195437991c70bed5cb600780c6ae5704e427940d581aa02cc8885729816604bab93c15f09b2144ab92c14903710d0e0749687026602bc1a1572382ee132c2925721834e203ab8fc13708495c7626c812aae37503421957198562188ab8bc3a307a15c560a681b4a69f006c9a75713860a0c24109571181123832b87c4c9028613d2b86c42d0c295c2e0ac8fa8ae1310ec3268462a8a3514422f5707887610dc7ca4faf9f7615647d7570582aa3e92b81c6c508194bde0a792f6ae031844216850cadff09ec7bb56fd9b065a1c6e956fb88725be6265881cadef13242618f46adeb0c2c183812cade7093c03c534189c64d02a8fc55b2a3d5bc62168616addf2134adb54c9a9925bb63588316add7023421d87bcadd31b1c070833aadcf1c5c53155e78b0a0752ad8c1452bcd512e14b95b08d131a24a255321806e4c82969c44325a54efe09c93bea78704e49e152b184ee4ac285ac2712169496e21e925aa7730ae49dc55c384e6570aa10c443284158e621b94669167132c4594fc782763f1aa1ec05528793b4e13a8ed2a2eb192c8ba4729a1d658e220fc57b0e51004e009841ea4e3110c93856e5805e56928e0c29723812f9e1958be6adc719bc90d525784ee495a457c663115d19061d18640ab7700f4add54ed888653b2a6ec44d29b9562e227958aadc31aa4368528b83124a2a93cc13f24f1) (ReplayFast.packedGroup 6 0x232a484c08730c50e261c489cb010a30f4c2689093192021401d92bf215e10f4183830b01464e840b78aaf184f32445878cfe955f10f485780a302de4e84042803b257e2abc2b283dd184e327464a884d236e069c2ee926ca7170a64656526da1c609bc37c98690bf233f624485a72afd309e183830b025e130426f881d0bba34c2557ccfd00aa2abca124909b09a42bc61e8389087a242460f8049155e49b2484c9cb187a6134042843d0d261a1418f8309065a0c2c9c580f50e22242402398b8921342bc183830b01464e840b7812f0982137c6138d310bba1be4074890910394e2e1c48c0d00924e2cb2f584d987a212cb2f8d1eb04f0774b7ac03930993256b2f8c94987b272c1c498b51935272e1c4843d187a632c043943f0262272c3f39698a33b4674425965ea3ab00ec95f45efa36e10f42b28139099257d441e85ef09e931ae42596c6980f1f148de89c782665a621c4c329065a04040c789c685f732cc6718329065a0e24b7a8101031e0bec61d89c782e6271a4e5d0af180d271e1b189ca85f7271c09a8c6b181649cc903884d0f7246f43db837b0f6642ac3dd87a10ad647540778465304e08c40dc864504de0bea635c135315e31ac01b827b01161eec3dc9207109a1e843ee856b304f609c22e49cb860e272a4e3c13506520cb4080818f138e09bcb64808e938f05cc21e813519e61ecc85790ab014e028c004810f04c2271a8ced0af21564672b7ac389196662ccb7a98cb19e6481c42698cd192a597c63358cd82da50fac65c16f060e0c2c61d8c3d02f604bc26f8c54adeb5bd461d8c3d18a610f40438c0702966332603d26d0146301cc64c04730c55bd60a398caa87f0ca419683070616049ca1f96f4b16732cc1c48329065a0c1c18598b3010e629c26c8131025e05bc0cb939b319230ecc65ccf331961ee2c64c43d3192318415c80a7319b1f14c65d1bd2d31632621e8cf32c6e1ecc85780a70146011cc3182b9186962ce1958329063e0cb419d944318cd62be14d8caca8875b2467953eba8861eca64bc309060a16fc1094b2b805e56aa1c4ccb30712338a559c363132d2abe9d0816f318d14261b18b2a87130e2421e8c7e8713010c0429129008e0a7404c94e7060e0c2c1c48c0b0a1230340af8c1f2cbe212c85788a5a742028cc578c268a13302c1968329063e0c1c0808173031e03d41b180eb15010e2619694e7008602148948047053a026418f8307060a229464b8c67316631f407a80ef06c615ac5498aa3155e0e242848ab2992f057cc598c7c914b0cac19694e7008602148948061008e0a7404c93eb24da4fb49d080a502de22941bd884f2cbe631c0af8c9709a60ae49c08c9eb18f0c1c1858c95161e346a452c043010a22929f5c043010a44a402393eab18b1be452455cb8df2572ac22c37d29ad2d4e017843d0f661edc90390af06f621345a94cad849a6112644c13102aa04ec65698a71911630e22e945d2ce56306429845cb17f170c1f758bd882e266ac5dc31106c62852c5cc043005562de074898c914b22948945575806a55d246fc8df24e54afe184830b257d62d60af98a6b1674e2ca3358b1806256aac57c16f161f137c0974afd961e0ddc57e58ada44e1172c55c0eb132962a65118a1906da28bac53c4d92de9629685595e0b1474dc43838618aa0b0034a8252d18b4e4b4428658a18fce06c21f6c5a709120fb2c4fd0ab0502609cad8586982a261a2c4ec6e30d35494626984930a62494425d589b8b3e1742310c621108a2172c4cd34f0251625e0b797fcb12b26044299568a1bf437c27c53d9805e4f62b4fd69f28cd624e12e95cf07b6083ac48c29527b11fe63fc81f2addf53c4b77588fa63a36baa32c56528c95b660ee96d8b11b1224b6f451586a21452c45c04f01da241ac3dc66b30f56226382829b0b7e19ac30c54aba48e01141f785a70b7217cc90794aab10f1594a6d58858c9237bac41c3f1247d620637784f8b0ff1c14b80587d8106518cb3d587b8e0a1862990c0af264161e690785730a1a1e4424687210d352a9655283190b761adc1f358778a161842c3ac56f0c9a1192c39c441092a59cc38b883910de148a904d6e524124802b6cc0af06c61e6c40096d8b0e309e4c3642fb876a0beac37c9ed2bda2642c36c3632db120fe1ee84c3107e59cac35c15730d31be427c55cd8d620c6293fd0d7000a505a1dbc3b724fd4cbe01b95cd2a6d4cb6c2a932f29ad21ce4399686842f132c9968216aab333cc903884d2ab1619e903884d2aa561960aa9281187f30fc3dc5863807e44a2c30c427025d617e41891d2ae47166c2f5867f0b8521ceb9187e110e561769c68f76974b0c445d2581bb0360232c2dc5a72a9d4d9e2149366b0b3169c244954eb0af1a4438558558072052418880beb0a7036425256d983ba5b62c28c4cb027a613e1b195c783ba177c13c95c723a5613618881f2b09710ec9c6581ba40e606a9c6d38d2aad58be0a983112c5e0242c15d1432f8121b624a81772e46132c09b886b10da1f6441b982b0221612614097fcb08f20c40874c3f900a537a19dcc3f187a0ceac22c03d301d610e2b7845ab08357b4040583f826e38b2c1ec6070865446e341911ab07704c4a6f5839879e16040ec4ccf84f6333ac1bc27b199160d68c2812eb06714c425046038c061432c18c35701f1))) (q (ReplayFast.packedGroup 6 0x28ba42dcfdb0aca159c7f5942f2b451da622b88a9217211c485b8fef1fd615242b886451fc21bc48c3888d029646f4402885b24ea13e425b87688acf633475f84471fce10f47ed85672be23dda2b3cebf087a3f6c2248fed319a59e47e298cf1fc2111c7f398d31fde10742b383bf055e63447f585e1258a58cc79058d38aee5422c68c277055e4adcb9096ccb19f633475f84471fce10f47ed84352b3d633675f84431f9e10f42078fdaa397123c8e558cbad624b04b3354fb86ae03ea130c65f08e904560a184c92e1e217443390ab23565e6c0478001000600bc08a94fb1b5a632c7ed8ebf215e10f413080a4b197105475f817303023ddcaf88fe6aeef0dac37597768b4300bc048422b845616842e958c982e65092c63d28f0bf15e161389784a5e3111c24a92f12a9521fe35e858f10fd62ee2df96aeb173050c9914bd3b1722f4c5e2874d17ed2f4e3a5876317a562e63af875d0e8a2f22bd6c73d14694b8ebfb8a5a8b4b178c2d24119866a5eb206dc0db02324b8ac59d3f72d611f3e26992dd0f9e21d2c53c65121aa6186a368464ae0b6184b828e2cb0c3052c0a38e708a6714cc2958432a1ef16fc87b58378e0a54aabcdc143011559760a093d985160242954c04902e64efc0019486a4eb159cbcd44838906037405c514b8092597264fc6a922a1201e4f389e105aa276a3f0c2752c2106ce3f0880703650c2e14193d8820b31fc082830b05fa19246a1430b85fa0a0c21e830b2a3a49cc42682b924ea041c64f4105820a452c95482fd0ca6351a954d8612a39452e17e85dd190a194c379815305fa0a0c8a54105b06e31fa081c43d020e1f042ee82832476023c0028001000e028c08181052552535ac1bd83730c3213490382fd309b0a0c6845275a40e10f4141923b011e001c0989274820f481c91d8007020d60de332809d079e0bf42f686932a921524c1b8d1f2d1634ac1cac725072960de17e8283013a4c5464d81531a1222cc3dd87b31a561e84855989710e904463ec8110802b07741b18039015e004c00a9278b0475584328884d28a2435cbfdc0052199498621e9260a9b3137c183830b29b15b2622b8418ac6f214c45c5531a8da503aa93c3111435540613a8ce2a89b33249ac8d42a62b0574c53524d8bc252c264bd561109a435c138929c98a70abc601c03101da54c259dca2314320ddc52c490f82b64e1a17ec2fd1a750cee46a88d306da236217ec33b18fe314c59d931d059650fc64b803303ce012421e82fd18b660dc601808d03ba23f415c87b30f6e481c857837b109a028c8b98239121e51440659823113b2274ad0865a96770cac18f8c9703ce094c19482c1287e338c024843d060e0c1413882af046e0b6e4c38b3d16761f1c80c836d05b5325e6648c0f86560c7c64b8c0f0536096a629cc7f0676314c1958329199262bc9a68c0f0582338c03982af11a2618a629cc7f087a0cec04e869706560c24183830b03ce493462d803718a660dc04687bb0f661e8485793591a86178433093851936021c01592bf008e174c05280a3055a05bcc30863ca49b4e1c0ad93851935314e671832b063e079c12a8c7f06764de43d990af1c4a49346814c0f86120c142df8210954f1244abf4aa586560c7c184830526290f8e2ae90108677011401f8043005a02741958329063e0cb41838305061651346078c5f1876311421e831101da03eca438aa3154a05bc1f18aa709160d8c62994e30675303ea268045007e5404607922182a64882a80d44d005a09ec04687bb0f6e1fdc1bd91d90622054c0328082a9b30624097406580160192a26c03f287f0c7c1958329065a30b28dcd1b905b94e16183830531754c5612d820aa4b721344259207215e496a939d4b700025f2a936cc3b02e6632a641c2b1190547561578a0ea1cf04d49914d318ba6190a667c41b2be932f6a2682da99070abc6414c9d8b7e0a8264ac3b91409324621e94492971322e8539744987b0abc4c94c3181de263a613c2af296d307e1838305173b285c50f8377146902f6a2680bc813b027465982cb06520c7c1e88b9c981b0abc4ed4b9d813a0ee404e82cb06560ca41608a05055e31fa5a9c38106e62e72587c043053e325a557c2af2a4d272e21184f6914b0ddca6b47f9a70a535a17dc7f90bf102766718cb305f602721c4d3150c75069604291d4813b027463f41a1810a010c894409d887a0e2404e8173026a5b1c42694d9109502761c4809d07ba01540d089cb034a30344528c30939706841c496c9155e023c098943e914b10f4183830b287e04c404787b30f72481c8578805109a028c9d0816f121204bc58798c683430e2413781a1050630c46568cce834310f401797fb16a611740d09272813b0e2404e88a516563032452c09d071210f4a1f813119e61ecc3dc9207215e46f4402884d13960a0c0d288a5001a307c0b79698983f0c1c1858909025e307c587c4c10aca439cafa48a5860e0c2c45241a5805e06924e5cc31009258dc9d0816f139502761c4809d0f662abc043943f0262022c047802d006e09bc95f8cad19792abe64e94ad191632b4137919092130c1c1859500813b42bc21e83070616027405193a102de309c64d805b1211272e183830b193a2c3c698409d808e02744848c9c813b011c00590e107120ca41969863010e063c1419417013a) (q (ReplayFast.packedGroup 6 0x55c0808fed0ace1f0415c85df014a002c0008009009236b401d938721c609bc24582691002200c8ec87dd018257840758f2102b63dda08ac1150f7e3ddc274941502be4e546d644e9822a04047f685671e4202bc274816f1d7e0ae41b180a72152043a274cebf0f7e3ddc0b993a5139e36b420a84111fb63f3c6039424872f113cacf417d81ee263208ac131072d04060808131022a3f840be8e3f072f025400d813d02923c847bb823b8312538a0bec153020104560ab810182fa3f1422b81011c7e04547ed88a90cce3fbcb2d96a50af23f847bb931d1fd61bc438783bd14c228d43b68a650e8a29a4397852f2ada293c25889a6822b040471f808502fa3f1422b8ccd199204547f585e1053a1984981823b296904560808e3f010a115c2f681150c8a194c7f78725072e3f8427491092afe1b7c88144e98aba1be452c857b1eee122c0758a4910be269c1da961f0f190e5e392817d1f8a134c2b983970f221e2c28683cb2dc10e5e2b984d325ba02146668cc92ef21c0c34a847b0b8655fa08ac1011c7e02140be8fc5022a3fbc33289bf072e3f84a58815f1e425dd48da43978bba159c37c828128b217da08ac1011c7e02142b381151fc252c42eb86f3050217dc4c0885308c504562b386f10ac6118442691b7034e13d421182810bed040608a8f21072e3f840808feb09d21ecc2b385dd06c649f21cbc17d1f8a04047f58397046a3f6c2749207109a14ec3d990ab0f761e844c081151e42115c2b38ccd1992134c14185910ca63fbc392989723451646472846115361524451453b8ace191433284631fdd13a691a8fea872f0454790817d1f8a115c7e784e91fb6199cb2883972d4a36b43d48fe1005e481cbcd44e99f9e04047f5923507ba115c2b387b3240e213422e85490bba207426084e8822b04047f58283011e1ecc3db920706f6213408a8fcf072e3f6c26f84570ace11742a484e9a1fa3afa1cbc17d1f8a115c333965108ea36b42bc802f042a3dda08acfeb02fa3f1408a8fdb046b199cb3541158ace117c22e86531fde4a2ca75410188ae17840808f21010e4342080c17d1f8a1784330845702020d8c08a88d5297654d208ac17d1f8a178433081150c22115c11a411584fe05f47e286610dde0e5c27487070e021a947f08fef011e1ecc29d8f21221e0d8c08a8a250eba289a29dc17d1f8a19842f0845709be490c75f962b1f9d13a62f084e9258a3c82274c17d1f8a0e5c13f86610bc2115c1b1924d0dbe1c34392808f0c7e1ecc1569630872f021cb1a88d506c63c8211dc6ad0866493436f91910e1905f622b8ccd199243bc7f08af7227638fc0aa88c702fa08ec79084c9072e1784219942b09d2023c137861723221bbc9668fee89d317843dc9207100a213427b91ef26350e5e8778fe115ee44ec71f815505963fac14782ab135908ee8778fe1227638fc0aa8af7059608ea0bed0ef1fc244ec71f8155227638fc57b82cb02fa3c8411dd2c50bc20a9413a89ac82fb2bdc463848921de3f8489d8e3f08ae05f43d9808f2f360a3c0168feb07de178411ad2a9086505f68778fe109922bdc46488c7227638fc29d8f7708ae159c6668cc9215620742eb843302fa169ca158feb051e023c3dd898125963fbc456857b1fb626ec32b84e90bf505f624482cb198e332c4de954f0d4616446d682570b6226ac93c92db10ee3afc11d8235072e05f43d2513ba54e2bde8778fe10a763ddc098913b09ba137c79080af04e60dac1b195e10fbe20a457b8fef115a15ec7ed855d14454b362af8114a51315ec94452a9999a3324a1551ef8ace191432f865d1fb65adc7f7519189b6137421684570e4a1974a9586130c721c04a16513b88ae14ec7bb90ef1fc204c489d91ef1c7e09d48c8808f1fb61eec454847513023fbc322865f1fd61bc454d51ef859602140ad84331e421784bba836304e60a8c4f75191a1de3f8422b853b1eee0b2c2b3808904ea023c3d990af2322158c7f782ff02de496475f519191c227dc21985e1054944ee22b853b1eee04c416585670a9215ec2bc8fef1fb61964230884d240e44ec71f8275011d44ee0428b510866178415150ef8a763ddc89d84d30596115c8778161259a2444c1e82a2a1df14ec7bb913b09a60b2c22b8e3f04ea0a84219924d0bae17a47f591911fde0bfc945836921de3c828c8c6f30caa47ba89dc2cb010a38fc13a88cb8542233a3b4d44908bd14ee3b485670a763f8446588a9082a3fbc6d680ef1d7e4aa479092c50bae1784c688fea919714ec7f087690ace3f6ca33884b215e232c2088fcf1c4a3afa465c5671fb6519c42a87ef109e0dec42590af109a481c2b28dad292e03bc71f806f254e04c40dc82d129dd14ee29d8ebe90b715b4504453b8a7652c42f3924d1fd6159c42d89871c4a01247e798cb1b59216e15782770f821f1c86b901928325b340058fef1152515c7ed453b83360b2c0438ebf1e420abc0b988d10a76232a3b4c85b1fc21da446d924c8ed3216c7f087691fb633346648feb0cae44ec4269207232238fca17c0852dbe329e65394b0a3230a3c8c8513b9fb6159caf4485b90b638fc3b48fdb0596159c89d969ea523159432b95f5109a46dc0d3929090b71da47ed856509ce066c165885b077250bc51587250bc2115c32e98cd8c7218fc116963387420b02a17c58d07ae) (ReplayFast.packedGroup 6 0x4a9c09887e0ac6b1acc24855ff806215740769564abd71e9c04155e98302132c2a992f0822b10dc08a91e0ab3f48c42a0556d80920ae4a9954c589a65312a9ac0550e4a115c9a4c63f0c720ab42e29348a37710f48dd552b8af2596aa88c447215e207400693a0a7835a1c2ad813301d24f028b8c45722e153fe903969ca167000400290b2a9f7118424491cea9df194421d94eb84ea514295ad6670822115495a92e080db00cc036549183c651962e585a4a8bb08dca885459856652daa2bc45f28c649daa1bc02f28a150ce01994332a1d50b621b94908fc300c42ae80ed0fc1506e34a85c2a8330a7c30954098de24f7a9f9c4770c1620229efc55f14b14e564ba82c092cb18e44ba91f88f6320d441d92070f621f249bc8964a6eb1764a7f5367885218429acc7bb0f424d629abc6950d02124296dc055243d4896226840f104943be224941a9fdb141cb6f4fe785065efa7f0c60927bd3f6e250833123093f3e070812e81670174059840701c244427bbc4052a1a4c12790c1d129f60752600c32105812ef65e88c0117793afe14198649c7f4594aa54dad83024bc25eac01b004201f2011c29717a90076011801d00f933361d083ad03ad30065ff8c01179532f65e88a3698032ffc6004bd197a22f2c5ff8cbc97a31d143a6873f17a130063ac8c0097ff1d7c3a48bfe997b1d1439e8bcc97ff1d545ff4c3f8e7a1d1c5e347dd865a1a6425042e785ce0d54bbf4567855e32f44c344f38aae57aa080c4f31fb6159c71f81011eee1f742268fcf199a3afa080c1011fce13cc7ed87dd1d7e11347e78055274230fc7f084c30f820f7422893551fd930fe2b38e3f09e63f6c0808fe70fba3afc2268fcf00aa4e843e087d921de4e1c6d6803127a92bde0a593b28fbb2bdc6d681010ace38fc0218ebf009230fc7bb80e90fba3c847f39405012a598c7f04af78fba3c8461f8f770ace38fc2798fdb02023f9c9c384152b2250540988ebf2dbe3f3c7f0848924491f7661f8f770ace38fc2798fdb02023f9cb4381770fba1f1457b8dad2b225f3475f4af782023f9c61f8f772d0e1f6c1bd85671c7e13cc7ed803106862bdcc46522580aa4fca61fcebf187e3f3c2b38e3f199b04047f387bf254e3f840ad8f211993060496d90a9284930fe2798fdb081e13cc7ed85671c7e11c475f8c3f1b5a03b495385671c7e04047f3815b037e07247908181131930fe9c3803b00b6072403d45678ace3f840808fe70dc353440aa8c3e8acf00d42798fdb26ea159c6d696bf26ae3f3a2b3d36709e63f6c9ba857f1d7e04047f38567199a332402493950146551c0b78f2129c65e8c043815d09b2006c01080b72fc2143c1f586af0dc203b434d86891f9e125491294cea72b57fc75f537582023f9c75f8f7702f6159c9ba94091b594dd67bb81011fce3afc0bd936709e63f6ca108fcf089a016c203803f2cce50dc88680eb01c22a129b3c4f31fb64d5c2078fcea6af3afc0808fe724e21254a10883b1eee1f24a12816f03023c840ae94e312d2054c4dc5347809e59cc41d87b101054c6e97b814f27e6219c00091ab292913ce0808fe709e63f84b4593471c7e4c6c953534782023f9c2798fe10986154ca83531b909a46dc2798fe1020260ec7f352efad62104402d8689319513ce0808fe709e63c842a9856725de3ddc3df8e3f027704ecaba52ef82023f9c279952d1e4147be9ad92ef2d4d13ce75f84f302023f9c2a991ef1b5a1194966c84f25530decab951efa3de13cc0808fe70aa6159c01a8feb88c22134903815301153f1601a934708c113ce26c808702023f9c2b384f31fd619247f68fc51b5a3afc8dd8fcf2486179cc6551efa82a38fa7e2d2a927ce38fa279c4d9010e13cc6d691ef27023fb43288fc524fa38fc954c1011fce154c07695871d7d49f60af937ea3df36b40808fe70aa6159cc618fce89e7136404381011fce159ca0a8e3f09e63f143288fed27023f3c8dd8ebe89e7159c0808fe71d7e46ec7e78ccd199213cc1248f76a377154c22e91b5a8ba49c2428c70526e913ce2b3938c85ab05ec2a684c309e621744338805215e1fbc42880a7036a0b54adb513bb14a2172877c1011fce05840af97711eed429614b815313093fbe01f898907d21acc665c59b0b85331e22b86430c7a1c9433b4c07851e0abcbcb4af7881e08547e74a9b82da532a534c4df010e5a42050c56b01411f862459682822b194485794648203045471f87e11b5a04047f68ebf005e177c2b38a4f857209fc84c47e1822a38fc0808fed0fc210542088fdb1d7e3f3c135920704fe34223f0c03f02023fb42ef81151c7e159c6668cc911b61f844c483e91fb61acc5278fe1091a617401a8575300228ec75f8feb0ad20ae42da8fef140e42649ab82c304de4d9a527c101007e26244648fcf0fc23f6c7f685670aba117442590af281e3afa464c4531147016c20496bd00f91f8608a8e3f02023fb422783972be211c42398fe11eee15dc3228fef0fc23f14b348feb05065844852975e8fc30ac413a87e1077e46ea351d01905bd09ae3e08835109a09aa2d8c4152be1164600b805f261a0faa29dc415072d09aec05951c822b04541358ebe89d31764325973484d713a402190e304de025486b809f1fc2055c0808fed0572177c134826b000a003c1b18f2102b6145c7bb44e99fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x17f466549d193a209d413d8fc09f470e9439a468b8d161242513c03d144d38ee03b95ae9c431774c68493184ee24c2275c03509d506ae14181aa93f710f4a2b49f593f612cc4fa4b21ac8a3882524c2751261289e123991094431d4c4e049d19c9209c471d49b78abe152c73f44eb82aa53449be80c886fb4d1413a90e480eb45141a8937714420df4c838a2706a201d4275832f07a20734c8384b314450df64db837d06a201d4275832f07a2073452c89d114434bec52489b7320e4bec1be8a20936f576c03a84eb06a20cbc1e881c7039a4bec4db89ba963f244c0154b1d8f060f5a4dbcb1d136d1aae4e189c50e7a2702275c4eb00ea4bec35583d7039a071c4db91212ab52c7625989c0960b1d4c3a08b228d570d4418286ab066644d407c4a5184e6393a522c5510a9a3df2290c1cd2ef9145625689b889d70d44c8a84ea89db154c7d144eb82621aac1d190f5320e4bec1a88317228a145434184eb09da049ca65801b012a424c29081531cdd13b609885152bda641458044eb826213b427549d782b2051470749d189662992290c521148a275c28c89d0948b146c28e8a508d570d4458297988a8b09fcbd741938746064a112c05f08aa5dca07acb1d0ea21cf458f407586a203ec5908351062e1a0c05c86b50d5619f42a293c92bda03d497d830500ee01d403880f90786291485682e303f2444c112802b122b245448c84a9122d4f2659081c702c6224caf64b2186a203e41a883170cfa57b4c8392fb060a07040e393c9025503d6c838351060a04c4c878b21307e57b418b80f5322e5c1433e86b5078656a4c89583f826260fa590c131307e2c840e681310a2a2c02c8bc3510a2a64560e680f8b227049c9a795ecb2230784107590fa5f657b41048814b07f4b94af656438ad2561a8a6c449149717647f34545abda4bec4b386b50a89148652d8a4b0a42274a592d7e5080e11541ed4b21964260fc70c4b218282053478946c18d821b0c3c54b1d963a2c843a28b24a28f451c48950f58d860e94bcc40f586a20c5c33e83050c82070487a81e101e92c1633e83169603054c09e914c948b0d44182831701f619f485681e12c8513be57f8b010e8e2c12276c4ef09da2912c86c64920e5642e1cf9184b21300bc476590786a20e7c18b867f230913ae4e18a4909d62962112c3fd236503d61a8831701ea1ad4b214221844a0882bcac03109165e52c82c0410129640e87e87a6b14304ccc2ec17323426282464c8c930b9640685587e709e563fe20795930a0e11c2b4ec02f2d3963f60bd855109864bc2c7dc17b0aa25a243e291bd217d0ebe216854712f618d41d785770e6563e62f48432b1ef15dc33858f5806e23b2b87c41b2a0d47ee26491fb2e1d5aa602792268c0751e4301957ea8fb05ec9da96a909e504eea3e813aa3fb05ec8fe58f38886552ca9a849331e310b496e58efafb21e9ac76c4d931c14d2602a84432691525e36590eb0d4a1842652d497029e3292a24c43d2892540ac75c5e102be136414e866101364e5c30a45ef887a05cc9df80a300221f04857884b0bdd63a60bd90eeb1cf5094aa5851b08b96396903984c8443088401558e38dc61cc2c63c65f08dd516e2b2945b28cd601e1ac9806affb040480582371bbd5fb63ec90d72ff95d1e1b1968703ba20c4a6b53cbaa46429c13352cf8bbe4b3a436c43f10d947be7ae817b1d35441e2ab84cb02ee10fcba391ef10d600249e54f158cfe441a5d4cba906da2f1a598d1b7034e631a566c3631e2920fe21f883e8b47079434a868f0b465fb2562cad5158a12a45664b2fa9860be230ec2b90c392cb60bd81731eb518765988b2d0c3a2cbac70c44d0865100e4b4802b0806038c25258df86c63d92c6ec66f0da5094e197832104a54f160d988908fdb50ac9e2413982724f0c0b9800303621fb49c8519d887a4672c16d42528da60b22ffc5ff0865636e0c5818d2e91636614a88eca95f1784a57588189126202c6bc63f0c7208b42e958d5882a42e2c67c02f27a962961d183d2842f060410b50a9a6d642a4aa3535fa6be537a3e5d8a50f952b062458ac0b05760acad658c3a8f255faa16c04f2859625e87e842d2c556016018980510c162360bd84f2a8d715c4227846ea62302bc09e80c0a2330154a35511788fe11f40964bff87fa175419a916a97a30ebc988474d8e9a2fe25e7c42708521bb2498d119222d24ae5e78bd112560b3c4984bd185ae0b344a74bcf928224a4169893297972f4c5e88bcb17fe2f3ac2ec05b082200fc970807d221a5af4bf25553aaa651b49d052ef807e4bbac1ed3a128da547a867c033219d60ee01f841100b601fabe6c23702014f060bb93c097a31c545e84c3f8e9230fa607c045181d5ea601a97a884c31144130579f8cae5e7ab9ec6572e795d0632b9740ae7f195cb9f5793837a5c5ab6bc0872dad0d0e0188342ae77066cb9d535587ba4d528bac44922e953162ba94c4ac1709c4b0554918b6e5242644c14719115a9622796a4a7af0634bc940dd81ba4f5a654c09d1951344e17e8d12819b110c0664be388b22f8abcbc5ed17c54a6622b9298a2035f3c88041a38292068aa05c03128155036216940caee31b8c21956b78f82481c9bc4ac3815e04fc561569f81d64ed2b4ecf11292d475e2ae91d6ad23021401f829925dd5a0e0ad92a6acc7) (q (ReplayFast.packedGroup 6 0x2bc086c27d03ba1e8c086879b0f822004051810b29ad0ba63c4889318b5040e1748ce3020609c4080871b05d2040c137832b063e096c184471b85d2040c137950125fe316a174c80d05d219b4081871b04fe317a38dc80d0e36040a184c309060a0114105480da54a040a174cc1f02064a941748d13020620341418c44901b040c13e8d1285d30ba4689810311261c6e1418c5a85d3040c1378cad181d0966017915c8207096434b868502060ba4336871b195a5df238dc2e904b219b469d880d0e36096417481030d0a19bc33686930e16105450e82b9190928763798a40901b096417782e505d2040c337866d2f3200f420a83e90d0a1a4c3858b8315d90ba64068d0e8207203438d8a1d05d231e460c8c5102064cd4660410384b21c6c40682e918f228746288c19005e2d6c081832b06520b2415c89ea96b7112414d8d130bb25efa174ca1d0e36096408186930d0a0ca418f8307060a19b4337873322a2309c0228c4118b630446058c3905d20b94177870b0de60ae45c38b8e85d31c6c12c980f05d20bc415c8b5916ba1d245ad4c1184b2309c60885a70e3631042ec864528a9310612c866d1a75309e195831f0652040c50e832d18fe30b462d91830f761e84a264a1d84b21a5c342832b065a06840308893143a103c404866d0b85287612c8893101a33044068a1d18f12e2e2d396f4943b1c6c22481a1008e434a406c80d0e360bf404e82590c8a04145c585a7143a5f025c5cb8b188a30460228fed05da5c4a5c5c7bf154d203612c810503ce1e2617e85ed013a1a5c3428c1118b51c6e0818d428d1b1544b62425999c60964081868c84b3096440681030c8a0cac194831f065a1e2438d86691a8631fc6168d3b0566112495180492bf61f043e395a9240e069c80c82df2306316ca2b85a70bf60dcc958471b8f12040c4068b8b08da0cac19482c70c8a1a1418f832d1a8631fc61691511a8e1c6c02485df141228443a395d4940f0acc5034b8b82060ca419582c70e36281a3c4c80d2ba21e240818d4318fe340c5c4c1011683582c3d087c723c11e26406825906560ca408182c70d0a0c7c34c803d1682603c3058d4318fe19c4159841507d22e2457687810f120f440408471038e109c288849097130c1c1828a0106da280a576c6930d0a0c1c1828b8517120ddc1ba8b8f2fea2bb25c1c307060a2e0c5c3cb8706da2e2a5c1c307060a0e041b98b828e37320c67582b918dd0966081880d0d1a0c7c195825b2ba208c43228ce31a8631fc12c8d028db30acc22495fa8d7710ac89443938876176444388450d76224440b90af056645d486a80a705be583c1c995050a3e58b436c871a968300f4ba94a5d909a22e250ec9812c6d20360818d0f05fa17b433942dd86222d0212cc05508860accafd4103abda34ec18f8685101a199416e81030d2e1a4c19588930e1609642e183051a8e040437989e9143a07ac52e480d820620346138d0e987743140d68986984f02743498685060e309c020918b254e347c388815b0df246c464d4c27813a1a5c3428c118d32170cabf87bf0921260e37c91b0901f103c404480d8cc6203c67142dd8206203416e81030c8a59144c18d0f18fe110c689809d019e30449c58cdd0bba1be466f4c11813a1a5c34285c3019e2a9a4c1c1a51a050b76081864505ba260c6088c1f8bda576a608c2cb00760cac194831f058230441f48c1f013a32a41e893771929307e3428699019e1242608c32b06520b2c16081a1008e01c46138d1326ee56bc4c980eb1951260e081880d88a22032447cc8b0201203e34286930e160b2c18f832907a6307c6a3480d8d0a1a6440642dd82061914342869905ba31e4228880d882a5b7c63e849085bb027463982fc820731fc16e810318b6343c15782fd087a17746038005000209a41dfd0a72a65040e16e864502060efc66b8c6f1822311a081c2dd2c8a344c3228103077f316c16e837d820a343a081ccd718de311c08193c919a1040e01f8411257e262404385a7191a17744c1810285bb1914333865f287e0b746238ce7006a02343dd89810bba17d42d396ae85bb50fc331865f0c8a34ecb3b888f046230ec1be82af05ba203c406920721ae42bcbb9437d990a31a41df803506f9223e322865f0cc650fcb3b8d3b06120c14bd7803d0422169c4478c3b98c630ec620926d077e4b9a447c88f21895ebe32f943f2f331a1434b977cacef114434b86852cee5df62e196aea2fb00d48be8c06acef00f43428699082a0fa44128490a87f198c32f86452cee50fc69d5773a1665672a1fd43f18b649ac3dd89810bba17dc3798d46acef199c67156458bda198417e8cd6abdb17b432f95db85fa343a957d0d725913fb6022975298fb4e1c3fe84151fd931ce0d28c73086e069463983dd019e31f44878aa7255e319aad7c0cf034a33dc68583dd18f2110c4878aa719264abe2d384c9255d2a9e3428699154d44661ee8443223156a6be6943eaab7182c5a8545780825d4a3b4c43d0ed13046608843d286d4f2601a945299bf0f742fb88872cee207466f84c929b23232514ca1d06da28a260fc3bb183d4df62b4901e99170abc6458e24a6ef0abc63c47a58732032c3d2410da1ae0774a0f8799021a535a3f6c5bb0fd9444e29b91f8a1eb295c52c873d14b5439602c807c948b3e045228f7e9997) (ReplayFast.packedGroup 6 0xa74b4853f3a7e62d4228bc14b0a2d1f3e2b987cead6700c4b59580f806e6242beac2972fa93c360198f0ca39b04cc8e6580b83023c4abfdc46d0b195fd61cf90a686370e84c0842438db644aa11fc243063608fa162c3b1058943c619190f0af7f00bc8c1920701995ebe0bd90b0af33110c2d957958fb2435cc24577d86c6044abb9d67f0d961a9428657538cae1ef2b94d0af1066602a492c02f1249457e3628333066e1b0c8af571bac56212a92fc27524be261ab8cc65121194f969b593e524e1081e26e98f883f307e4103802aa803016c02b91b2a36b500425d4b6f807e136c4c4963507d12c0e8da952095fb2bf41b6838116052db69ab909496d72db45b584ad16dd5c5e04384d927015c4e3419856973f2e7c0c5916aa3af132409f91d6ad3f0624a654cad8bc2114465653af8ac660528cbc43f00aa05ec05193af232d21b62ab886cad1b4784a369560acfb0c8c18b95ba830b0614b945677894229a48d94b818992563a5bfc45116f708b488f863896f32dfc5c08b7b0e8a2de25c0c74b0eba2e025bfcb7d16fe1d1c5bb567593f2276416989eaacdb0cbc2e98974ac8b482c1f545d587b64c34108459f8ba617542cf872f08ae18fa36cc447098649ba268c64b051e1b64159800109a1577621b84bb2bba1172985ccf1261558de28592ea96e70ed432282d9100d0e4e32583932f852a5654a84b509722dcab16c24f007a020400e8351041557b60709832ab975b7cad7d3572581484e3079212ab53142c881557786aa0bac1e9552586aa0bac1e85505869a0f42a80c4d30a211ef63de808ea9df157c70f54bdaee252f2295c52b1779327e1ac8c9ea14f0d341e94c0799e25c5a116c639045a18fa1c8c5bf0c250d0601b954484830e4410c8341048119e632f85c28b670a3c1578c070bba00140008269214e261a2d7c5af0cf216ca524c32f032d225e4988a49112e3902a57c03f07d1524e2138470a90710e42ac865908c145762ee915ca8af2fbc5f887551785515652c8a570eaa28baa26d667091a123cb58805b082200fc213842f09ae4e1495f86890d35511632b828f28a150fe875967f07dd50ae21c93f18aa60a0c476538ba7164d129e1c08d2717481c4269536801b42bc2ec881d001a4352874c2af21d14e26907971aa70b1b1c3628404920f0a3c483533b85065f2a0e9c1d301454b9e33094b486cf483c1b352a5806a53ba944c65129d549b61928321032d482ea1594aea3cb134c2b987cf0a1946e61a683550421466e21185f2a2cf130c37893888ed3195c3b4425384a6482a8a8c2370066320a894c6df2335434e197832104b53fb62f0865f292d3e2621e80a328da597a6a3c033292534ee26f8128861300e41844d378a9a130cabb4d2b857209f49f84d0b810a4bba681c5d9087a0a0c15c9099000a00041df941699d71224b3a4891851e431c4438891215e46ac86a80012b39232601f88c8964351e499341ab83562c82673c0ff2afd337e8e79502979f13743908bcf0a853376aa38181099602bc088c1110f81335e137827516a238ba668c44f09b610ca65dc40f2699173602f85cd081132b632f863e993715748e7845a992b59b422f4c93ae324d12646c6af191311f42484c85a372582a641c0492a1e248c86a4c73909a31be86b960a8a9f130c96586f10a9e205ea41888c8e9f0acc32b8887112226041c98845102e214c8ba82df0e9e56b2631c65728a5317e2ae88ec81f3034c07c4c5b82a655d2628d22708bd311e2ee828123c93116024987c9883141c281850b094530e614a9182985b5abc2cc98ca984f1054b344c1facfa01aa60cc2752ff64d1220cc4570cba1062608c9ab137e0b644da4c0b86b245425dec3a523f1088601f822122cd2e7e26e853c81c7038ca924b8388f651125aed3830b7e4c5ca3c850b2d092d6e226841308dd211e2aa98728e730f3c94444418bbe11044234685815e4f0a1eac2b9006e09ec84c437dac561eca17dcce305f603d65ad8d0f007e0ba40819651082a11cc1f4842b089e44a4023869306521ce408184770d0a0c7c34c86d1092215fc2be85070a0a0f5407a8bbd190903d66448103138203d465d969f1a6d0bee671837d16ba0cac194831f065a30b4080804518fe012417d82e90206103c99d8d03170632ca5aec37d16ba338a17dc10306560cb4b3582fb08e52e3e14a94f6970f1324a834b5d820659ac174831f06560cb41948c2d006e040c6818b5d170754ac9a38d2a96bb31fc6598b5d2d3a4e44c778d1e96bb32ccc678d2a96b70414174437d99c60df41744b33a3b22bb60579794954f03a41888994943b1a6424846bb8092487a17dc0610d750ba617482fb18b51e8e3f487e7236e42bc7c480a285f71a1434c804303421e8c17d931d1126025450e8aa70a0e1242553c10306560cb423b841500c1287634b8685317d0bee02186930d0a0c1c18282fb263a1efc44980951a26342c3888cc102b61be41888c93101b0d8c5cf42fb8f460684195832d00c24e2ca738cc116a2344c0ee826f0bba2034c5a8d0b154e1be401c83110b4e0bea406cc7919520ca41968307060a324c0c7817306c60c4459947a382061e8c5a882992cd6342c66098b5270a324a3d1c04321c60a6414e869309ce1a143888103060a59ac66095cb1a251e263d480828e375a2c261968c8613))) (q (ReplayFast.packedGroup 6 0x14e4c8b4f6d888238b2754c27527913a9646e979a9833481c86b8c189b4709e494e4c91ab7e610245bc6610bc24d923ced0e110664b24bbd94ec898f08ac3214441898e1e747c88043280a3c4c5a8940311260f7421b84411d5a0154184810088830f74789826f010a3abc7bc8acd116e01540ee8039015e368c3cf94b10f421102557c055061122de75795e91f591e767c8879d098e3ab445b8c911f0522de45b8ea91f0922deaaf9931155d1e76161879d0bda5d0422c8673141e3ab41578f828f3b3e4475688b70f3a3e1245bc4c7116e3aa243fc65128b121ee43d93368e9f0abc08b44c79f22131c3a788931d5a21fc30d8ea51f4a10f40808cb11b413a9601d94031f6121fe7568055098e00ec3a7940316a2224c43f8da31eda3eca6d1cf790dae3eda43fcfa91f4e34ac7b9474f9f223ab43a787691f051d3e3a78f8532623a923a7c74f1d5a1784c9492c525aa3e0a3a7cf8310fe17b43a7487f90fe1d3c7c24da1898a5a6a43fcead00aa131c01d90e30bda21fcc5e86d71f0d21fe43f99331d5921fe7c68f7e898f1c8c6b48d951b3221fc6d080431b46500c2638d9e9b4764cc6c9487f80865a346c994031eda367a2d5c15f016e4e62263c5dd07ba10f4c4a86531b465a6c426884b283e53c485788330982366ca12954b08ae1c94bc644c5862200e40ee828107ba213442587f1283e08cc41981ed098e13142d5887f29d93db6324940f035a311a754cca1161e3db402a808504f20efc7c3924d1d515806a07946d2cf5557e042924d25a936b62658daca5ab3eac8a1d7b91c4922de45b8cb7161d22de71287c121ae0404b058fb2822f0d8c2658181116e1f043ec90d725aa045a3cec79d155d3e5642691b723ad3aa68dd8f809d4b3a943b4843d2c023e4a752cea51d523abc21b86573129328e42681a7188d1d3e3ce8f8d2286557c6518f950e9e3e4aaafd93322871e74b838eb11d5e557c8a19762a19b213442590d7215e433400590d4aed3213442590d7215e43540059768b2673894c93d0af10965a6a7c6d707324e3e32c98c6571f61473e2ae91cf2d3564a6789845932523dec7518f7f099205142b1901f325629147c09549325f468442559299f4a3e4478999291d5964b67da91bb32563eaac94c2af1c4a09cc1b19928ac035804712592b8bc264aa2b1c6f50ac6577caa4592b8cba54d23a7d763051a1d3ac94c7c10fb2435caf092d5801e099a94ad2d52529649e7548fa923c251b4aaf592582620252c4ad895188d53d632b941f29e9648e375836ab243004cba1591f8e463672bcbc7f12ed9465615885d90ca25584bcb884d034e435c8ca97c2b23b582cbf4c7a12fd1646e43098f1a3b2030a220c5d704d906ce2ef84c906c606cc22058bd9f0a025c7b657df8d8a5f7ac3cc13d19b95e2613c83beaf0309e4c1355c9882e50baa5bc3a50ee252caa4fc2b918054a1602790af106654ccbbd9284a4cb63c4a9a521989aa1234ac64cd789a6527a452c27719ad209e2df86188f3b195c3288fb68daf09bc1df46a19f6619447c1447982b248621efc6f90bee218cbc442338bba07740d387f121ae17e445281f28197012421e80332b9227ec22f94b7046608e4426884b034e435c85780a301960e643ce81dd04fa1774a6b85f70bea1b5c35085a9104e0f7c3cc8479283d0efe15c83bf2539321620b89e2847b012421e884b109e42bc1bd80a50146543c93b82b7056a032c11e472380c6116407b80ed31790f96158823704e23212181c20f041a078c35b869a86030c041818796844f089c88f43cb8a9217b417e866b0e0a16d42dd86c1241e143424693f7079651e430a826f0a2204c41f283e10b7e15ac2d3808f0f761fdc2a98723304e3dd2391c7bb0fee1b041e787910e3e1c8c1289265304e3fa2932cde70f6642bc9328ef887971b04c3c83cb0e421b443c5572da3b25cb2961d2c31311536e0c08447028642c2444c6b31111470eb4b95d12d5e1de4b5e910d3075333e26483c09777536c20d94f897731bc43298bb909122eec2fb841d084611848e184f0977722344c0880510a6333c2784bb98ca655fc2d39781233d2ede5dd8bb9095a2eda064c7430e922992061c0c90006030a9dfc05508864efc001939c86eb0ddc1ba89c290330eac9268818b2330a9c54b5917a3f25dc439a524187ba130c92052f1830215549785915ad5e56bc3bc422f80b208ba2c8c44d081e101c2c88404b2274b041f5591182a6502ac87d7cd202548d60a69234aa5f10dc87e952eaf5f053cbd759078302521ac7cc34d0625088e111863cb1a341c4805864b20e5631ea98969a99f70c9467d526f899249baa92c32706660f4a660c2fd19814cc61aa952504064cc2c5fc3632879627e19396ecb1230d8c795587d84fe09e47215873ae82406ac2bd34b042160fe15882b91d8d60ce192833504b560468d980e10a8558be01c962ea98f0514c0854a7885a529a8f8c29723e12d7613994c68e73199439c444187ba1102587cb0f16b92c9602d8b24894f10fc25357d5806a5f52a57c451318d1de620a94ae8a571de429545cd88aa1732b79c3a52de560560428896819b00bc066579788b25e5a05dc7f3017554d6221953480cb000403256d984f25b62058c30301614bf622292fcac5f0a44b175811a1c2627abd0c0352f415ffe14197fead23) (q (ReplayFast.packedGroup 6 0x351c6af8e0728426324a128e791c3205bc269845721fa021c96288752396175c742954f04fa194c8f6433986720ccc0c7917a98e73a0470394211cf24e6ca368e188daf508471e44a78216129c74196011c0d129e08580ad0882129c74094210ad6015404e8e83314e040462e8e791c9a31cc742945f0e0a19aca3c86d70c2931cea989874894f042c703438b8ade156c73f410b815a11041c5810b094e31cca1096c71a8e2134425809f215e6324a12816f1e3e50545964f1f9b0e057cb6c911098e75084b63884b109e42bc1bd98c91e3e057caec93871b55129e0858437088215ac22e884b108631cc77c84a7282a3a62639c4410202351c085856b08b2379c20b84952dbe122407595dc82170214220809d09a6115c08592d30202010cb63884d10961fc485790fd284a05bc8bd91cb07de169c63955c988b2105a969c10b010a493422081012b925bd4a0a81dd00724b4c7b056f5810a49346f745a98b523892ae4c4410216040422b84d3086e027422c8063006603bca43816f22f65722085c43707ba1104b7a81011a8e15ac22e884d10aa435c3f78d77270e50545a8813104de3a640ee941f29ae042cb4c56f5810a493477f54398fb2435c0894f258bc24c9a1c5c0ad07163c94b008f2508820404a1c856b2b5a213486b941516a209bcc368e989e4b11047808f251a8e5bd4a3694151ec551b6a3696c6adeb5084b638deb109a212c269809f215e6324a128d8d02de057c09496d9815603acc2a4f25ad8e010c42590af3192501479256c385965a4a8e6c3b9239931ce13e9826871731cc02a838b211247aebc48100871702b4639838b00aa040436b8b508e4715acc53438b88821c8c1c594e71be10e2e080901d0ad6508414283b920fe134c0758311029252a43f487e7013e47ac857985507166324a1280ab06c25b0c7b1546da8da6322639ceff18e60402b09c55b0dcd4abe8bc947898e711045a8829d18e545c61dc83bd203d31ce7668c731e013e363d490d719473b34b058f00871f00e4b6c40b18ade156c84340ad88823e3405696f519464abc058838f1f13508473c438f80aa17bc7c48e1909be115c0809707055a584c39291710bae199413e838eac2711642c696132d355c1ec9390ba9f13040422c80550bde159415289312e3627dcb4d85870b1a5c1c7c4571b9916383a058d6f50882328c9578f8d015a5d9c02a85ef2e365d8c26f969b03ba09f42ee8f89109a05bc04f90d704da0d840585767ac02390abb1cd2b0bba404473e571b9a563872b83c84b0e4a05bc22b84df106655342a356f59f1a02b470340b1816204ba957cf8d015a39c2651cf8d015a3a02635c0dd025d1f562b286f902a2519ca2d884d0912616c598479da84e217236acca32be902c605580390a2d02b60568441016204022d4c271055e4abc3e04241858218ea119c84d10aa46dc04f87ef09f2030c1c081b88163052c18887d4815b09042208ef1020241c464592a716a204c41378d2b0bba41cc05686450ca641d402a95530f3a41a2056c101007241c40ee8d211a3a0154031843707ba60f422f884d283e02b411987990daa1bdc2d480b08f3b1c943ce8c6aa3e7003cb7a4241888204048f994391a8e37bc6a3856505262ee46f98437252236f469585dd1be240443328de70e4a0904a335439820235dc6a38440a3e704042208d471bbd466637c80432dbe0fac24485a723e661a21c7d69b04831e7442540ad862200e413e81dd0fe2435c8f5879903da5d141c780ad0481131621b84c52a91404621b83dd098650e4c0947d58aca122c07590110faa030a35fc6f923310fce35e86bf07e5545e07b80eb134545963929535085a4b742a1849302de533c8b29424a9e3115ca8b9178817b478415980bca33b0ee4bb34f8d88823e34a78970729ce381cb8d919d1d055c6ea7398c71c0d510600d9440ae0f1104a788f8d263a357c027963910965c1c74185e10cc2381caa9962b08ae39e2b83d639109642bca078e06ac4304c496ac48925a956fea989466a9e33e3498e8e70a793503c6f14f8da7923e34a78519da842467473c939b1c313e3622095bf1d9a50848ce8f8cab7f110421b946710aa1fbc2b29724aabf16ec64454f1a79211042b5900b1de25084834939b32563d4c83a98c90cb261829e4c44127921104080843728ce213404f814b28b3122c075831101854f260809073201631ce6399620a7335e5c3d4536588ae545486dd0db08654b56377945aa5930a1418886f5071d3e36809939b1e6132de2ae9624921b0c44486444188823e42350c03f049a0c0a220c6a10882647c01f8f8d049a32dc71652998506497265bc4371d5a46ec7d58cb727263ec47d68fa531ca1f0442694252b4205bc43a8fb49f5b5354b4d4cb7996e02747d998c71f4a0c0c6818fb086070a6c98b85bf091a51e430b86ff06053e362208fad1c5a3e3475681011f6200dc14a91bb28a63eac870c6451efd3e3622086a11f5a19842f084371d5a64b48dd95a11f1a3eaa7d6ce2d1d5a040401b8fac9f6f10dc62f4fadadfe02343dd87a102024a747d94fa98aa623b27c6c4572e353dfe22b8437011a23b43d98549312d3db61b0812f1e251a867c18f6d1efe1a827c3c16f055a4a627bfc275279264c432c992d1d593aa636f84e48d433db47c186a11d513dce13a98228a73) (ReplayFast.packedGroup 6 0x64747408e07000a10dc02a91e11dde629c3e087c31cf215a404f883709a63a14aa593ef10a212bc188813101854af60028e82a567040435f80051ce2001421b855d08ba213486b960b1d053aee35b849098df31bc3e04cb7834e46dc37c973502ae272a645c037196d1afe64586bf1d99322e64586bf086e0fc475d8101006e4de41439207109a4384ad094451df23c0c77f870523c948ae01a94449d7710dc75d8037050e317c77850e1886e3ea275dd4991d75322e35f8c63800a381a4bdc65330851afe4bd810100aa10dc63186bf203646ec2f09013258a04ec7984c63820200dc14a8c632376514c870901298c7040414a803718c525ee080897b000a0fc40568e4d19163a047778e792736368470c4eef80aa0014bc595e90cb238647778e84a32742a479850cfaab211027c3c36129ad3bbe26c815d10a13266c0a82a512710fe622b8055215e20cc0529425055a05bc31e83f9245531c614197be92f725ec638900b0d7e040220cc5e1083131c6a4c897a98db4af4b64497b800a393400299331ce11bde02a90af106602947c394248d7f4ccc9bc46a3886e0a3cba9467b801261522c9c7c7055e1a8a0b8d1bb1bd100160b893e70009133e11d85750312532c06e959e899b4acc867430f847652c42ba818901ba25ea15dc4c30a9a577cadb421da63a3bca0bac03123f905c604483f1022a5a0c002410b988a403a002cc99112600147778f30800b001435f8893033602241f8810a800b3bbc35f919326ba10dc1ee82bb0bba5c7c26784cd06c60a040998c7118da3b44b3d884d1096069c86b97ed2c625f0cbe0826d02ea05c410e86f70b26001433d81a3061e208215dceef0d7e464c9ae84370c3631c4636955706c60a042ee8133109a212c86b97ed2c6209b40ba8171043a001415d830f03454e660b79848a6bb51b435f519d994e53128cac7c10fb2435c08951938d7e066c04483f1015a224c35f819b07e202240568eef012e406a35fc3f10d7e1102777c4370d7e3bbc32b845f10aa1fbc1f88d4708813bbe7778c99012e3d82777c6bf07e2110421b80eb0ad655e48ce4c9987e21afc044810a8d7f1efc35f4aaf8cb2464a35fc08907e21afc08a44bf90ae12fa3fcd35d0f5d1afe35f8b5119321fe414c900a8ff31fe408046bf99323d4c21b86bf0cae117c425884d19322d4413792a702620f741f887690bba53d4b7d84c10cae069c8c391952fda05bc77a87d705fe3bba3fccc991ea61afc64c8ef1086e0f7455746bf99321fe435f4d73abba403235fc6bf02011fe664c8f5300721fe45a8826f19320f740578d7329ce3bcc0ee83631e3b01549cc4d739932402c64c8da11de11fe678e940316a2224c13787f902010e5610383948ff34a9c0988c99086e00e43fc804f0622020c07687a90f4e50b404f883327de030a3fcc03907ba361405781dd06c61fe402a8d72a8073c7464c94b92806402aa5ccdb90ed235caa01d6a929713c760218c9907ba3c74a018b5111263d546f0826f1fc6013c01880af06c607749ccc79b0f3f1e7c21195c49e3b3264aa98f2d1eaa36149cc80971e394e66139803103ba4e62aa9cc9920e23264adf95531ae5577604b8fc0aaa7554c04b8ebaaaa700c40279552ab7f11641f88ddf2b7e314c91f8fc0ab7f00c402a9553815e0f740ee879f0f420d8c3cd8279305d368601c83dd00aa16a4211879a99335774adf95531ec2224c0808e992c0210dc64c8da0ac4300e43cd55dda63a56faae4c565088156feadf84371f2a3cc2adfd55332663a629ccc2372732433a35ac6b52afd554e21b8f959f2a53a20f6c1dd007202bc1b195e106221f7c3fb87a103da0b4c133431386420c4aa3ac03928e954c67ca845ea6db64bcb4552d382ce02523cdc13d015e07741b1879b0fb6474a43dc05510f54a4671281dd2d814a161b0943ca39f0d8ca1c87c0822705cc1b181370225466e0ad936ca143197480f5011828a473a78fc6f92fb65cd2103c457040d1f5626e84328dab1da477a41b3828a06ca2f7c3d722e228aa2b7d6f91acd04560568441022a15bc36a87d52726381c74085dd00aa17bc8088e191cf2137c22b84592d36212c8578833177343f485d94ed0b1a0ab42e2866521411f5672699331c0d1b5605681151ce215be4498f1f088215bc8cd84370daa0a043ea46d58aca10dc5a8826f17721774a2490111b7a407c80996390daa1c9442586452509466e44984411e3e15bc21b92911d993c7e2b78ef111261da48054d478ad65c922b7c441233615bc21b8d4728ce212c8578e251e3d15be2b79070a3db03fc891456f80aa554c834939b32563d4c83a81730ade60b28cdc43708821afc77f8d478bc24e0c2df93172c425a12639c0eb0467122c1194115815a110408a8d471c0e466c2b28c731d05466e70396011ce9351e2208d472336159463984372522224c80e519b9a8e41cc32480bd1126402a6a3c4371e023bc432485652bea21348db81a7094f129c67e986898e754c4ad64115815a10dc22081151ce23a0cadf8e06822b11046398d4721123bfc08a8f1f9126406a6a3c565086e4e0c98b9467091204c4075823298e71104778907120e601549a695c929ce1c8c80546bf812e41c2062c0050189129e37c919b0d7d02b621b8441013a02b408584a70ad631cc22e884d1096069c857810118ba)))) (q (q (ReplayFast.packedGroup 6 0x10dc322878a8ecf184430b864504de1ef2391c5851e163e5215ac1532645045602a8005086e497a068c6590f79027613f87bc800b027415a9489013a02b4002845907e255e204ecc63013a580415a409d8e46001408a80ad01a2066c04e8e8118ba1a82391c00518c6015406882b50e4639322f9c5f3070a52a215ac0051d0603440028c631f12001462e82b518c60454056924701a2066c04e843718b23a144bd884b215e20ccc64954b1c321d962498344856b0ad4a16434589a6021c9dd8ca72b190ade39d858a856b045427380d1033602b40028c630b7e4c04792917107ae236492682b52842392c32c8fb6856b0454068819b18c6001405685bf26023c948b883d711b2493402a983d1cf108fe1eb88d883bf16fc30b411587e203440cd811481a3001421b92bd0c3656640688c63056e08fc458845d0ca6152415a84d318b2077a15ac2b5000a39e215bcc63056a0344acc92bd000a10dc11f88b108ba0adc32286530a920d14b4d8e76868b115c8b2423fad520346acc8e4f05960bec05692bd07e21104002843701a20ad41a2803d049a381c3b2823f08ae134c2ba952f0ca63a1211fc23f1cfd1d9662c85810cca4a4c62b9239057a42b49559839253e1c6e0ae8920868b00141f8844101a20ad46ae8575000a4af406882b52b3235746a6845709a63164acf952e856b46ec63140d18e3656640568e4f000a10dcadf82b5049a0d140688e77047f1774be98653109a069cb9940d1815a393cacc95bf056a093438d83450bda5a6c42590af106642eca12954b073203443879599015a393c16581e7086e0f7437c974313d208fc0c187e30ff50d1672792bd07e2110421b866525260ab485d87c3215e20dc425954b08ba124c2a49265056f0014b4d8e6e856b56fc38d9599257a393c1f88441000a10dc1ee8c09180a356c7bf85dd08ae1574b4d884d10a6212c41e944f10d242bc4198d2b0982353c85d94252a9635940c482b5056e124c06886530de2151c0c187150fca1d943b38345103556fe38d95991c9e02b495e83f10882001421b83dd1c0635341268e050bba157422e884d236e069ca0f944f098237ec0c4928b1c16122c32986f109f217cc2fb81310b4e09bcc4c559f8ca6359238dd599000a10dc1ee91bb0e36380aaccc005015a4af472793931d013c9632e8f24a1234244af55579a47e3a02727cc631c9e4af41f88441000a55e48dd95991c96115c269857518b25cfca975599aaf21da46315477a48e01141f7976b28ed55e600282fd1d02318c72780051c9a02b49a692bd07e211040028c5d1a664244742884b155d34ce32e8d32a85b00147404e4f800a318c7388005257a393c3b48e4c9eff0014a164e4f800a10dcc998e4f23763dfaaaac54d2fb9532e2649782a57b001495e8e82a91359ec427837b29120014b008d4ca57b4af40028e072c023a0295ed4cb2579554e2469316aa831a8491f54cb87e211040568459247e02b49b094cb000a5a3470354cb800a3932a3dc01b2aa91f562f287d4a8df02b4a29c45931054a1e2ef972ea1c31c142c083cf0f221c9c01f8d3304a1433e240849e9f6f39fc9268e769f2b55045a7968114ad3dfe725939b1f2a383a71fc16f2f7934ce3828f250b0216ec2da83e12b3134ae332857b03dd316643a8cd702de124c71f9424916f58acaf544cf82ba133a440c4370f8220d442698e68f170a2c3de46c9909a1afe90392688d7b1c142c0970d0d8251ec30a44c5891a4fdc38f878b0f220f34368433d85fa10dc04688ed1efe1ecc2a490af106642eca1294ed2a960ab40b7851b0b8a421469992870c750c3ea61946e82230444a12421f815e04f406341f3815608ea0f7c457312d077e0278e8b08ae640c04140ad820207bc0ef86bf000a3a0470380ad1ce25a6c8dd884b1cf242bca0788b71d0502b600281df00aa0fc405686bf03e615d4bc48e830cc21784a9a924d1d0a15a447041f3800a46ec73c41ef83be001462c8e0703e607bc73841f383be00148dd8e7900aa0fc4056843707ba34ac1848e831c32021c18741ef8aba34ac26241df8202077c13d803703de3edc046920728a64384135864520d23dfc83941ef9f6e3bc20efc1df07e2433a0efc27b299617b401b86bf059610dc1ee808d11da51443dd87b3240e1fdc85788332aa6015413594ed2a9642eca1283010d7a087c06883990ad2196c44f888110361b242e381df03de0cf40f95553806e10dca28864511da532caa986beaaaf3c0c3268f00aaa70b2c17d85530ad2320477c8f0307962c84a2f54cb84f6532c01b843711da02343d988332a9601543db91d92aa54a1e9499287253d554e21b93ef095e51b2a65c037011a1ecc85587bb0f4210dc476945107e2152477f980f0ca6154c7808f031df2134c43a87cf2516143c0b78e9902626122a5cc5691bf151b61888153018550b68dd8d5c9ddf02bc43d46bf800a3bbc35f8e4ca6bb526480746bf9dde1afc80e8eef26ba0402a01c43730354d7601b8291011a481c1358ecca667595451c52b3862261ba777ceef02020a1c01b92b30ca2514a959ceef02024de4903884d050e00dc35f843707e24acc839945321c25684476973d20fe42342a4856b0e0a134c220851102ba3c047b1805502754ace14380371f6d272e37c89cb22b13bbe959810107e202b435f8005257a) (q (ReplayFast.packedGroup 6 0x3d22858c00520ad1ca6394896e990b050c8fd492f925e079c00283f104ae07bc642492f800a24bcc418da6a14360cc07e4fb787ae27824c3c3631f8d24be036800507e2178420b923f04ae07bc9a3892f29623f62453c18d114d02ee11b8987216a02ec3e14fad840e4d927d0c1490aae465a7cad6651b0502ee05d80668f971f2c0634f7f921e3802036c00500da413a77dd7b9266d39fe01b939c9c9f00148014d65a8423dc2132d4211ef901b64bd805500da00141ee8d6504ca4e4c727815502024c847a44e4f9aca00149cd86e120ad0996221800507ba53443d990af217609947278f2a84cb42ac264927904ca2072727d39b0dc240026b2c06d000a400c98e8e6698bb4d7c93848b7828a0d8c0c09294907b015400293a131923d1a3fdc5e125da184c30b865d0ff501b6002904f12f60b2c2f6936300da025c080800508860154b328dd5050a261c15781dd0f821f1486b91bd04ce0d8c7a4939b121e415c7ce817b0aa256f22c9c593130d168ea148ac8890b13942d18485005501b62f0883d00aa0f8c228865f18ba01b445b8d5480db317441e83e31abe197c22885e100aa4d24b1587a700da04042df93170c221abc36d870d3256450c73c4d4fa5d64c5a695c169228d323636d876f0e19318e46688e505b2236262ed8d507c530263b794b296ff4e5431e483d9dfe381c04285e107e225ec228865f08663024a9591df107a2dfc08291f8981325ecc6a80430bc20214228843307e22f9c32f95152d2a02142198c0589c222c4abf898fab121842066c29f019925ee0028ee692eb456c1608541066245aa458c08727f210ca440c0f701da263a0f7c1ef1ba921a68b88fa11ef91e2e3c5957e8fc71f8c4f4483daafe184435787fb8dbe1c323f1c9dd06ee277a3c5cc8d0c210f8e0028e6684bf00fc976831913d907bebe6900282e35f347264105865e447c4ba40cd8b7e4362045c2731d8d0016002810528e20414002808b019a02b613f91828117022c05694531dfd04ee6818df0820b1f8c0b8810510d201540458005086e0fc441e967b23764e3409d8deb0882133c6c6417182e20f8c0828869011659ecb4d8de282e30414434808b000a21344259207215e53449e44105800a0414c26843702e211742a488b10c8a21a404587b3240e07bc4408de682e31fec082c0ad0f164e4c045897b1bc2491c6198869000a041412f87c10f86481c41b97a92a96362c249834502e1097e21b8c0508ba1524056878b2726022c4bd8de110d2015485d942502de097c41a88812a9637a424984d324593016056878b2726022c4bd8de110d20154426884b215e42eca12816f04bf481c045800507ba0fc401a8cf31a125ea4220825f1b165184a71497b90d23eb400247fb8ff62132434c08b1aed20f642687e30ff7639400243e3811610dc3fd884d08ba0f8c2ae8de08ff7022c00283e329a637823c5c08b0f16481c42688b10fc6195c6de47e381160f8c6f7478b8f160014684828300091e2e045800507c658346df43e3811651ba135c92321750336002802f009e02b40f3843707ba1ecc3db9207215e20cc180837b109a42ec1f9917308be0b4c066408b8fc6022a08ad49b2469022e04583e3000a09fc04787b3215e42ec1569207109a02b4135824d022a001421b8d0323765f4c458845d0c8a152417c83cf211a07bc84046a38ca647c2045c3e3022a001421b80352b0a55d4a4c808b0ca619242a98ef10f761ecc7818f011df21e848558875251605bcbff8e9887c70fc42208005022a00d4141940284d71f8c1f18115000a10dc35180550f1600d404590b1240e05bca4c91bb2fa609ac8059013203e21d480e478ba4460012351cecd07c704543518004867b10b437b41f38de647d208ac1f3022a1f8c0028eff006a022ca0887b283e70bf4056845907e207cc19e824d278e55049238327062d0cf60f9811505fa001419e8153015a4c5c2df80052b0a3394322864d28f24c9c80f433d822a001421b8f7283e702b400283f103e60f8c0f98115000a10dc01a81552512402a0f9c115000a00d4ac2808b0f665ca4a4c8ef0822b00140a981150f160cf47828055000a10dc1f8803501161ecc3db92071066476442687fb20ee46ecb63813b2aea4fd4841844103e63d9a3fdc1150f165a6c782433d815a04543c5824d000a10dc1f887fb088220f401a958501161914903884d2b4209fc19e483d800a10dc01a95750aa615a477d8f0725264a2c15685451d350f8e0a383e28f1702b41f887fb07c74d84220411585fa0f8c80d811505fa3bfc1f1c005086e0fc41f180550f1620f408a938d237604ec2209017099e3cd241ec3e30f1600149ae8005055e09d492d969b20e51e2e05685bf000a1e2c7928115203e054c00284370ad255d23c5c005022a1e2c0ac81411e5a46ec9cd90088f17045480585e1015a00143c58645072209bca7f808e8f17178405693170912001421b88b10f7a213413791b707224ebc85043e38fc610dc056800507c616fc3c5901d262e16fc13a87bd1a8a191432c9479264e42323c5c005086e3c943c5901f0ad2316a3c5c00502a620f400284370f1520f632c8f0287c70f8c00294991d910f8e1f1800529323bd23fdd55900090f8e1f187e382a600121f1c0ad000a178498b84890fc60e44137808f23560f8c77847e3800a) (ReplayFast.packedGroup 6 0x6947524485890a139424082248f9713149c38131019e243c0368b2f1f923ce48118311015e00e424587ca965f01b4262890f019e2cba65fced7161a3a4a597d031161a3cf249acb0d1e5124ae7b281411eca4684840451584f60a2c75a44c5965e1314208805b08aa599c8b1944d24ce17349c29717091a4e0428a90b127ae0a8449a82c131660c7c0818ce304aa24aa49ac6ff0bc20a84a5a862d0dda0d9488291312c35145607a8248898b2cbc0368515204e341401f85ed05fa131472d897b126a04024fac03505165f2a49ac27b13ea49341508311126927d601b827b011a481c42690452072520c7fc48d3aa6e40fa262cf250cba34cc2c087050b7613141f4425f9c8a38dc2f0828506220a8412f4515965e01b407a90270cc217844bd803f1cb6145422b924d0aea545447088e511a64384a1f88e90eba0c447ea4515a312145465f8d01006e1cb613d8fa88a2b040401f866121c250fc2f0803704f627d424696550e5a184437f963711da054c28a89c08e5b198401f83e127ee094419782bf0e5a447c31d49f5806e553c2dd85b5241e23b42a4850d0c1e27d2597cb2f0822016cb3396b124ce16ec9ff50b38b9a42c6886983b04aa0c942504ea5ad62599c208805b24ce16d422a938501fe2222597cb2f191701b48134b2f80da40c40368b2f1916040472d939b006e3a94858843d1db542c6a7993789d4b3b147948ea52d35322e5978fa100da322c7de8eb71f9a54dc13a884d240e212c85790d71f8f42cc0464c8b80da46246454fa180da396a78ec41125c24a0c2e690ca965f01b407a8b2f204e104422a938504912cbe07a866100da178478e951504922cbc8184f9582d62c04463498f8bc25454219920b131d2cbe07a86610bc201b478e951504922cba78ec45708aa3c747e5902f265e395a7bfc14526d93c7622a8b2fa932396a586c0af16190f1615f8727078a2cba736c84d236e555259cc363167138e62f08457232210ca490c92103ad0f8e0ee83e2931f136c4c783ee961b44ec8eb497b86321adc2dd954e907b0c441a0962f2e5a1eda3cfc10107123cc233dc2ad2f6e15022d4c6df22450fe621393970c210f8e1b1982f1f8d0e2601c81dd06c609e43cd80af0f3d045e26592f080db0e2404b81170712539c042800507ba1784036948f296263ac1f185a91d710f8e002805507c61f043e187d906f60fe490096fc87f33c4c6cb98791f350e2608b939307110f8ea128d65000a20f47cd438980da0f8c1fc80870bc213642198435296200141c4827f02a625ec7728ea71d7200dc04887b30f6e20cc8ec849501d619ec1fa497ba536015400290af1f3a4e8482b452589b20fac1f3801b0a164e5a1c4c3f904fe25ec0a9929b00aa13640ae8851010e17842198435022e19848578833284a42ec0b782ad2f4620641c443f9800a3d241fc8b010a4a115c00281170cc21784586827f011e1ecc855962b2bc63b8a1fcc5e10a4a52c400281170cc22c340a083f910f52c361ee8e391c0224be01c80af06c6077413c8f1c87f300140a0827f006a02443d983f91dcd21ee0b188c687f3110c1fc4525800a24bc00283dd00aa149402a800507ba050413f887b26423f6243dc87b2342000c98c492f9c0209fc7008ee50996261a292ce391cca132cb104117822e025c292892f010e4934036492f925e0014709892f000a391c7008e25055e1f043ec90d7027a0d8c139920c8a4b24bc00285251cc921be0a28e128a4b24bc0028e472286380208bc11700d913363ae8b0c822f24bc00281170a4a4e6c7638eb9099a1364700815f27363b9475c8ec707e23dfc7538311077205243cc8af319f6108625284208f330c6435b87070a2514967278117000a149475c44cd800a35c4772804f099914960028525125e045c1f185e1010a52c41ee85a99ae23a54772804f0066132c3cd4525822e24bc00285e107c6021406794b11d4e3a5477284f38aae1b9a08bc92f000a178402a81171c8e0214a58900109e64d1c6db44f3a002033c7be817b27421f140a48267a37a13ca08bc92f000a045c9cd82672286451a133d39b000a415c00282670a4a16a47d08f708b5300ec049826f02be1e62292c0052842389a133c4d908860014487815d10a238e473684950aaa07741388e250b520abc3e087c50846435c437852504ce05bc1b097a2822f1784497811721620214a5880051f2a451e6e996651fb13e5608b80051f2a3bee1398efa9f2b3e54873c2710e9d3e560028f94a163001471c96651ab1045e497800507c6033c8588d65284a1f1443782731df616a41578423022e5a9c78950b1800a24bc1f185e1010a52c40678fd91e8e3e6c142919510791e6601c805507ba42c4a1287c103ba0abc3cc93cb218702aca4650b180aa0f740b7911101564a4277dc74f1e3535960bd980a925f00147738e4f125e450c8584a2d80aa3bea497ca2d1c9e24bc0368089000a0fc42f094b127ae4b142ba828b1aca0a8498b87cf2cfe441400f88e111aa03cc474916907a6430a6b2c5e1119e52c2516d0e700da359400283f1262e16fcb2a8f252cfe162c43483d7146628b42568a2ea1cf01b46b2800507e208fe2f094b1262e1f3c434823e9acb00147ce800521ce451c7ec8d651d71451e8738e4f000a3b9c02a90b12d6e4e82873ce4f000a17849628ee721ce))) (q (ReplayFast.packedGroup 6 0xe8493386d107c21e342c28bcb203e08dc5674a53aab6339a242c45509092866be697fd321e2cbc80f49dd8c2644e4b86496f814223f44b782570cba0864042938109c2137c5a8890d8c1655fc785858509221adc4864959af9a25624b7c2190bda0bf44944567887a01242b3495982ae402a494c4550bc254540428c052701243650c89e503d6294a47ed31d04330864080472d876252ca243c28703ba0abc47e4219843201b424390268a8b1cec2c244878432399c01b854504320284148848703de095c396889d028202443d98ee72342415a44ed7171e91121e10c85452e2e115405085e10596198417d9515090e0a4444e48cbaede1fdc3d7950e913b37547738f4920ae05040c091cf2a8d151610c85451ccd1e961b6837313ba57344f445458142086413d8dd50142151410c81ef006e4c1c04645458432399c10c80a11baa086413d904f006e02343dc8ee70092201422a955d0a8a3d240a194db20ae5a748fd8f9d0dde1ce437a90628a8b02343dc88050bc21984a8a82cb05f6021c458939b0866184482b84c10dde0564ac784b52cdd086608080a100da08646e4854504322432396d24d054224a2243c6610bc2121a2a2cd2b043202842a2932f1bce1cb49264545806e34ac10c85ed05fa0284330854504fe4f0c6f3454588aa1784a8a8487a49a134c2438545004a52ec2dd85b508321bfcbae42198f4a08647d047a58f4a34ac10c97171c3261e470347a5843234ac05087a504ae05c4466924d1c96599470247a58cc25c5c2f682fd1cf23864926854506c652ec46a43e381da557210cc21900da0f8c21c80331a6e3ea21f1c21900da178469b91830f761e8481c92c500da0f8c79e42198472086231ecf312a8e3b3210ccd2b043218f4396c27b119518f622a85e10866493426b84d51a5e17b417e901326f24fdc9038f25109a2abc8404219843208e621c80330e59086610c8661006608e22a2c487249a009422a85e12a2a50ec31e872b0b9616ec20c4487a49a009c01284550bc2545430887070dfe519420cc4d30d36126424684868473134c22a924d2e2e178413f91830f761ecc90387a1215e42ac4268239087a0124a8e954924c2028c2a482ad02de150c20c863d0a7e48c4a4b83fd12de25643ae98de84733a640a0854506c60ab4c1084192b423c0a10cc2cb0682481c42687b706f61ecc85780330bda186c77c843d00925474930950f24ee028c10c82391a5a34a43d2889c9d4b03b4ac34d2b820234ac9978d2b1d4a3bec83480370fea17849628f530ad241d420c82ad0a893bee7788ea5a93234aa699ca550ea2295a695ce71121a57fc7034c439c0e5a247164b2f8dea0aea486c0a11abd21ee21e94e928c651723e5c0492f5d1316143986487a30ed4be2419d9d723f6477d8fbe8143028443d890d098a21ec0ce87cb07a2399a262c0a110f61314486c085289a4e02262c4c5033a028443d97171e1e13140ce8f71014221ecb8b944d12f6058c486938090f7028443d81a5188521ee43d80a12cce016c208926708f611549c285cd2d62131470681691a56443459780f5118e1fb2695d2e1014121ee05084550bc221ea346c7b9100a46f43d98843029e05ec223868d25ed21ee043805b30c621ec219419d833a17b417e80a11887021401d8c4308aa10449c2964498871784042924329ce016cb33841108fa42cc933487bad6210449c293f887a30284b8b84c5249a051c43d419d81420f440ce924d0822236a0cec4c501420f44b8b8191188634ac02d96670822513424692672702424c48f819d11fd34aeb8b944d270210440b18912988702841e89717098a3c4c208944d02c64e0409e891294d303ac25d47f5806e10f4b1243d181420f442f682fd098a11542f0803f082229a49c28e0d02d2231cb2243d187a2028426285872e7610444b587f4965f432c94143d18f96131405083d10bda0bf422a85e1007e104453493852c8a5c4479b43d18bda0bf422a85e118865ac420883d11a56482a3fac4550bc2599cb58955f08651f2e050805b25690f4645896b085ab1584075868483470ee4b8a411386460f42050c06d204e01b476d806d0226068c26284411ff23cf41dc8137055e028212fc27904e63ef20d1c06d0bc2068c9629189098a044c76d85e1258a5054220806d20623fe481c814b09160b520d1c4c50882044c03685e104be4b148c4938c82271f2ca7384c500da34dc0d18fc91daa395479c8f8b1e1e00dc04887bb0f661e84855811283471314220806d29ce1f2c69b87f50346051c0b182cb05f600fc6998ea523122cba752c8c7249934ce3308cbf087a34cc22b8f95131d068e6ff8e1106c600e4188817303461fa44e34d3784f209fc71b4d33ae7663d472b8e5902a25a6c69b817b1096215442187ef0d1b076c34647cb80da539c26287f504f21f2a597c44100da539c13c856b007223b472d47f59d6e38dc7e494431edd1f2ea7384c500da1f2c75b8e371f923dbc21e803530351f2e262806d0bc225ec96287cb0b161fd48168f8b062215b450c47f5898a1f2c2c5897b088215ac1888a188f9725eca7384c500da1f2c72a8153006a024485187f48f9725eca73844123121f2c9c68dfe8f9711040a484410f961fd618897811362169c792816c8f971fd43fb91bd0f7633cc72c817b2d31131626280cf0f96) (q (ReplayFast.packedGroup 6 0xd3e34f834f02d6021c38084550bc21974a8a805f2922303c9a08432869f0d3c34f865d011611542f088b503b207443b8822d22b618fa45ac34f0d3e197422a85e10ede1e0c116863f039e022c8ad434f8d3e1bec32e808b08aa017c2f0970502da303c4c588b521a6088c1a78355123326c44da836d00d626ca45ac65d137e11542f089ab123230441698771116a26ba48ccdbd01d23e0a34fc5e10d3d0dd61ba8bb117460ddc5e640a18b9a028248bc05f08aa021c486c6df1a9d240e0a981571ce123f62f095150e021bec9a0806b301123be9a6805e9197021c2f081f9023e490a45bd34124852276241802a8eaf515c3ab8bf50ebe2f1a3abc7590eae1d445e2486f8e7e1d5c5e4486995fa2bc457d837315e51fc687988cf22ae1d22064ca3701925eb451947e383a262940ec478b936627044e1878b13891e964d989c306e626d23c6c97112f212dc481474984e6407a33fc4dd2eb9168e22a862d2226103229bc9c3160a26ea182c145060914263639702890b11548af4401afee28da1fec3fd17522eca1fec3fd07020ddc5d743fd97360dcc5d043ad845a0b0431f437596a62eac1b68bb4860f2e74514837307022852111d8330446096a182c9b106ea26ca170c3b1075a18fa111d09f0445051617081451ced0b860ac81411eb10b6ebf8886f1cc508962df805e84334d0409441f18e4a15ec3c941a197a62ff45f78749178505160a28e1e833b2c543a28b188177246448b84b111dd02e60a981571ced0286b7493a924cd022e9c9805f8116017c645408b80be028410c808b017207bc12b85e12dae021492693810176360c6e98db71ae20604c9191f716520abc59e915b075a592c11240bb80be086404580b90bc25b5c042924d033a022c2f0821901725b5c02f81a10116178410c80b9014202149c096d73246017c05d805f0432022c05c80a103de095c0b08adf06c622720d0c13d1e56599474a40bb83de095c16d89df0e0a1e943f198f913c102e616582fb0909022e050805f1baa017c47e808b014207bc12b8219010a4e0405d8f1b324602e205dc05f01160864042938109be3f6475c8447009223f47df85ed198202840f78273055e57ec3228928811708640d0805f014223f40f78257010a4e0422a99230116081c26d85e122be0864019805f0176100413788cb05c1022e10c808527020684c9180a111fa017c0f78257060a169c01983070116543c3d487f103ba0c440f8408b9d2a022c59c430784de0b840ee9432860b339c908957e85c302e474a42db90d23eda0d0c05f014223f40f7825704322d4413780852702137c02f82e1060a0c1c194832b05f64ddc0d08c791a1a0b04023844705b50b8610c8b51010a4e0427084df1252197448640bb85f6599463c405f82021424050806d1b920284036821900be14241708085249a02ec81c8f3d1db6439c7fc40bb80da142410c808500be49348c480a105c2057c26c803304ae3b6c7fc8049046e1e64188892d01750b86042924d291e63ac14e92e7088206441708dc71b0235bc0c083fc8a13040410c805f014214242f682fd090a02149c085e12dae4934c918de71b1236f41b196131b3a058409e89b28a13086404293810bc2017cb6b80a10bda0bf4242992308aa457c12b84d509ae4934284804327ee0fbc79291cb046e599477c8e991e0615641b18b428a1317b417e84850bc25b5c042924d1d9a3cc4c3c9012890b02149c08455249a1784330829d25ce5454c1b933f0b962592240c6eb23091006042804327ee1fea02fc05f02010b8681c93c11e79017e02f82e100da02846e443fd9b0209e4887850885c308642f682fd05c20ff402f806d080201b402f8eda880359947fc43fd8bc2021422b8433040e198414e951509090b8602f8219014201b41fe82e087ff39b4b4542e185c23fd4b328ed685c30b848c490391db6012445b8f3c85c30b84b41844085c32d4413791890aca50d42d382e1304d0ff610c829d26064b9c356831904f20c444f642e18fee630205cc36313bd017e10c80b900be23f4050939b010a4e0426084550bda0bf42f0915f2416377cabf84891aee40446c440b9814223f4170805f07fa0a1405c43fd9b7235fc6b68f7f1b750b8647e8219010a4e042f682fd014213844948b510cba095c48640b99aee379c3a78d8880d748c4b1d918480bf0864042938111fa25bc02f84c108aa17b417e80a10bc2457c021920b2c8a4b4c12b957f0ff6263c9ab865d07fa08940f2806b2f9a5ff44ac8481203d01ae112865d0c1a09bc04293813246136c01984550bc219fc2b182c100d6150432180df080202e4564406b8c8a09bc22a862d081a011c03587af06f64064427846526fa0b844ef837313d10ff622a83ff07fa14dc24185a30c8519fe32280330a921194426884f0fe20dec035800b2ed9158e0c6872f0a81121671c89dc8903158c76640658fee4764032405f814223f410c805f0c8a197433f896f010a4e0412b848500ba1614240467f92b22862240c48109ca128433f80ff0f191206341848108fa1e363658ace890b08644b7804300be02149c08a5309091e2e39e98de8c733b34798900b1586404a02fc0a1043223f44b780430bc202149c084550f1616ec12b863900be2dfc2008c892dbd18e622a84850dca1b7c31c822d0c7e4f8c16084030642) (ReplayFast.packedGroup 6 0x55da2d4cff32ea216a231dd02d1cc2407c77082af24b6234a318c5a30bc2017c2df8611095600f498b848f287e032436186310c5a5dac48e83668c7313340a986390aaa409231cd1890ecd184e0a98e591bfe1d3c70845a99fe639140a9876683bf017c2f081de890b238424290f48b47017c11280b900da178498b86112cfe16147859045069e43d424294548a7339140ac8ff48a5b395c09f8e10898f17841099153098d14ae139827f1c891486b19863a899b39642ac8e54895702e420b88ee8833290c20c8c3f2bad12165de862888332f745ed873d17b1100624f84aa8173017c99280b887174f5c02f953b07a60e121b7c085055e382a18fc0f3007a4da20bfc38b1c56155471940b980be303c20080b902fe49341b78455003e14240138019004a017ca4885e1063e228433f84190b7a3c948dc83d727ae0f4a200c0b902fe017c607831f08021974c0144018172017c923836f017205fc926805f181e0c7c22a801f0a12009c01297172922178420c867f220a434c365848521ed0e1692693d7220a235446c837311d50c7e22a80b902fe493400f8509004a017ca488707063d0dbe22a80b902fe493400f8509004a017ca4882cb260254ec17d85bd063f1bfc20c417f8172017c1128f25260205fc1b7831f06520f4a1b7c17f00be08941b780b90bc24c047928455070a1bfc3068fa331990e1605c805f248e08942f080b90c22017c9808f2502fe43cc1b783852922483c897913d270105fe02f822506de02e4b8b838526023c94200832921a61334383910f02fd133620083210172089479286d300be4c04869832906de491c242c05f01725c5c1c29491241e05fc9c0909d2976258446888cd11b20b4480f44018bda576c02f822506de02e41c29491080207fc2429247241d1216b8b910506764e02200c05f044a0dbc05c9717220a0e149808f25248e05fe02f80b92922483c365938111d2235446688d902fe0dcc472860d11d50dbe02f80b90bc20e149808f2529221154309861706de040c99f8019004e083c86994b30fe10e1619984550bc20cdca8a8bd70cc20b0210bc447042d0e0e5b88a9686f33594c0f8ea686e3115402d85090b9a42b403f40f181e201d4add90ac8247048c1b887590ebe29921b8ca330ea228d21b7d121169e08321a7c77d11d50d368b697f725c61d8453342d785ae0d3458d876116150d363b184cc85af2c54589875f16110b3e51089c2859b59d40c389e7059a283a0e1ca450ab65d3a0c2c1c30309074652f8a630e7a29820e1c1c114c61d0453041c18eba1d2c533418785ae0b3c4ed41859a66296205cc05f012e02e2096c45500b6142401e807f24ce07dc0719748824328c4512837314c102e602f85bf0171047608e812107060de450f412193de0dc44f8411d936626b41b789b481af04bc0c281872e9102e61a7805f01ae02e432d8455121902e632d85e1017205ac08e81212485047604580d7025a047205cc08b01ae04745a790f300be02e40649231025902e605c81c1136a270c0ff83811361070605c8384825b017c2f0861721e607fc183412394c2297c3aa8a30823b022c32d80d708aa017c31c863f023a2d242d481230f9a0704290918f06620e941cf807506b651ec0934123824605ac04393810242017c08e830725f64c5a092ca23145e0dcc52c4123823a017c22a808b01ae18e431f81232de208349a7934b070a2c04094812d038648c420080b88247048c58088c70f4a648c9c041238c72017c22a808b01ae18fc2f092c52bce18e404393810bc2022c02f8485023a115406b863f181e061c09281230a7207441a893a903f1074602f84550116035c31c863f023a070c5a4876e823b18e402f811d03a21834a4041d1823a017c22a808b01ae18e431f81d102d606f4295834d18161aa498b452bade208349a797f5025d0d36045805f01ae04740e8816b010e1c742f09381258a0484270834d1196589c02e953e869b035c29641d1823a017c22a808b01ae18e431f834d03a2168c7ca9381324614ac3b6835a8b4704ac26f8584869b017c22a808b01ae18e431f83a3038a0f4c1a68359041a4ef489e9381024a168c3b7c35b031214b67858b3a86b72c043c5411d80be115404580d70c7218fc296811d03ae05ac2f0835a823b11540b580870bc2047232dc0871f290e164da89c3070a26b2296c05f08aa022c06b86390c7e07640e7852d160206242c2452d81ae231c9c0852d0b0918fe1eb970502da26d446391710b52270c1c089b1269627043aa8fb48b5318342d4820c8c73035c31c816b122e529231cc0d708aa017ca528903118e2432095c12902565fd4a3d435ba58a161206bc0d7069f4c9402f422399f660c206bc34f0cba022c22a85e101ae43ec1ad90d30656088a06bc61b0bda017c0f3808b0e7619741a7865b08aa178406b83c70d3e1dc41d640d78c3617b402f81e701161cec32e834f0cb611542f095152922035c0b581c90376021c60786390e0222da31cc65d2a361e543c8934b0e4e1c7ca3d983481af186c2f6805f03ce022c39d865d069e196ca4884550bc21a7c38086fb12ce51ec035863903aa0b8460788fd01ae3e547d6463988aa070c3b7857b024e18fc58082ad182218e232dd70502da26f468390a1137e304432d889f105616ba1a7c05f264a0d3a08ec11d0865)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10f47b940f18a1a072c289407580be061439b807506b616140e080f081e731ec079431f944a29841bb8a1a860b0a6c41341fd8b0a07020c2c07500be0d6c2df861131c632f4078d04501af001483140778cb2193480e4075812e0d7c0c2805b00ee0a6c0798f0b0b0a0f4c198839f00ea07fc59d4075807a01e403a8b3a80ef061401e805b00be0d7c3b696db0c325c3428488a301e61614078824d2d7a01dc1e9840d073e25a406b816a81e318642de85b7007a017c39b831f00f200a40fe81c70c8203c410c839f070a0c120c2c05f06be1db4413826f05361cdc1da8185203e4204831908d1e0637cc21c86510092164a0c2c18512061aaa1c5cac9005622843764385960214da073c48101ce44121afc8270536017c161835b0246407c831908d1e0619441598a0e86b759fc98b4185839606120e0c35b0382297c3a38a6286b7296c52b874514a90d66213896483e70a340f94355b15e1a8219dc4d50b550cdebe68df086670bac998431b89a62dba058c0b11f5d0b9e0a6970a85a71d6443742c18d8e222213ecfed00bd090633297b0847f10dc8c4422ba1362062112c5ed126108862168602841b017c6634201865e167a0f8c059044107161f088c8834330b4ae8419988924b3a095c429075d034613e9746816b0cdc05a40c98392020205ccc63203d02d619982c12fbd022e1698a0480e7037c0cc406d82aa14b202fc05f0bc2034432e9317091217b403680b90256032438280730ee2022c37798cd08ae08fa039c05f0bda01b405c812b0192034432e8225034212ac0e285e128321bec3808705262e4d341c8807303fe02d40f8857b08ae4e6c7068169123107c624486ef047d02d60ff97cf0f261c9c918833b2e92080405a8490838b06842f6806d017204ac06480d10e022b420d0c05f01a217b403680b90256032438286ef03424c5c244823e834317b403680b90256032402f808b01a2197411281a10bc25064382939b03e238340b48c111ff1068602f8225034200f42f6806d017204ac06480d10ed61974045870126961b441088323064208ac12041a180da02e4068865d0116105c0e240d180be025c02f934d0b7e011498b9393034217b403680b902560324068820d247e142c282924d228a01dc16b420d80be4e4c22b85bf008a06842f6806d017204ac064835b0c1a0d641af8a2705cd034602f934d0b7e4c5c9c985ed00da02e409580c9034217841c2923f0dfe142c2828fa3228a14ac31d8077041a183406898cc80ef0f5c1aa80770fc5034621a852b0636409c7fc80d11cb50e1603680b900be4e4c0d085ed025603241ad860d0b0a3c2c29589f686bf16fc0229145041a084c1aa825b3066434c9e6435ba726353c34786db21e2174c29042e78c1a0b9c5a688bb2246131a16bc0270421068602f809700be068498b967f272617b403680b90256032416b924d0a0a14ac1ad860d119d0d6e4b1904485af017c9c981a108ae01b405c93172cfe08942f6812b01920d6c306835f070a0b5c4674385808a0d7c013915704261cac891435f808a115c3fd435ba72617846a7868f0db659b41d6435988ae1784106820f0d62457c01381e30faa436a1a6c6810d1e1c3212dc327066e096a0d0c05f012e17b403680b9025603240d09155044a017c2f09393262e0d6437f85010a0a14ac31d834d0d8651dc316863712c610ca1acc05f034202e49a693172caa1c8a16bd01f04ea39820d0c2250bda01b405c812b0192017c2f081a10c1a083498b90f7045647b437f989f28ed0b3e7f98ff705763fd20efc03d2242453c9de835f00f106860ef82250bda01b405c812b0192017c2f0839104de506431d9419262e59fc1c8826f0d5e0b3c280850b0a0a0b5c4b1843306365bb419094b30342054c266431ba83251ec1fc86131ff10b3e38685851e161b6c0d0423fa062409c1ff903883bf017c330947e82570bf467b40c98172017c2f0812b08ae03240ef865d0e4a0c6c5bd823f0759077e06483b50256115c05c805f00da1784255939b2a760894b4286110c2e191413783d703be4c5c1678231049e55dc5a6838b066216a48b585630a921c74355853923020b6a167c5e102560324255805f007a54ec11286110c2e0f5c98b8359059e1cbc1e990a7277a03ca1acc01f25e644f2167c5e1017204ac06484ab00be54ec11293172d0a115c0ef939b249a10ccc9182cf0e3a0d6a167d0f1007a115c4ba86430456589c108423f8cc20a6c30c41dfa1e2302c3b983590d025dfc69840c98256115c05c85e1019219743928b7b0c2103260ef866100be17841129685095604ac22b80b900da168c47780772736457c5a7823f00be17849cd9685017201b41c298db0b52075c064891d0a6508fe167924d047e23648b88440859f5fec2d481691c1a0b3ca2a45a380be089498b84ab025600f42d1801f004e4bcc10845a9a05a3b847308145087a1d9a2d1c5e10c2e4e6c98b968508ae493421984db324612142d18ebb2779168e0fc8b0102d621a2242cebb28f5077e2f081de85b311047c541df844a1842095c12b044a1a7a0e2ca2b13c628f416c8ff88257017c04b805f03be09bc2d184ab007a022c05c806d0bc218ec31893170b7e50fc31c85e100da02e402f85a90c220f5c13784850e3a071427d812b0c261aac463862882570f5c09597a3073e) (q (ReplayFast.packedGroup 6 0x1774a2495a3230e169c377957f091203146be858112ee5b3c2b740c584de195c0ff823101da502c0629844870f133409085370aa610e4a81884d034e46dc32b94491de25e1c67e8f1e83ff46041c3838115c207fc57c463b800a396a266c537024218fc266863b000a154ca248dfe8b87122c78f45218b0200fc20883e9091a26242dc924700b60a9cb3e8941257e170c98697e512d2424c290463f824218fc32086570c86196ea8b8d508c8738b432b92028c7f18fc74286418a6e18ec090463f8242195c29b863f0b02154c13b82a716ed18fe09085370c7e15243208e710872195c2a49503109a130c473941e8c8310e436495028c7f048429b863b1ce210e432b854d098625dca7a463b887248aa1e8c6ef07a1184e02d847f08f62c9401545a382aa537a090c12120bd146e13a95ee824314dc09085a30a361efc3098dd48a37146c733463980c200aa31bc6db0705184e82785b71dcd170e05a869b08aa472438f86df319a1e422dec3111fad168e09085371dce146c733890f019e3d240c9904f1992409a25bc159096d146e2a28ee686f30de49774519a046648479c44bb807e5b7c9ab92c2896f56e423c44a58d06506a1bcc2a512810d0e0aa923c863f168c73141218a6e12dc0428121063e0de4bcf8d0f1a223e746ea84a5091212ec246848f283a13641a18f4889773e742ab85871baa16f47ce44a59baa3e7407785571a22343c18f80852afe169c25d84a5248e16e490786e7283a0cec7a444bb9f3a155c2c3904f1baa3e7407780f7158112966ea81ef020201bc01997310f5d0de67ce81212a2d0c7e20b96df09123e746ea84bb204d048625b80850a6e0484bcf831f00b61044b58966724ce342c4b4910d0a410c7e9538131204e3e742ab91971dcd048625b81210327599cb588b512506170c0e24121896e010c29b81932caa4a9c3098a4d0a16141ca028a550a3614644ea8a63213a0ec418f95050241064e02180852afe2d44523826f0c2650140c98a3107720b6424a84a51499064e67d819306f22752309c5870c26295225bc537096e399c7ce8dd524d61ecc85796891dcd18c6077955c896f188c25b46258dc2413a311c4111312599c27681c48c27155c2a58f988b87080c78e44b78a6e3e7481394211dcd129624f86830d2a170cc2984a5064a038c36881fb16fa12dc54c4227a23e089c87246038a0e4a9a2eac7e90fd6027c1bd940a897759cc24a883910b212ea2dec0ef01ee267a25dc0ef0aae12ea2dbc0490db116ae0a48a708b53435c0ee94752186535a2d1c5b31dc5167e93687868b27054c41e4563ac2e5b122a2c4470b6514de809907d20ae1da477c45338b324b02296c05b221a120c290c2053075133620884cc89eb10f42d944ed807e016c20892e119de499a268c0ff0581133632b8a3c873b03b44d1431d8cae161c2768a5480a30a3c32585d90566112444884d121aa45d48f090ef2c1e188c10d85c900a20e7418e44c785862e5a206d4cb27de13da1ffc0c7077b4f6c27b43838e22440c922435f851e45f21add70f0b650b4e16582fb0536491c2df955326e10adeacd970084930c447e941ebad620714b3341e980be1cec124914903d65b9c15b800500be09240f485450a0a599c82141e9856e017c12481eb03d21514282931704ae407419b89e6856f07ac1af424980be07ac39d840d024607420f5c1e900be01da0f4c249070609242ac873b00be19347d983bd056e0b4c8a481c10e760d6c89091552c8e04045a28ba103d607a45e0860f16d10b4e2ac873b05a61cdc1ff42d38c9a156439d82d3098e41cc26684f517f21d445fb44f58e7e1d145fa44cd993e302c2dd9700898f156416984390e76130c37a815109ea2fe44be885d0e8a20745fa85d7181612062dd86108493092438b8480881b1cec02f967f21d6525c36986cb287e553c9b383e7064a0c8c3418017082e1284c4d840c89571cec5f9873722920ffa240c64d0e76017c240914914c5120602f864d0e76120453181238e6e048a240d4cd14c50196019806487ff53343ab42d385a61d345e3424988721564002931d0bda0bf402f8d451d06410c1248df1005e0fe613f88ec87a7051c0a58e74875f054c73a813f1c390e7e13f977c872305348e84385b1c61cc4372843287071cec2c5835f8ab229521aec28b028202443dd87a116b90b36b7b84cb1e89096e0028db480cb0c4413c84cb0f360d8c09e91d30fbe01943ed41858bbe0614b0541fd8586283a0efc0492f11061644d862481e70c8c19082c905f101de03b82cd200501d604b807481af2a541c1407583fa01d43a4825b264a035c31d407580ea061412d80f300be45240e08505262d061603a825b01e6017c0c240f381e645540ef40f3807a183c1ae914f224203ca166c64f20c1096e03a835f0dfe07f402f82c3229201142df931706b6123428585050382407c12d8607059a4514878952521e61754a3b42cd8116076408c90fa84b7628c12d82cc86bf01d488d9589262d07f603a81fd053616fc98b848d26c2220cc51923f05a30c9ca64850883fb01d498b829b07221b74975419d833a1d743a58b22830b45240fe408b900e06145b9808a830b28c41688a0e80eb01d40c281612705061603a805f0b7e4c5c1ad848d248e186430893730536638ca928cbd203e321c6328d191a96) (ReplayFast.packedGroup 6 0xb348324051814201441278eeb02a60a3c04787bb1302431c2d396b0849f06cc050815300a2093c147857b011e1eec4c0901911320b6c32582b326ea45d41e882de85b7023c3db91d908a6414c16d8f4d006a02bc20891631312599cb5e8489117a60ea16dc45303120574b8e92312345093e1478159011e1ee4402848b2f3e272a028cee702a60a3c04797990f6642bc3dd8899203240ac67a8cf900a102860d9857b08ae53c416d833d1a26414443a93d7075a00fc208916301420dc42e5824f25850eb643a816f1dd240a4a1287c10737054c01a920727b10cf616d81b3067a016c3928457007e10448b192670b96413c9eb8989075a0fa421885e930c60b0219ec28f2516054c19e8ee31d2a21d40b78d090f761ecc3d090ab30910cf6147808f0f6642ac3dd87a1051e4a2c18f90231e724e6443a42db851606cc16d82a7082227ca16dd28b05b63ba481498b91e950b6e14784e725160b6c19e8ed51e72023c3dd87a10a320abc8d3433d89ce4a2c16d828f063e3a542648986863f1c942bd8443018a023c0b787b3067a0bfa166c1791dd109968288fff20463b8c221831e836709940c982cd00a6099401d90e304de4e1c09880cf121e017c2f6839b036635cc804900f1e5a132cc2741b3876e3fe40d98f30876f2c3479a439b80a6017c43c82cd04ca033c04b897b076e0e6c32880052a4e3f2a1dbc03b012e4e1c4bd90e304de04c448783b70ca2173c22e8537002625541888f188b9f19441ee85df03665bbc7ad43b7921e0eda29bc5df05625e149568fcd1e32003c97e445d8992130c79d43b7800a2c347a0439b800a40d2166c05304ca4e1c09880cf012e243c02f839b200e40047df8f2b31220b34ae3439b80a6017c132803b21c609bc0678097121e07b64bd81ed209e0adc7a441eda0a63d347ee81ed2a4d0ade05795c284cb014c02f81eb04ca18ec733826580a617b413282fd07360edc80f85810e0a1af436082b6876f017c0f585ed05fa001402f8879076e40f481f86bd006a09bcb0343b7800a410c01a85530ca23faa1cdc26500a600141cd825b20710e6e002825b0dc240c2132c26500a6343c8318d110b021c1435e82b7856e51e464e932684cb189482b425b807e1044b3396b100b616ec248847b0c2610ac20341c3ab9e173c9ab83ee836b10f4c0e4179856611242ef8275183242643e0867e824b3b1c0c08f2a818b4fac047405380a6031480d411ba00a042e0028ffa80a7188c021810b018a14dc029811b024a3a8ca02952d1d21049608d8043024a05ec0bc9405032205f20bcc1930df504962a98439008611749539405109604c48d08f1282373df4763855704ca3fcc0c98db701de4a9c098815f30ba3caa029c0c51d9a042c2c38537018a188c0298f83038605ec95389d3032249b4bc9811b31525bb409240538216031429b8cd919aa3df47ff8ec7088e154426195a700a621742ec951080a705ec26195a702a2217443390af108654443f793a102f2029c29385db036a014c38c839b076d042e31180c505f614dc37387270e5e096c3df810b1d91096e12d872f0e46058404c80b508720a8c32e855308ba212c857863c8e4710e476485530e451cbe12d81930f7e36e212dc72f04b610e40028ec50aa61174a8992268e5f10e406792a7121e3fd40988f2d07ba5d62393c537018a188c393872f0dce1cdeaff8ecc8e5f064c6de47278dce1c9c00295ff1d891c9e37380051b6a243c49a4723a59a117238fc0051f791bee0028ff88dcf1b9c6db87bf254e3ffc098815b29be3cac59988608dcf033c7ff890f03263cac7f983dd087e5d0a311c0c5203e14dc80186e70df600143118e45000a3decc3392348dcf1b9c80186fb9c9a0a0c21c8553321236f2373d0030dce0bec00286fb1c8a154ca2696672d62123424785a7050200147228c490b0260ac728941d054e24f2205c6c508151c1eb588411007e4bbc961842b0b32458a37dc4390aa6316a373c6fb1c9a1b9c80546fb9c8e0a0c7ff84c30a9612da373c2830a9b130c2a684b6857700147fa85390df20aea372d019113242bc02846ddae920dc2369c08f0f7246f42ab97248d9356043d991c08d5735a40bb8d668d4300146ff469f85560a344fc417d81d605f2345c0eb13190cae196832b17c91a0661d888700165d5a263c2b3098d19fe00090d48cfb0c44c8d407380e6075a0ffcc431abd00360ff800c899b111c2664379a0662c3479f4121800a40ca062c379018a0484330c00520810e1e13a8c5e86f30de40c983868cbb5b5c2f3845509b20214923941d06ce0cea321c0ed0a4303ac6cf43878a6e04840628553087237bc22e96091dfd0de61c38643018a344c09085370c463a04b33848d08222624359944d06f25cf469f908b283a16042a982a704fe24f21bcc37913ea3c1a1bcc28b0a420de2321c0c51d02048406285371bde00bc9c5463f8dc241c22adc2751f8d133601787ca870f04840628e81293241c2062c1210a6e18fc06284cd070e033c22086572a3e21543f7855b2e49190633e868a8c7f03140c984cc8adf0f74ba1451fa9f655fa18ed4491db507fe8ba851f21dd03162669693099a048432b853708720314953831d0aa62954283957f0b4e568a062c4cd0086048432b853708720e1c0b080990aa6540c426884b109e069c04f90d706f6))) (q (ReplayFast.packedGroup 6 0x9d4322804b02a6160404787bb130216cc76a83dd063e1bbcb6791e51d2a5d64772431f8c8a461a132c05f0112099413a8051036619140ac808f0f661ee44198805063e122c4e5431f80be3ba4814831f24e2416229bc07724d114be21b951889eb1bcc37a900c899720cc9ad9000898f180421941b5887206d2231c2b11e01117602d84550a1200f436e445b88f61432225c71703090f7e1888153017d0f467b1936b20fd0f3637c88172e690d7e14780770119089613b827f14a107f64c08c46836719dc02f867480ef1eec37287b280a306cc02f81eb00a23fe4002900300a307f40d9805f00a201dc1124247994604020fecee70366014402f90610566017c03b81fc844b00141618a0f055e0ac476f41d19fba40ac6d08f4c836706cc80d81b300a208940c981d11d02196477f843d0ad23f12112c1d1036619820e8d05f036707440c981b30df6400a0d9c1d1019e014439d870f254e06cc32a873b0de60eec5e6871d209e157c5f841d1844a07441af8ce3079a599cb58841100b64b8494181c5048e499c363910d27ae42b21e6c3cd06be1bea1e6d00306bf08941af841125065ac4101827713e50d7e1af845b00a10d7e02886f306bd074602881d1079a1bc480543cd80a21cec1e6865314c2112c0e886fb079b400c0e8c225007e014439d865507be0f3437786f1078e0f4402d84110ad2074452a43d1800a0f420e8c73b0b0a0744229852f080d0f36028873b08ba112c1e6445d80a20f7c22dc569000a0c72225d6670d5e03fc38443df80a20d7c378904e86bf0d7c02843cd8caa29821e3cb4922422d3c8759550876f19545ef435f8caa399c1af8ee6844b5a4c112439587be218c21195df08b506ce32981b2844b0e547268051076e0e541e383cd1d6a00d411297d6879b5ac42d38653295a1eec9038981109a565c23143c7876e0e5438f8051076e0e5401b8295000a5f5c76243b7872a400a1cdc43d1c0d0e5602886550d3d06ce3798a6080db055437892812f421ee421197e680a3014403680cf254e243c0c981310366407c1ca805f05865c648ea8ef7161a3a7a1cac3951dee3a7c7708f070992122c21b865719350e5621e8005206e3d0c824855d091614da0d9c1b300da01440c9890f019e0eda0d9c06d0326243c1e381b3012e3fe41ee80550f3d06ce03683c7019e402c0d9806d00a20f1c2bd8193121e0e54c398ff91e620e6c8eb4395836601442bd8394878f06cc028806d032600141e3805f012e0b0c050897b141e286c1598248878f00142bd80cf23ce29542ae876920650ede0028cbe8737217441998f285bf1944780406d80a206cc036805f05be407c00297190736382c7308e8b08a610448b196b1056643b45c8439b9e0605e484642df80a201b402f81eb0df601b402f81eb03660144036805f000a17b417e803f0af602841cd8c4f076e157472b84d328be1c1442894792d9e0b7c30883c7079a071c1f09236876f397c2638dfe87370144036805f000a02841c988b9073621321c9c00520850286328904280db01440d9806d203e338c1c98ecf19d200147fd84530822458c050831b2042107cb0e987305722e421c9c06d00a206cc7268ce3203e1bec02d84530a120284ba083931da200d43da43938df6114c671805b0a12028401a9741267501b602881b300da344c74086612116114c02d91630b8a1424050973d07263c1401a84f4872710f4b9e803529d501b602881b308ba01b41db84530822458c32b84cb1312599c3598599261a4b04153967c80db001432b8c4b1bfe398421e857b00da397c159844b1cae0a341c986ef2d9e0b7c1da8be28897195c2ae848b2b5a32dc426406d800a195c9458e1100da395c9eb852b089501b600284e70aba122c03685378992337a22ec0510cae117420892690f76260486285a7131113d621d8c928997016c2298509082202844b6986288bb195c01a804b28891036245855d17750f4672b84f51dad0ede3b48e0a872b157452a4371883a1ef20f6c2b324e5014602880cf03da3ffc1b8805f121e025c8038f2b02ae3efcc489871015e20c497c4371819e3ffc8028ec7121e064c5a88f2b1fe609bc221992083db01441b8809704e6243c02f80cf03d90dd620395d311390dc602880cf06e2419c7769055121e064c7a7833d20590dc602880cf0366413c5a8826f121e15ec067808506e23ba47a580af06c6570caf090650fbe115c39283950f4263342eb925486e32d449538131121e033c04286f906e255fc2d38f490992122cc6284f72426219410389812f3e5e1a1b8c6f9026212247a484c9015e44ec27b433d888615ba028d00300a2399a16fc7910f2a42749a5837480a3054c02881b305be418c2ba945f0e0a1b04b678f49006a5974057803509121eec3db87a123b2031c1888b5d00be34547ee94790b7e4c9a16fc05105be05e477342df84b6017c775824fa64640aa028c0511c8e054c0d98051203e391c802824f1d8e401c22485d9050600d4c1f909885b74b441f742cd8df20f74264944f103a20d442e840c849f336c67180a1049e3ffc43a816f1c8e40147638ff305060312127ccdb19c6093c050c57b082202842e690ad0636229a127cec71fe6110c1ee928b1e565d0c802405180a2399a050c72500b615ec208983b24ce1734a61849d2269014683180a100a2) (q (ReplayFast.packedGroup 6 0x9bc2a0843d161a359a2a0d9211b1108ce22c805f1af2116402f85411b3e05442b282332d8d150622c805f2d061732290d31725aa0c1204ec4a70139147e2f884f8813b148404e8d5f02b2147c14b808f240e21346ce965f1aed147e0ac8d791b3e10f42b29574813b148404e851f1abe37c46f78159052e194c0478df30f724a2c2ae88052996362228fc5211abe147c14b854d1bcd0276290809d1a9a35e41b8c15922b20a5c1b8409d887a15040ac843d01391506c4a8d608a43116402f8df0894f150498e84a716a209bc29086490b9b2c346c5452188761574230843b109a069c42597612b62362a253c541263a5a0c2ae8157310a10ec230884d034e46dc2e684a70467148411945cd9b3e1be493d45c398e636722c2c009014915be6d181008a8352646af406d850601b229ccd650d550f562ef83d48a5f293c6bb452b81ee03ac4c5451f8dc237a228cd3850995143e7b080130201132e2dd84ca81cf461437480e68a1301248f544db882e572c40444cba6e622c225bd8f110011036c908f4087eb397c98e904687db1b7cad483ada21255fa167d5ff059d0e562ee8283247642643d982ad215e4edc17f438b8062559217fc66518d90b3eb3194991c0d0aeeb9593db2745099676f805f1db9093e757805f1d6108360a5991b30d1004e26485df30e209e43d08013103d07d61b08e3e83db0a04c90413f827e33720e8d4ff0681064e01b93592a89046e13f9436817b192c05e4111892a2e92085c00520610146085824f02160144088825b0ce5044602881b30216064c08881030c8a017c08d870703da07d40e88e0f161a39220fac265250507460e88ec9201a3cb4364900883a309fc4eb808f0f76481c4c0884d2b6e311c80a411b80be042c2088193022200fc02886451ffe401472386f90506056401a8d09223a1eec3dc8423130220142fd83ed09ed042e08d80cf021604440288645036619cc2c087052d9e400c0e88ec51c8a103479441d18222393a08dc10b022201443228673200614bc08d92a7121e025c5a8813104de182c0028ff51ffa1574ab4851f109a132486b8e91253a3c5a08dc111200614bc0288645000a391429c852b0f79042e08d80cf00be044402881d1021607442978645000a4a6472241d18366017c7638ff3200a391c02a82831a12136c26587b28237017c08880510c8a06cc08d92a7121e04c40e8852f03ea4034a988f3283eb017c5a8826f03a207d42bd852f041a3b247fa8f2d00aa0f741b1842509824b7417f849302de0fd4a1c8834841b09bc1ca41f583ea3b3c7fd8b03202907d60fa8ec91fea2c0c80441f58df2001416741d180be3b1c7ff8ff3200a3cac02a86f90886122c2648cc9059a13dc80085d70419046e08880510366017c322811b03a24a2c0fa852f0576392470795690df2275c2ae84c92bbd0aee14180051fea14e41ca41f580a206cc02f811103a21c94945857b023619147638fff1fe646a47238f2b00aa1be4221828309920b342eb81f5110e21741d685fa83a3044408d80510c8a074402881110c8a001415d41d19ffe40148008e470a960a0c0e842bb85763fda088c111049e04441c5825b0ce6014222ec41100b65f945c1966687170444028810300be06cc0c98707044a07b4153841125060994580816b15cd0996208805b24ce25a404382052d61093e20889892cce0714b33848d091e513402d803f00a2040c22a81b322c614242c086270b9618b4a0e869b004a009c37e86ed071659243c741ed8822016c9338455093a0c6c20f845c835b06b427441d1a2b2108c25b411180a2191408881d103da033c132824f1dbe4a946ff440daf522374a8e4265800a10f44fa8e5f2ed2117a0f6c051022219cc0e881ed1db6093e00281d083db19140f6890f012e2d444bd860b0c1a0b0c157957f1402284c07f837706d6280a0f6c1ed000a093a0f6c005051607b42069034849f397cbb488b883a3014408886730366074406787050b025b3c7738e67051600d40a98f4901221eec3d082b516ba40aa0e8cee700a204443398645049e399c487809716a225ec305860d2afe03fc1b581d120563ce405795c32045074613981d1060e0acc1da8be0849f413c0ac8179049d044613281110a1e033c31d450f82220994028864500be012c2878519121e150477995311d3515065a8826f254e04c41ca8ef08a330144322805f0096099408886a10a1f0014287890f0ed240cca988f3e872b1be42ae83948a1f001472b8e5d2d36157442691b7034e170a088c2650222033c73344db8b02134c43a91e50f9e143c0dd877b054e035a106c85d0af61c940fad0af106653b4aa585c5092619ec106411184ca017c02881b3007e14647348ee920a240a4953890f16a204c47a584c9145a02bc82c81110af61c940b782ff0a82136c06e956b236650045648325066a07d403c451984ca0144322805f00960a342c285190ade3b8c700890f32423a5228cc28d1caa243c28c458582624a9c8d4456f80a21914132805f009606cc2b7890f0b0a62fc7a24585891632dcb51456f9cc63174732857b25161c9470984c90df2015416685d70dee221c42e9787075b616427b431f8f926032132c0510c8a017c025827504ca191492e426580a206cc132805f04ea0c7c1d68ee92052416402a803502a64ca49ad431f80be) (ReplayFast.packedGroup 6 0x57c049826f062203b404188f70b521ea217fc0332b56012421e8f1306120c4407688f685eb034477c410d821a3bc4c588fa4847f04dc0b994692f2a1f02086d68316a209bc14c803102023bc47a9843d00920d8c057823f11ae0432178c319091e1ad211fc1dd06c20daca6b80ff100255fc3f98b8a843b1efcc5884408007013404e800283ff05cc9d893ec81630e04be14003800602c40ff88930086462c77f927d1d5a3c040808e991e1a1f4c3d0987083ff07fc21e8043043a49f4077823f0062521c0b98f62847f03bc17a421d887a03b4018948702e6527ca028f6683ff010c8c58fb311261422065cd65290d02c606580b10439032e98e90768163224c0248b51263a09bc1df8fe2800702c406581ff047e4b9409880cb087659ec42a87ef109a027c0d3856b01de000c0dc96b307020dfcbe141ff83fe08fe01895ab1e0107fe21d967b109a027c077800330aa0402065c04323163ab46228fb2816364345a882990162350477a8d2701963f92058cc451de101d60a9923c80df05cc8f7404d85fe001422c807500be027403780b1088207fc5958edd050615ac22c805f000a3b74017861b230623b43dd87b7240e10e411f87a106f6213470a96eb0016013477094170e4a15cc4058a5a83ff001401795ab1dad02c604e807505fe01bc00280b11db61164002802f00be10f492580ed2b0e521c2a9856902de40ec43a904880df116402f806f03fe028c77f8ead050603bc2b5802f230623b43db87b9240e10e442b91bd109a3be48cf8f0310ea335c0b79251026206c20ffc2f11de101be037845900be3bfc051c0ed04fe5572037c2fb016201bc017924b28563be2037c06f05ae492c0178f032ff248ea037c101295a481c42687b706f61eec3d0845900be028cb75974501da3c0c156806f0cca08c40ff40a3814652b2058c0b1047b116402f907081630c5405881e7005e3bc46908d1d20d208f4a9b40b1805e3bc48348101087a02c218ac02f1de210f40248283072a5f5c83a42ff80ea0bfc70398b11c590bfe17f8e070cb203b41c542ff85fe116402f8e8085ff0e6c01882fe85af491c02284d30aea11548bc86650e720f3c66b87250dfa5d5424c94c3251a4d2c16b95f685ff381c0768c03290e27ec156816f0ca60bfc742430b86c6235a181d8250da10bd601895b485e712548da42d1800a39720e9c9691f9e128203ac07503a608e60028eda83a7116400281d30c76527c823923f04c63f4a0e9d24b03a5028e95487b680eb027417d80a3047201d47788f01005e10ec77f827f28a223b408e955680eb027403a82390146114c17d82d1293e0bcc844829b0b7e61ec17a802f2b563eec076964285eb134c2ba917902350bcec3e83e285e300bcad58fa485a305fc601426384f60f8a11cc0a304720c2c7804239a496028a0ffc3cf05e507a6b388c388147028c70341df83125e8a08dc575008a0a6c98b85bf06060b4ca3c92e905e2091412581d5117e0762051d49f1d0501d603a811b000a028c0ef830b1dbd077e00281df188a40f20efc5531d49028e08d800508b2028c76e8ed9247e08e475b40a38236028c0028459207640f491f93351f99028e2a9811b036a028c0da92cd08c1046e08d86a103a700146228e5e82371a8422c80051cba48fc71b800503be397a03ac09d05f601d408d802f03a607a4c008efc83d300bc0da93f083a7492c08d40a38c8a00bca9b85530145046e70381b50092046c3248e7d0aa662b208dc11b0092489ca90411b988a39f2058c55331b102b6363840a814723b413780b080eb01d405681d3014600bc0da862307f102c6427837b109642bc01782f48147191405881b503d2028caab40b1853616fc169830511060b42051c049005e04041a082910f66481c47690af109a1524051816f01620c540ff815d2f46098c08d40b18a1202c218ad6cf03ff42ac495970907a107a6017811d2af61c1408e86192db61854b8681e90a2604c446f41d39d0219140e98705060a381c18a865903fd0c5602491eb1c8639f47188033275907fe1e785810f221e54987831507f907a633f947883a7191422c8e7903d23a12056cef11ce202b43d990af24c205fe15c907282371edc1bd87b3215e01240e9927680eb01d408d8e091d0e176cab6411d8a921c1433583cb264e1b04a3c987e80eb01d408dc1b5023501d62e783fb00ea07fc0bf98890b4901d629285a508b2011414d93170b7e19dc03a855928f20c0c30b92e905e2443c08e45a58aa639f470281df1c790fee1fd85250aa65ce2292c465109642bc31e43fb8b9e13640ae88512b8217342a494a32d9e123437f93970942008401486250a4a0fec2accc570ab231921fdc48d091e136404394790d3610cc1fd85a48c4b4fdc1f0840a8b9f1894857884b0b9e11922edd0af1096176c232467f87c24e120ffc465109642bc0ff8e788cf735948a546778cd61af232cc5531cf118f6741956d1c0d1896701956d1ce9188e2a9907c8bb7154c73d45cf8aa644522e6c465109e0decab98e068a8355cc704409d813a15046de400380060024a4e45c392d2128427081288acb1164322865300a5150604e8736894f00146e442cf83da362204ec2cf013908ce90387d92e9a52520fec1fd10c90276253809d1aee10f411981571b3a15942e19466846737c4119968316a2)))) (q (q (ReplayFast.packedGroup 6 0x61404b8fd30062092411b82850611061608e8003000a03f41658651012e5f3412f95f90309047622c80fd247e116402f8003000a03f408e8e5f08b2017c0028fd326f2121c132418587ca3ada08ec00301fa001432892a507ca38da07ec38701fa0bf41d1834b08b2017c00182cb012e0b0c08e8d7b066e0abc19f411d812e047422c805f0692000c0c28dab073654820c2c0031aee0acc22c805f023a06d41a483bf04e206149dc90cd0a3a11921dfcde7023b010c042845900be114c269811d0866438ca0286050672630a1cac60113d50d2e1d1845900be03f417e834b036a0d241df8d5f1ee6000a1a5c45900060b2c02f845309a60b0c1a5931706920efc1ca82b311a2283c219867528f215cc8bc43958876000c7b98d4c8697116402f800306960d241ca434b80060d2c22c805f05960b0c26984530ca235dc15988d1141e131c4f543a38746025c07e845900be0d2400183cb1af636c419b843d04e20abc8bf43cb800635dc64b8100874703f422c805f00060d241df843b07463dcc6ad43a388b2017c1a483bf0746357a1dfc0031af627d46b143a387f2000a1cacd7b1ac636c419b90e8870f03f46f7434b84ea09c46a94349800619446f8424f810a467207ec0fd0463000c6298efe830f121c8c140fd80060b2c22c805f058608c404b97cd04ae3034001845900be08c407e82cb012e061cbe682c32ade0cfc3df824e867f000c165809705bf095c4ed42318006116402f833f08b2000c02f8230849f0ac412742319c0e4a9478040fd88b2017c00180fd04624e0c09882df077e542c3f08ef085bf0b7c19fc3bf180508c600182cb04ae5f342054187872a0b7a07ec1870006116407e83f100be01142df8387046206d464a418788b2017c00182cb2f9a095c0c383cb04ea0e8a07ec45900060b2c02f82c307e20cfc1e880450b7e4c5c1c38231087260cc07e90ff08c20d2433a873b077e282c5088a0d13261a741a5858f0b590d26165834888c34c5c22c805f16d910e6165840b88b2017c16183bf13b50f4600197cd0596095c440433f88b2000c165805f07e20f440f380450b7e4c5c9a683870462102c33a873b0af6000c16582c3077e282c4ed8a090b5e60cc87f8871142222ac19f84b9140238ec4c9440b88b2000c165805f06930b0c1df8a0e8463079c16582c308b208c41df8a0b141e16bc33a887710e21cec43e88ab0b920d245068a1107b6615a1dfc2af08c50e1e32882df077e41cc21e802f070d0f4622c80030596017cbe68257030e0f4433a857b081627921e5d7cd05960b0c4ed83cb08c5102e16582a113b215744e8418785960b0c16f818716e6159a1fdc2cb112e0a94be6930887f35354ab040938126120a1d1c02f2f960e8a1e8c2cb2f9a095c4f343cb809221fc721887b1ce90efe3288e828747460c903884d05be50dc232855d06290e6ebb48d6a823b021422984d30866178c3ea81610aea2144a53917902390e56b32810084db0d8c0b994390f8251a40058009308e09b21bfc4d308ae0ce42b98cd710ea1994392849d0932063cbbc837e85ef0ed417b438b8a72366c6c381731ae90b26164833101f633321bfc3a30f210d86326904485eb058448894c50aea134c042845722f244a417a87ce862b10f421d8ef4813b33341644003800602746de42f5810a52c42f3845502c253142ba8911281a44a424c8cd6823b1264a06409d8006047404e82f51d990c2e07b899685eb116417a805f20361164024843d05ea017c185856518a10c2e04282fb19ca329c01894c52b563e0a17ac2f51d990c260ee90c923190bd6a4f901c82770ae480e411d80063b3400180a31c990276001809d2015043e21d83d4809b0e246c440038006129c001809d08b20bec0268ddf0f7e04ec02f80f7023a367c6198d7902920bd432e8d8b02e602bc1b19699235a043a17ac2f1043a36ba08ec7bf008604746ce8299012635dc17a8d88823b047417887bf01ee0c2410e8d6a8613010c17a94051b110bd60b981332d320b5ebca87e88277013404e80031bbe224c09d423d8bb219242b595ad3056213442a81a70fde17ca09dc13b023a0bc43df80f7311e087618898aa827704746f88d770ad656b442690d70add04763df8d9c821b05cc4e3404d8006027417d804d021a357c6bb843d271a3672086cd771bbe357c086843d08b2017c6f38def050600d47d4410d821a116402f82d71bde37cc2ee86a2821b047422a845900be379c6f78c2f021a0a0c2c088b31b12021c26c96cf2946490c38185e706cd047622c805f1bde040408694ad251621d43dd87b31b12054c0b787a121560e7a086cdef020237cc01b82952fad01360018d7705f6000c04e8ddf009a10f46af810d1bea00d41fc811d2971043621e8d5f006a177c297404d800604ec6af4003813a0134001810c83ff0c2c1c4410d8472087408540038006013404e8043021a08f43df80f705ea50143df845900be0214184829925ca0bfc0988eff08b2017c07683151ec210f42b581fe862b01240768acd1e2600c40578083152623ecc148c0286133b047bc93a51e450bd602187bf08b2017ca028eff006603b421e94871f6205cc7b0410d821a0bd4449810085ff648cbba924285eb010c3df808503ce0bc407b82ff1d5a03bca028e9905ea0d8c18894b12eea2a8a17fc04905fe) (q (ReplayFast.packedGroup 6 0xc005845900be09a4002800b0216116402f9040824305ccbd3410b8016042c001845900be045602d841121821c1a085c0051db6042c21e80050242139c0058297022a15340da84410ca6093a0dac371021504860028edb02160484a2184408243042c001800b007e048476d8ef107ba10dc14b984d02a61eec3d9920713022134be98f030b021774a1384c105b61f3cb2a8ef90aa61254b7c97c716210486001800b021600fc21e800520620a5c01a8d092fae1eec82289810b0223b42a9903909a61f3c2ee82da821b122c534410b8006042c449824d00160994086845900be06d40908e731c120b44208805b24ce60ec24980e52d36213c42b95e48243042c4498e07000609940858893021a39c4716863b082206d421e81510df2000cb2f945b109a1224ad985a705022cc2085c265021a09c4001938702622d4422c800b00be5a44220810b02420bf40028fd12d360af442642fd8016116402f8efe857b027ca2c410b80062d44b4884410216572413cc20d020109c622c800b00be0aa4132810d000609c47398e2f1c8205441688279082205b45734271821a09940da8e71020238b4106c48b062203ac106426588b2002c02f800304ca09a6927845522c6172cc654265800618ec4878005021a1164005805f06f20014001863b021a243c65f843d0461097e1ee8ff11e0e24bc7b4424983da3d9211ec24d0cca4a2c1e7857b252653c41e282bd215a5fca11cc665079e1c942bd830e821b000c11c924f021908e622c800b00be000c383810d80061164005805f047211040028e5b270e2d44a0a813104de043476d8f3d087a1774136410d9e7e3b74086817306c650e43f44239800a09a2005c30900160e4a07ac7050b02143206cd6672d6260ec2dc80b08017001400540a1a6de0c64247954e8017002c18480a10696036404b845900060144220856b08ca213442a92070fde5c9407a40d98612028422c800300a211042b5834b04be1164001805108821194426885521ae1fbc06c8315219a3ef206cd7251d890286001800b014203641aa9247049a0c9c18b93c681b3002c050830901b2169c76d81d1821e040206cc1d10006539c52e8d37240e435c68480d883a3000caa785ed05fa19141b08d05164103661a48dfe8163104401f81d10162593c06c83230ba21172058c05b2fca101c986842b0491002e184904100160c2405885a708b2000c028823d088102c6001800b06120d2caa784891172213442a81a7013e1fbc22c800300a211042b580eb029252a414080b1018503d622c800300a211046798e4480170c24820830900161104050823904e2000c12686490bb203d46818c77006a6134bea81530f761ecc3db8ee113021e8485591d90b0252ac13284891d260e7c057816f0182039494f42718612002c22080a104d3000c0678e5a84cb057426c96cf294660e49cb86fd091a4bec946947a84730994c07823884cb000c0678dff04ca59ea005c30920820c2405082711126612c32488b9109a212c86b90af1bfe176415c953300160a0413442718006612c138941516a209bcbf48649117221543f7830b1d6e043478c430ba53a3b6a138cdff2d8e0996185884c8473340c75b41d1aba6511c592410f9b465a3cbc040a18612042c1848459066e17b40878239066e0c2408780a108b2000c028800500064d842f683f503a23f4a050c5ed08b208e4220843d000a09947fe80a12bea21543f78d4684cb1104002800329ce397c0a8843d2b921fd413f8fd32d4219142904239800a0992087c3090472043c001845900a20cdc184800500064d8421d8271263a396a087c309021e110421d8005069657d4ae48386862b079c18a4387829631ca1a5c6511ff10d266d18e36821f0c2422083370472000ca73843b0c76053c08798870876191429081008027004c79f433786120e4c18483370cc1004e0098fd0867f0c442648039015e122c1ff43378aba0a04ad6884d034e1be4be1430ba1ae10ec002830b1a0638da18ac25f25390c2e15c83d52e8a3972184c1eb000509c61ea810084930c8c07c41c5882220240e296de836b15742b58e2882c3104402d8453080e126440496352dbd03f66148d75184a14da001c1b500050036857800c80970abc34090c4800735dc00180fd0bda195c025824907f605849359207109a1edc8ec837b0f762604147802f08be5f2c232841d190231fc2a494ab01da1224c88424982c203f4001926b240e2134017828f0cae5f2c232855d1de10586025800301fa1da4703404b82c2000c0028459286a169c07e86570bda012c124424fa08a40e49458230836b000c3b480fc82c3058421e8049000603f432b8c5082c309c41848003036a021407e8c8118fe19742ee80ed05fe3a641b1813d238e0c2c7818161049e160477c855315fd0c26184827100060b2c07e85ed2f22000cbe682cb04ae03dc6188eac8613000cbe680fd0cae4b640804271800603f432b8769061209c4778430981fa000c32b8769188e3bc2138c98110a65d92124cedb009230ea118d03103da3cf20dac1b50f7e03dc22c80fd0bda000c16586730cae0e720dac00301fa195cb31831508be212c85781b525463bc20dac0030daa03f20c2c0ff092217ac23e8432823b1f2455f407780ee49aa07ec00501fa37241188003000a03f422c805f023a) (ReplayFast.packedGroup 6 0xcca18927705a363bc80940bfad260b44b4981010c36118c15983b912f603ac01c8149062202fc288815f05862baa05fc173015e02fa10ed31d04390e3e075831114fd08761c781010dae066c07b82f104391b5e36a8378871f0e3c0cd80f700860bc45a8940504de04043728aa708921b5c6c546e584de1764553844904da362236ec043280a11849d285108daf177c136438f8076438c1379405071e1b5601d90e3280a4e1c20a87792d5e0284301850b1e2a11dc1b582ef060d0e3e30d81c50892177c1c7826d09050e3e1ee805502020e3c28846c9808a16442079593093258d48ff40a5814a39c232ec44d08123ddc00b9592814b0dd41b880a50cb90b4e33682d2814b029470346bd82de580a052c6bd014a186c363c44d081e47fc02285912b2616e423d84a1066a1744a8646bd8cee0292201cf891cb5029620182b92a520292335c94b129a12bc47a40a5889202943e1837b2402357a201ce070d7a00f40cd861b0cd65a5cae883db05861b1c2018087032a494c159891b0d4705ec35146c788260e5a335c6bd0cd6396c3648e4c8cd719ac35e861b0ae20b0cb5286691c9a0acc42d8e848cd71af430d866b0d8e1af420a946b1f12391472e864b14791b263118e788d8f1af430d86710afa0e1a360c6710c9315f422784d322f210548ff8779091a4a3439086490a791af6703824d082a14ec8608081008e039473c867582924ed232ec37106ea197433a46b5a2a23932355c0f7054a225c4c846a382e6385a350c66d2cd51a7e207946a84db04dc13646759c0e19d40cd8d5f01de1a76207939e8cff19bcb5646758cea19fa340cab927c22a1233fc67f1abe03bc01991fd1cf119fe36b8e368ceb19d433bc40f072d19d633a810087570eac63546759cb6357c0198673afb21e9c9c8466b889a5b4420984710afa19c232ec65d1c0d19862b895008cbb0dc432cc1010c9b1934b57465780924a8c0778033046e4d4a25bc149062212dc6d1465383360ee40a489af140a33ec84b46518ae22d5c89495008c9b169c0874649a2d60384b0146038c065b7a1c4c05507ba0e221d1c893074650541c48f128c7b15545ba463bb0a236021e8d29d07a10c26184853e8c4b5f64af54623af724782162c64b0bb20acc02a91e12baa1f0c38a88372a9a14f20eac57f2fc20b14b7981d4824b02bc09e931126f620b2001c003024916f600185bc83df000c0f74619800660fa30ac00322d1184e00190648be7000c83045db8006306a2e7c0031cd517360018e688b93000c6ac45af8006389a2d6c0031a2d16a60018caa8b4b000c82f45998006375a2c7c0032051161600190588b03000c7cf457b800640122b7c003200d15ae0018ffe8ad3000c66d45678006398a2b2c00320a1157600190548ab3000c8264553800639922a6c00320b914e60018f9a8a6f000c6e9452f8006416a292c0031bb1148600190528a3b000c800451780063df2288c0031e9114260018f4a89eb000c7a644d180063c6a253c0031e8d12760018f44890f000c6c1448380063ce2232c0031e55118e001900288c3000c6ea445f8006415a22ec00320c511660018d108883000c815443d8006409221dc0031b8510e60019026886f000c72a441d8006408a205c0031fe50ffe001902c87f7000c6e843f98006376a1fac0031b2d0f960018db687ab000c7ec43d180063efa1e5c0031fbd0efe0018da68747000c7b8439f80063f5a1cec0031fb90de60018ee686eb0de47d283790c360dd47788ddf089203b4018804924ee1e9c857817f01490dd61bc83750c360e7448783371de240c47a98a2d0b6241a21cece7106f30dd41bc839d061e38b21b0c44d010a203c0218591081e564c35986c72ba6123407184a10ae20d84a3585fd1996166c0818671251a503439086fd02be580c6788c070da21e3a1cec39d1f223ab46ce8055268e020cc778faa873b38b49c395910ef2141c1c34369809211241b440b1aba2599cb5896bd0b3202c4c1d43798f7e0de21cdce4d2bfa357a1c9c57f070f1de429d84152caa28ec51c84af095a266cb0f8a3e86f30dd41bc8e071abe489472d80ed006249dc3d39347070d0de61ba96bf06f10e1ebec8e7886f3396c3bc853b082a59549958e7886eb09941ba820580063e72049c05b00760214b58841101b216e41018205212a024cbf243758f7e0dc60018e6686d3498c041436188a6134c219434bacd6040c18e43498b62470a19bc085089a00ec02d8413121e0dd2193c66f23bd0c7640785910086564c18ad35709a10c3e226804331fe4a9a185c3ab06d24692054c4490f822254054923302de1c548d24309858a14f217ec66910a2109ca6042d1a70e1de420a850727e50afe02a838e857b105425d427197f65fba132c003209d062e2b8844f09a6580c29e818b22d646ccb8993d284832bacb138aee84030acc80f41b589ea407a002c4d9000902fe0d796b5017d042e245986a80170afc1008240800b057c288400380060014208803f08b2042c028805b001606d41329266825b11548b185cb00b61044933803f010a2024b6f82c10c26081c886961b0259001622c80050016017c330424f8b0a145a002c0050016000c22c810b00a213b2002c24f0ad60014085831d1ff1099667793aa849f1164001810b00a21104276800a836b002c0018f1d0217))) (q (ReplayFast.packedGroup 6 0x1aec230411ba6724c5c14d85bf008a176c1fd9479023661ec30b92e90a6e0fe4282855504fe054c57442bf879a0e6c03d82bf249e10e215fc449042e0afc2cc43cd87e201ec1e6934d26c2105a1e6c39b0b4a085e2ec8035042d0e6e03d8371079a148cc5d839a879b148c05284e70c361ad438b86c71c8a397472c864b0bb2122c261854b07991c5e30d86c91cb51ad605286b51d0239341ee84491cf2130c42046b58b620e6a291c0a50a4662ec9a696d3081e1b92291c523014917167428e190916157c37884208a47148c031861b0b8a1b1c37244f1891603b427845c58a46139c2bc844f2a5657c4337840f0e1e3a0430d83ab009211242e281ed1c2117162ec84490b890eae0c484df0755171637c84e7160205ac16694ef162d148e27386bd1abe186c17484152d5e1de486097c90b8216e4875864101fe007c1e48e850e1e1cc40c28cbd08d61062278c6f902ae13dc42e8861103a476400880c080f7064c03d444b881e59ac1afd8f708e1064e0c9810080f701ec71641258cd254aa03dc125095617141af807b02f2049425585c506be01ec805844b03261aec6d2444ba016186c1a48415322a073480f855f20261c5c7fc84c308921254291935510d5073633497ba80f7040403d86b51abd01ee08080a50892186c1a484151c9a0accc8a84f10b063a14327807b0896396203dc61b06921054b5787792caa3934052991509e2160c742864f2cfe16d4359871d0bfa3f84235803f01fe1244398847d0866007c4b081cd00f51c76742861b1cf2125438b8beb2c7a2e52278c4770cd226dc1618a088843132457693db09e10d7e25585b10b8a0d7c21081930b621aec0bc8da4884316c421086b50d7b16c46af44219c6a57f46a9435f824a02941af93351bbd0d7e7e08da9005e108203bd7fd0c36634403b803706be402c14395f886bf36e46f08c21183a0d7a03bcfe31f82331466180771b5117162e284ab024a1af238cc2f906070c0c37dc79317a21e5237bc055089237bc37b8de68a671134207959307d614cc7bb46f78bb2490235ec2cb05f61af485e81008dd3055462e46bd82024cd435e8dde8dcf03b449246bd8c3664542d884152d5e1de401f866d2f92586432080ff04a21cc41e19075227232f22e2c4ab014a171435e96d30cda59ac372cd5f1cf2396c179d673091603b42a582f28d7b12ac2e2812505960bec33696d12da6186c20a96af0ef200fcbe490eb0c8203fcb2a82510e620f0c73c8e5b1d0a125438b8bed177e1d7c5f545c5824a12ac05299150b89188626188468b8b11247408d5f0bb2122c35e966b081e191433795f10cba3a1473c85c50e2e18848b346bd89161764224861b1cb60f7441f8e790af2113ca95866f1d0a157c37894850982132470c8189075753841d585428d1f1be4326cc8500d112ae0928371020242f413243df9b6a372c60b8c1506bd0d068098ff9145a3cc2006d59d0f761ecc44c90af089245d400690ef0e2a1af407e429185220d043dd87b70fee4764a368ceb23e60f7a10bc4491fcd07a62aa8216824b139c1ba812503d2040499a8dbd02a63b4a210d7cd1905098e0768619124907a60f481250202139c1ba84210c9a19b430d857f2da65304912842708521b94a4b82630955133e04187a9240e0d02255c57f2982109c30d8de71b9237cc9f287170aaa054c6c484ab02ba07540ce41e9824a04042738375099e07a4326d3351b3907a691280370b26012407681e920824d1c93b98ef20f9164e6f78dc92faa613402a8df30f6619bc41996a526b6379a267c4e706ea108699a846087bf00dc1ef42bf81da0ae44924125824a040430d82bf040a3e0c05882b31f2231bc85d42bf8c9a0142092c1250202139c1ba82bf0c9a081215fc0a109b2186c0ae95c103d61a3c21c81530622133c210845e824b04042738375024a0814b5787790b4e122401b8592824b049415f46e58e0a0f3c07a9101264e1e5417c86b306051b76337952a824b5afc2bf80370c361054b5787790a761a3cbe4961908ee1224b2a850b157a19b407281c71e2a1cc420c8f65024a420215fc61b03d6144421c83dd057d1a3e2bf84152d5e524c23b97c92fc244ac3478fe08d63114402f45ab82be1ac42d543a186ea024c0524113ad960e8408940e381c61282358c3190d621adcb9346d782924fa232bc3e5274a1192301c0eb0b5503560af819b01d605245378a0501aa60c2168c64b0892012a05fc17b094d024e05f861b1126066c049837906c20b447668d7719023b6c587804f1dfe192cbad948b10210b4630d88930336024c1bc836100824e1c97f853b082a1de4b5786032caa080c03e808100ae587c84b8bb707723b3205ec2731521024e0cd861b01261b74449836105a257f46178dc9161e02f46f742d1912636f4a898ff928420b44041421d843a4fa49d284a6843b121c29b80eb0223155cc2e40938336186c449809302220acc10e94150a762cb40c882c31391087622c8439161e02f42d241118336024c44984631ff2505429d81491e62404c09d9614817f087405f819b0c3604440808d7706f200cc1b08edb1f1a0852088c19b0c3604041bc80b10a7610543bc8edb05e2595477c86030aae044205fc21d0336186c05f86e506c2040436b865717123722372c2570c3607bc161861913b51b5e6de8ff901de) (q (ReplayFast.packedGroup 6 0x3622092c19b060602241ba824901365b4c092901f0dea157c16482e51b7a055c798812989162bb49ed84f88137026cafe809b05660c0c12482c90596066c044837509ce186c2458157056e121c0c484df02b604a49c182c3016e0efc577831109221adc575409b85920c0c12482cd0092066c044837509160d9c1c1818909be056c094937f270602ac04d825d04de1f4c3d083d087074c742324367859a2bb43e887ad01060b3698e83e484bb055c12e42498592092416683672bfa37ba1b3c19b060602241ba82c905ca4a9c09895fd064b13a437c888d100a47742648d88859b0924afe819b060602241ba82c90b3213a4443888d215e211440291750e2a0b3422991e108750b3637c848b02ae042c27b8549098213242a18189090d092618182c9064a0d6422785792a560b94322819b01120dd4273861b049243e4c82889304de04c41a582cc849319140cd808906ea0924273861b06964a9c5a8813104de0b3680d80490892176437c85f7111647641b382cd1e610d9e5768f2884930c9c12442e58af2062426f815b2b823c82124c19b01120dd4273870f0892186c1a58b512d060b94124801304be157c37a82b917310926b41819b01120dd4273870f0892502412443598b4a0c0c0cd808906ea1124b4181ed0a210c961648def0606066c044837505921124b4182ce8607066c02c42c98336016416485b105d7224c02842c98b62066c02c819b01120dd402894e70c3607ac48780cf08920404287823122321442162c08507d9098e227865084c301141c1425d806251ca086c5610219092e01e83c681bf0eec06f41a5881e1972096c1a5025908961658224848b10b41ac4213b1aa017a066c0cd00bd083e358943a840332b402f41f9a1b2017a0f1d4af00bd0786130805e831742e402f413b8cbe017a08dc08702a637f404281331c2e05ec6fd4107891e0d9a06fc1572591018623f848480b301ec1cd811b00b20182054c44914963fea030c61b00c21b1c05498bb01be041c31195fd1b91041eafe8de68153186c36382c3015203cc06f40a98c361b1c20a83930152281c80d8ebf202503ce30d86c72bfa02743118de681bf36f47fc9347202502a6b5785a72016224483840618b62018435d81791b7901b602a90d50f821afc6f740618b6215e430d806101be02a416180f300da16c46079317269a16fc2278579008a186c92384d32aa645e49b98433004e07e4083860d11a20d3c10040f38c360b0c6ef8c0f089e491c269955322f24dcc0798432820f184437f830917fe51da079cdbd05662342054c61b0af2113c338846f081e0eac2d880f300da57f4024861b0892407c798901b0276041c32380a881e7377c2698dbd013a0b146f7409d806a0f7a030c5b1089e15e403085bf262e303c334809d00da377a04ec4d3255e4c9a030c5b1008a01841538aa480c357c4030861b0586113c2bc8045081e01b4269841f04fe0a9c0739893013a20549e996b90b4e16e437786fd026217ac2d084330f761ecc499893f13025f64159861f0bf63fea04ec4d322f2491c02283e101390186af885b1089e15e4022840f1bbe018492384d30b4e45e420f82a7102a039c04ec48d03f2009c0f184330d361bf43718b9f179d01b6afe900a80c336f44488dee80b3046c1cd807b05960bec03084e70c3601b404e8059262e19b418280ff25d5037eb3f90eb10290166030806d0c361b1c02c86bb01bd02763638583079e19bc04e8815041e43fc3548718813b170404e4059808a139c30d84152d5e1de412698bb003a4304be480810b8216e487580ff0c82007c1e484910e621c240c2847d00b24bec1054059a18201644ff97c9049a2f54224826f01e605fe064846b0e2632f4124908a81e75f2423b84190c8a00d4c32944b210901b62d896d32a561914337806d0b4e1aec0a9923d1bdd01b640a84890d7637cc0368dee81bf1bdc6e4409d8b06037a030c26300c202740bf85bf03c1037e1e7866f06065fac10182f881b76094164409d8c36098c04e817f102a1b1c022857f248e07e40c594c1085603cc125824505d6148c0eb81d901be036c31c40f384220c5cb1380f283170bb4177821125f65ecc0c5420f808a160c1e7866f08ea10a41fc87930f2a083c14d8636841f5f3c37d87930f2a0be436d825d28ed027640a8263004e0274107829b0cda0c1444186af0dbe5304386420f82fe078630d86c708920ae4373859283174bec18b96271241027640a82630c36160c3378475085205fc1e797cf07b6078492394770dfa1e5487f8ad7013a0be2030c2632da654acaf8866f081e01841f0817f27a6062c36d921c80c32054af8840f2a5619bcb698263008a01840bf85db03f3083c98f821282ff0ae41e64061aa5619bcaf88815081e5b4c2bc8263008a0bb417782e502fe084435b92fb062e075c0ec83250646036c8b5806103f20ae4335417f8c3620542ed817f0799176e0f18027089e491c0c5848d09a61b0cc4e84328a47034c07d43f98b060f3c33786fb2fd50f3622486e71bbd098e12684150ef2186c1a496af0b82169c4ff85b12caa0074c5d97c9008a0c5c105826f04c60ae48389041211641f42bf9657092a15541728b9284c71764be497d502a62614322965720e9046e1cd811b0892098c15fc05108c1046e16582fb073601ec15f93610236) (ReplayFast.packedGroup 6 0x50846da406d889a103c2c893852cd611c43ee8669034a162411885bb0b6a17f4986920f31c20c8c197925322c20f6446c400d85ca02a400696af0b4e01b41688e8080db05e4054400d815200340bc80a4801b003400180f7002a02a417283690c3615840368d610c9603ac32d98f7133d01b62278369002a186c036844b0139003600a800301520b941b480fd014a03cc0808077006e003207ec00301ee0da422480fd1ac235742ec80eb0296122c462830c81fb0da40a780fd1bd1003600686430d5502a600a819519c60b94001861b060a02a42278303082a0c6c2198fef01620c64360946a8633005480540a9860a029417280150c360c0c8e1803501d6051c0548055276a404a181c305014a00541b48302860b00540ca82e50c36139c182844f062a5abc3bc99150b8216e40c2431586d200546de430585ca0da400a83050ef21224726931b20250c166aa86e11b750c0e10b8dbe85cb005430d82e5056603ac161865313250b1eba582c705f30cc472942e5802a118a169c3691bbd076e1b48de6829f053c2b0817b31d24c6c16987c5237a076a169c44902f6158cc7442cf8586234205fc173017d099e22790d0849f192c06341ef802e087a0e3c2171f0906fe227835f08e5064e0a38cf302f6099c3dc401583260b9400a81ef049e30bc0df82d31bdd00560f78193049e00540e382cf05ca103c6ef8dc9029e158410b940f1bde1f0498b866d060a46dcc4042e583de093c23042cf832607bc1278015269a085c6f74125881e126409242b99e225b9212ec0ef0ac23292127c193037e093cb6a824d002a071c20a98bb2182020402380e52082503c3e0920704ba5344838425d8a76097483e424f859e00540e38449057200d4a6887b30f6e42bc8ec824e859f093400a80030c36099422c80d906aa0ae421c85a521764534141927f0f810b2620e98130ab1064e0c98014850b1ee48de812084e3372c3218de900aa09760a393b4849309246c4939d1b91092620a853b165a06444e74241806a4e72118c40f089a4e141f383eb28f213ec00c98e0843f103cac9831507d507f60ac86f921be48ba0e3c1c703df4ce400a41c7802a022403d81c30006071cc5d8d9c838f00540e18003038e085c6cf41c7802a022403d80450006186c126841501020074860801f01f20d5cc1282f90c8a19bc00185df1f6247c47da41c3800608120dfc217002906b62b09805021506669b783190d6e55fa00ac3690029049694691fe81bf103c4cd40c79346266c236899e809b05b4b82898a802b005402680c71126037c6af410f8d921b1a06fc00309ce093401e889331761de420a80ff2182020400e801f01f20c841a8835702da5c14881918510d1031e00a889306e101660fe810a809b224c0524015802a013402c8d5f263a000c6ce809b820215841068dee80b3139cb578415002604049b7800309ce05b403d814b06222bd2026c0150006081408080eb091612da00ac375014a0e8413280131b52010c075810f235e12da009d4e70579000e0cd81250005002697a92c68007066c00980590c36071c0cd807b0586000c0248063035a026c0218b5104ae45dc1378015001204fc798401585660b32004cfc3002a3cba001c0130006025c18140038012031c30d8003033601ec0d684e700860d2c8bb81010c760f7402a804c818f186c0e38003033601ec1618013121e186c19b92ff270e00ec0d684e701365abc3bc84150386169c30586050c1e03fc9f981cd292e1cc40e581bf197a18740c0810f1e4d00260cd807b0006071c0d6809b0c360b0c0f78dab1b76368c0ee848b00720c440ab82b3050a200440191d9238a087c06380df1b0e00246f6815b0332160c12097b483df004c0cd807b0006026c0d684e70c364bfc9c396af0ef2105430586050c1e03fc9f981cd292e072c3988cbd2101000e0098003012e0dc2001c231038e066c25581ad0136010c124854b0c32186c161805103de095c59f805104ae07bc04a82cd02b606fc0018b2684930f548a8851c84630afc0e3c19b038d016604b8058838f071c4498058838f004c0cd931d00f506b60cd8375024b022402c4013835a066c181808906ea0d64092809b008645dc00984e70c360d2c114907d2bfa01ce0e38ffa80270c0c1ac8893035a010c8bb819b01120dd42738085024a026c224861b069601cc114801304be188483e42299b96362c6648de8835b0d6418192a70262010c8bb819b01120dd42ec84e7024a026c224861b069608a41248231202606b49514249864a36f2114c61b06b20c0c0cd808906ea139c1a58b5104de010c8bb85d9010a049404d8449112609240398229046320fc1184229a102157cbaf8119911a036e402810a80e7160c1e7866f04e20be406d832f04520464039424988920b3a104c57f08dd071e6648f32824b04941818359121e066c044837525fe4e1c067809b2d5e1de420a99150b82080c10480ff0e220204064836b038e0ff42a5907c824b066c181808906ea0d6497f9387019e04942ec826f02620d6404d861b2d5e1de420a99150b4e1704101848901fe27fc06486d10e22020423b81c70c8a19c42fa878f110e223438a8845100a45d49639012824b224c15e409b8336186c164830301120dd4124809b05ca5b4c04b8257024a0acc161825d059b5f344ed425d856e))))) (q (q (q (ReplayFast.packedGroup 6 0x12c6f04015802a5084835969d1bd100568198dcb099a40ea007c03d01b6114400782fb002a5abc3bc84152ca206540e381350b72076c08393850482334a0edc173199e402a09ac03d001e036c00a81c702e604d4b288195082a1de422881db2f56407c2b68fef296210cc0c884fb0a062b720edc779091259440d082310ac2076a118cfc11cfe3fd20edc135277e13245c78fbc838f59440ca87790912105417d8c8f028e33cc0c987b91e5e2014c698ca7203e504c7964015807a036c007801502e6071c11880350326333c9ce8dbb1b7219dc6da41c7807a003c06d801503b611443338231038e11bc20780350491076e3338231050a103c0ed428582e600d4667939d1b89076e228846f038f1524075828519e5005600a8147042e35fa00ac1c70cce005467981930f66361ca35840f2fb236020e3c0f70112059470682171b0a1584370848b01d633cc53c8d870f7215dc40294131b1d070e23881a38cc616220a7d69d1b0d036e007803d029e10540d181c30112000c0a38165038e05cc0ed80db201d076e12689a91d9602020e3c00301b63d5a0d1c03d029e1de42448003322a03ac01a8cf303261edc8ec93a30a763d7a0a7c03d00060acc07581930346053c0d8813502e60b3c96b8deb038e00d4207939d1b9906c69c781da8347000c79a93a51b81053e0c982c9089e000c0d8813502e60b3c96b8db119e60a543d9814f034615b433f8df8859f106c1e042c980063d7c9d28dea8567000c06d824f9eae4e946f142339eae378c118c135042f00bcc0b41db800659846c641b180063d8a07ec0031bd641b47af80ef0ac203f2007c03d001e06c422882fb010e5abc3bc965101b6076c2dc900b19ca041a0edd6af0ef21accb28845105f6021cc8a84d9086612342f391c90cf202d20d8c00f007a000c3bc80db032606c40e1c193000614ec83f41b1810e41b405682668183139cc8a400f807a070c0ed803d05f6560c06d80eb0326003c3338dbc801f33cc3d988330f7626040228451010e003c2078ddf248e136421985d70bce03042b894f10506041c16d40c19856371c8e4954b09264862007ccf30f7246f43db91d90f761e840a38035008a47fc1f4846f0b8216e42448549018206c4055800f02de08c461182168463141c8884217af7a0a0c7c341db8006036cac18de3028e33cc0c987b31bd6071c0e8c40f2fb237320e3d1ff28d6169c322923c838703ac07b808905060aa44c841a3881e55746e697d91bd505e60019072829f449c047412185223fa2079c0032d3a37c206cc0030d7637aa056d35727f900f601e85a48097051c07585610916534427587b9237a20140dc838109f100f60a7804b000602b406d803d0ade11942768035273a102a01ec03d249e03640758035028e33cc3dc91bd311a05e467987b9237a1edc8ec87bb130200d4241843d2746048414185dd09a612242a482da81b31274120841c815b053c02582fb0006036c056856f0ad215ac2768cf3248e102c3d994211066552c3b2851c815b051c67987b30f7246f4c4680ad01b2044c92388330872110c02a845908be31d41a240d9800603cc29040ad849a021c208805b015a0364132924709b2104402d8455080e599c23d941c81b7158467980db0f7105e69ce8510829f022414b82a9020203ac9594113800617ca07ec17304661fa409040f3906642bc164841d08ae137c5dc407b89ea4e74220404b8b4a118400ac0eb24910036273816c80070034025837502f2000c00a800d1f05012e025807b01e603f404b865881fb012c27380030c3601ec03680f3801a070a03dc003001a0da46ce404b801a000c03d804b01e6044cc5d80fc822703cc0258015001a01ec00198bb0a2d03ce0068369002a000c6c981791aa1012e0798179009503f60bc85ae8097000c0068e2f0c960da46a880fd08925abc2d3804a81fb160410b85ae81e7000c0068015038e388a054c57707ad02964f8811313d502760a39322801b0b9404e800d2d5e62ec2d381d0801b00341b480a50126377a052c00301ee0da400a861b0ac20c5415980eb0002076c063864f1be60b0c2bb8aa08003122c0a580eb15ee000403b409d85ca0034001861b013a024c036c7792d5e1acc50e806c813b003404e809305a50276172809d06d237bc2b080eb000603dc12782e4813b003400a80030c36338c18a809300db1de4b5786b3082a4e1c97f8043010a0af49ab864101fe12440fd820308fe06140b38081089e03e4190926d230a5ef201cd42108150036172800d00720294273806d013a62ec12d81011682396a04ec039015101b604e803982f201b400682e5002a00e42278195062a5abc20a98bb063610cc2fe946b01e600d40a394110f6653444e8809081e73fd485e8fbc80db003417280150072113c1b4861b081e16449c2849900da0acc207844f0b220b3cb3584710a5210cc1618275072901b62278ce3032a1fb4b578dbc80730034172800300da029427380a90ef262ec24481011cf25c1401c807681530da46af409d802a3932036c61b05ca003403687793176470c244809d0152478408087c1006e0a1c90395a4815300d40a3807720710276172806d0ef2122400a8035028e404c03bc0eb28f901b630d8003002a0b9400680f700da01dc0ed855702f663a43e291bd034501de1b480151b76) (q (ReplayFast.packedGroup 6 0x2c01c800f01a2114401e815f032a338c04c82a3248e04e460986d719c104e626c84330bce041c19d91c881a304e428e4039807a003c01c845118f900e6007803d00160654671857b0ad200e41038ca7025a102c2218055013608fc232409baafe5284b938573243900e6007800b032a14740968038801f026c005c03d0016003c04280d109a605d444993e7089e5a94b71843305e22d44bba972305de55fc894830682eb05d4001852501de03dc9d284f502be4b942d5839c82eb000c01d8893282a438c137853b0c260e7427a836303ba03ac057932c81a3003c005803d0006034444980f727ce064400182f1254e04c40ba93e9316e05cc7af4175800637ac6d8817b071d034644994150daa184c297839d01a213d2007c00b007a003c050810d8006173c29d8d6301ee00c400185cf0a76358c0778571089e4e443d397d91cbe103c55d867f0ada3a2a069d4211cbd02860018e7d02f603ac05081751ac5028673e85cf0ef210548e196551cbe1254340859f166d01c633396a4801700f4086818f05f6071c01d90e3282a4e1c44996910142002c0c880bf01d601c4c2980d3087221b422f40d3894e13442418311092a2cd2038c1d314fe01c4abf8f15094a0dac24f8a81043a04ac1b6877f150501c633285070a160f14882821c8017224c050803b21c65a44a0a9387010a134c22b82072962002c19c8c4106d6179c7f7943f2afe4874252850d01d60a04ba5807103ca034c95d42818a2205cc10e930b2bda14d45628ac705021d0c39e8ab485030ffc1c483ca843b29fc54783771501071e0c7810d007a071c9f381490439074e2c58a8b0aae15b42a641c7807a010c07580f705f602142698457040e4f9c19c836b285e329cabf841706fe50fc90e850d0a2205cc1b18ab115022aac25485311559063eb28803d021a03dc333845108ea5a94b71889300864a9c11a943f280a141c0c8957f094a127c59680eb02572a3454384a91511043609596510219002e3328cd710ea4794070818f2366002cb89412b807a003c075812b1ac2173433381ad806217348fe95d91cf61e9ca3597d9081e3972095c00f06e2003c07580f7007a199c09581ad081e51ac0c886a3150906b6007803d035a355c9d28e10835b06b4a108d5d274a385a0d6d7d90f4e57646af412b8cce04ac72d869f08a2021c26c84330bd2199c174840f08de4e148e5959329fa005c02284a5080e3f6c0e9412b810e13641f8840300aa114421985e90cce15c4a7882e9194e3164bec84a30f4e1c2c90e9641248e0fbc154802d01ae38541498d52807b04ac01e900a825700f40958462825b04b49774139838e0f92095c03d025604e40d6806d04f3105422890b703461ff20d6c7792d5e1acc24884890b4e105497f826f270e04c40ca844f19a21ff423985d70aee191480f901b0bea44fca094139807a04ac80d800301ee03ac09c81ad0002405a0d6c19508a206b437c89a704c31b7c13041ada54e04c411895132766404a09cc003027206b46e04139915204e480f42498e4a15dc12442318086203cad79592827303dc2b08dbd01de08c4063412b807a026e0078e4c807b003c01e809b04ca000c00996511ce9026e01e800f0006026c2d280132ca23a1a04dc09b1126158413c409b801e00f404d810c824b4ec4a12410d801e0dc204dc09b0027224c009409b80065944741403d807a41c401e809b0b3203bc061c56102a2122caec87a90f5a46dc04f91bd09f2030c1c09214813700f404d864301ee224c6f792a702621584018899b133e49dc23387ad058a46f44d3921506e60e044cb89950626039a04dc03d001e01362b08d6101de04e470d808700063a1c07b8541018e052c24580010f521eb473d91b7237a2164103826709f242fc90a810d02de1d64249812b115e3a2201ec03d001e04942288667009a026c449804301ee025423a8131058a377c2a480ef0062268c4d392770be21eb44d091bd26de06e41c089948137003c738804d801e0494228804d1126010c07b8095058a026c07786f9134d0926a9a98f3085a20ec18f8542809b03ac02642318916052c07585610de2504c42f88610ebe12fa026c0f70099049609281db015b02144498043012a059c13380ad2e4655fa0edc0031d05049600181251cea378c83681c7808664949f441258006158406d889300860254098812527d208346d841258ac208347f440db800639f4c7d8d62807b00f406d800f024a0fec2e48561010a081c07b80eb0df208341df829904c2071a092c12504c9071e1408a9c824b158407780f7133e266c0a5848b2bb216344ce87a90cca0f848db89a30a3e268206dc58701b6049400083fa824b0994b4487c1088e155c26188e3283d036e2ac81ad0a6d00f60018525035a1482007c0db001e012c8068003204233a40ca8ce3007a04943bc8489194e405409ac035028e01da092c0db001e012c806803d1b7e03bc01791fd272240543d383972fb2103c7fd4115ad2e04940d040db801e00f406d8135022a594400190470a765084841413581b604d401e800f038e199cac18dcb28425a946f441c7800637d482380ef005e47f49c898ef210504d606d803d089a003c20780f70c8619fc11a80031bea423c017856d23fa2aec2b8908281b7003c01e80db2ca2000c84440db801e036cb4e907081b7) (ReplayFast.packedGroup 6 0x348cb57877926ae03fc16096970139012e006800f01d6002c2b285610d0a1424043804b0b9a02d42c7812d0b32012401891252be502d615790bb0f8a00e68de9724801b005400780eb001600e400680b301ee02d4088845701d622a40c785490ada379481b8031274a08540ba8f58831f031c32a90748223010c042845701d6103c407959331a61acc248847d08f63344202926721d618cc0238abd0a8e15240b7811102730ee40db41118fce42bc94b40b38596105445485ee801b00e400a800f01d6002c08880f70166052c006898a824b103cb3581030c4e10140f784088167044445480eb0d3a5c140594111ad5e1de420a86b30c824d5cc6984910d3211fc23d9697022215840758685029638841ad8e611c3e04940fa943c822302cc09881471c1a445c9428e56816703ac13b82af016655f440996cc816740dcbcc8e7680cf01240188237216a019a01cc00f01d6002c05a8264802b003c075800b007202cc0888015027237a4835814b09161754af94139816600040c98de1025f4d1c8194015831e00540268e728223003c01c827901650276739809d206502ce2b280010b0900e600780eb001600e407b8139022204bc05980b5205e377422195d9032b2d2c3d340b388a2010c04280eb081e203cac986b30912124423e847b08661014313846f0a9241a40a580b2825f002c075800f007203dc0888139000204bc0c9c04301d6103c40795930d66124423d9267008e19d209cc0eb022204e40c781930806379c96d9038832740bc7378ddd00aa241a0c7c4512cd6103c0e1413981d604442ab8001133e1624331966b025f508481841118b0e267c2ab85610ab100e6007800b0072021413c812d02220004a10841c822303ac2ac80b58ac2052c037c48b016500e600780eb001600e4b5787790d66124423e847f08f65a5c03780b51c1a05940c88a6b02e605ec35197991e7502d620a80eb0596021c0f880b5055e2a7a05ad15b074e04ba037c00b001e00e43bc96af0d66124423d969700de383405a80c5832a40e205ac0eb0aae05ec2238001024a16cc72b406f8b3e1de4b5786b3092211fc34c93570c8200f60b68218807313b4062818f0002064c2b3400f80160b2c00780f7007a114405a8039010a01bc269857122f20442037c0eb27ce064403793a523de2632037c0eb1bd2362c2ab98a0807300f400780f701d6002c4618039001e02d407b80eb027213640c8806f131904e600780f701d6002c461803d08a210cc15780b5001e00f403b80f701d6264c3158139028e085c1384139835a3582088c043017f4f9c05f8ca7094655fc3568085040e15c446081390e1502fe081869f065502d6075800f007a02d407b80bf00160214a5880f7055e264c31596a4817f4f9c0c880eb017d00e6b528039296102d6007800b01ee02d205fcb2d131902d607582cb04ee0a9c4c84077acd6189c0d2403d80ee003c07b80eb00160b2c461803d08ae52c40219405055e0ee44c989990c6a301c8d183d6807b01dc00780f701d64f9c01e4077801e1184ac18370807b02fc0c8898c807318ac61e400f807a114463e803d08a203ac00582cb001e134c2b891792d5e1de420a848d28d6040c653803903661cac9468c98801f00f405a80eb0016003c03b8111284239e41208f5c822303ac72e903b1e7e051c0884077882a1de4b578451010e13642198fef00ee508404e8e7a801f1de424496af2d2e1c1c007910d0a5a064403788f0807b02d400582cb038e0214096858f0886074ca5885d7007a1424139826c83a750842c241c78016173427681472646163a0d9c57109a647a4b014077891a12242dc80770d0e1a4c0834195af3239e20c7d7990aa5031621b8193087902d605a845118fa02d422880eb018a134c2b8917900725abc3bc84150d661234a358103194e4eec47f96dd1d9614fa01cc5712ba2104c01c8b5b29624b1431688ff1d96580a062c0b508a203ac005818f2d5e1de420a8489091a06540d994211cf2051c1478b2d018906ce00580b508a203ac0c796af082a1de4bd586b30d96595401f81b31fde4b0c34b82cb04ee0a948af893923962daa0d9c48d091216e403b86870d26236c0834195810e136421985e91fde01dca10979918aa315c9464077832a00d40a3807719fe34049464195989a313c946418f88a25744b4b84130d8a172c3ee8779020e443447f40b580160b2c0c78085032a04b401e8277055e10e462c8e25287a1f1c80c96cd0c2900f60428207316a026c01e8ca7036602d20cac19508be508421c4195810a04b20c7c4ed08725e641b8417589be640a059c3b92e6d00f62b987cf294100e6ae8862716b5003e228808709b210cc16584132ba2003cbd5862716b6089415383b907ae141c5b3400f88265a5c0598969280e170a005c03d0016003c01c800301a23704676856f032a338c01893a51e6a057c0ba90170ae2099c5ab848d281a166c40786731ff905d600180d11b8200c42b793d506c23ff2068c0030ade4e1ca0a81311e6a56447fe853b220e405a01cc03d0016003c01c80d1032a52c42f3820708ae134c67193e70672195c08385712afe4f4c90e86ad118204e63318c0719e21b44baa40d18016003c01c803d0272064407b80eb01a2063c0bd81750afa45c41eb8a82831f36ec9d28f2e82eb155c0bd8a8a8273))) (q (ReplayFast.packedGroup 6 0x542f2844d270a000c07580f7014216443ee947907d20f9c00b812130fa4fdc302840902f6126c53e8a493135013600185cf0a4a59642974039800a0004043803902265abc20a844f04ce17f423940398002000c01c804d0ef2122409a907e809b000c297942103d6110201cc0010006173c73e91c301a5000604380050bc2017c09d84512a2a10cc27084d90002084c021800f07de564c19584ca801f56242408490800300142f0805f010e114421984c1001e1584a8380052736178402f808708a210cc27084d9001e054401c80010ac204eca8a8d5d18aa22c430886ef009a3964b1587a710ba085427c802d22dd013609d805f0bc21844ac494fc8073178402f808708a210cc26c84e10019003e00285e100be021c228843309b2130409d95152736002c0078d1b1cde3774458802f03f209bc15c400f800a155c0bd800f0fce5c14c46400f888e04ec8578843014e149c1568715041d002e2f0805f010e114421984d91a3e002a006d6af0ef216ec248400b8bc2017c228813b2a2a22c4b574005801a000c844800b001a00140378178800b002c16580a5001e003401c8005077203ac07b96a513320134338400f801a00140018133032200e40be400580720294007808500160b2c26c815f000a198413180eb01ee0ee4034814914e501a65ab8571089e33ec3b887810a7a51ac207916a800b00e400780a500160b2c07580f7077205240af8a7307ae33ec583857d0b86001453c8a772c8e12b453d403980160b2c052800f282a00e4b52800d0ce201341dc80630006068c0b989cd1d9603ac4cc404d980e1ddcb01403980160034007941507720b2c001819102662734111868a801f0294006800b059600e4034804d04ea02c47068169036e158400783b9137603f4054811080d3002c01c800d000602c403483b9024a41dc12e8df4824b002c0068039016201a41dc800305ce09d404787b9237a049409b85610c62378a09bc2e7011e1ee48de87bb105206e4b8a80ef02de08646f14125800606b40dc971501de05ec6f5406980160b2c01c800d00063a1c73a8d630ac21be407795f307720a340a8806910be1fa415584891662169c40a40b1801600e4052800d009a09d40a680b1072e000c047863103a21eca058c04d0016003401c814d077209d4001808f0f7246f41c885570c6237aa026c00d03b500e602681c3009a003400582cb0006058c05881470772049401c8f6701d605cc5358c0714e500e6005800d014a013401c80b104ea051c0b186610dde023c3dd89812d5e10542d3979d28d504960b182cb04460492058c3b9026d0136052800d0016000c02680390162085c13a970502da023c3dc91bd077203ac5368a73035e5abc20a833302de510469d42198df20e3454d42179d0e01bc73a40b18016000c00680a5009a00e40588275010e099c2b884df089e051c10b8d4901d600d41dc80910f7246f40d7816f2c0614fc37196af0ef2166c16042178006003400580a5009a00e4058814704ea021c13385d7011e1eec4c096af082a169c95c946a8163021c1338c6101d6085c2b68e8b016210543248fee842f3a1c14685710596646201cc0a5001a002c00180390aae39f40a480b1264640f201cc00b042e09d401c4217814a003400580031cfa05248cb80b11cbd00e60a3808f00721ee2026c00b0596088c02641f58006378c0778de300ce3f920f7c4890ef106de00181b683cb104c96f41b79cea378c0db863083a7093c16a8f628387003400183af02ca029407593a70386071c20a8a74838f113c1d78165274e3b2cb578779082a1acc07f831b092211ec2a3853f0aee0be439941c3801a000c1d78165032204cc4d441b7a0ee0a3c73a41ad8aae158483641a5832204cc4c641a38a7636320cac2af139104de00180d501d638740b981af0fd21f9c3ec90af237e4962099c17302f63d7a06ac14702663872052c00d0016000c30981a3014a000c0068613001606541da813709ea0b2c16180d4814b000c006800b032a0ed41658613051a0a9c15780a4832b000c0068613001606540d1c52100df05442b080eb00dd06560058003001a184c0ca84f5026f04dc0b983b901d60b5c0d74195832a057c006800b07720b2c075814914e60b1c06ac2af01a90656005804d877201320c9c2d509e9063e15580d682eb0214a6e95d12d2e5b4429481398c4e6382026c2cb00990496165822515c904460b48e0d136902fe2218abe816b356cbcc8dc48167114423881a3216d0276101893880d327c44fb8b1d13f90136153822513e1012e021808508a2134c63e857122f202fa023c45118fa09e200ac08731d9003e3469610801b002c075800f002a0034025804d013a15840a5848b016603dc4ce88a9008e052c03492750fd637bc1bd91da80d337dc8248049006201a42218194808f021422b840f101e1acc248847d08f6334420292670c66011c2a3816f0f4604e204ec04b009a0214006801508ae003c00580b31bc200c49d28f5504ce0abc092903304d60852026c04b001a005422b800f01d6002c04e814b022203dc461898b115205941338125016a49d4026969d1bed04460a596af0ef2105435998d3092211ecb4b80b524ea41249918e88816b1fa43f39207215e53447128e5c813b115c7398147016a03dc461898b02ca099c092809c816b) (q (ReplayFast.packedGroup 6 0xfd465485a90b0204b465382d907ba015404d83a31e2662fc28b40758cce596a00ac00b002a0004045806301ee02a4005807527ce012404e80af1f0242447c740af8092020c491867a813b114420793851966027203ac0a908a2022c00580430002224c9f38667061e4a9cb718f13032211d4a1f85072afe129424f807500c603dc6b280ed025502a6045800101da00c429c84470016010ca0280ca802b0054953408b80160004045409d88a2010c042840f101e564cbd590eb091a041c8e58abd0b3a038a045c205008e367203acf7507123e3a005c00300023ecc005809f014600046ce403981ca122425a878c8017000404f800b014a1144b5784150ef259442d386b32f561234b3f803909a615c419c946b03c6191408195f700ea022c395811500f5022e367897e80eb01d47dc4039882a1de42288191011617840f184fb0a0e00e2045c191082a1de4b2880011e26022cb2a809d1f563594b55409d9ef63e3c13a88b281171054bd596510ef25abc0008f13007e1c1c02d969709264434296808b00fe09d404e400b813e139c000808709b2002c0528451082a1de4b2880a90ae251ac8bc8103194d02a604885e7010e02a40838ca11972151465740a58002081204fc0011c59024604384d90865022e000901f03d23e0203dcfb11f225e647c14025ac9a083a006c01f004a2c7a002c323223e2dfa000c001001a01ec002800303a50016000800d016201ec0488085000a010c98e8361013e0cac045409f80020034052807b80f600040b380b1000a539c042807b0262003400080d1013e4bfc16180af089e134c26396a4815f00040068003032204cc0ca409f800616b427a80eb02e602bc1dc81af0fd2027cc2a8b0f073902c603d800102c5029600180eb01ee0692048c00309ea4e94292407ba54e01ea045c44f09a615c419c8221086501ee001800d0122000406a807b0116029416a81b0814b000c11940918002003400180d500f6029420a809101aa03ac0e38a74814b000c0c9852080f714ac03d8005001a000400196af082a029406a8090814b1984304946a812300340008003032204cc56d407b801a000400185cf01aa03ac01a807b03d64e9a045c0031c3a0b5473a400d8002001400692a700d300540b340678086084c2f0805f08a20214219813b2a2a134c01e957f2b262f9c905403d88fa003a00ac5e100be1144042843309fe0782006c005000200540b28e0d007a003407b806704fa022c03481e08117017c09d85e1001e11ec05d8cd0801b017c2f0800d082a244c668403d8002064400a8e0d02ca001404580f7007a03ac535408b80be114409d85e104b65944b57841531762dec08281e318120a84a5a4069918e017c22885e1086614a4ab340679152017a026cea9086500f60b9817b0d46053c7a84015800a017c09d96a5000a000401e806901ee017c228813b0bc206440b1804d07ae0784b35819f086613f426b80150c21013602f84510276178413e808b0dfe013400c8091014207e41f780670a0a0d4a050cb7b020a52ca048c05f081e564c28281e2809b017c22885e1086613f402684d50a021002045c2cb05f6178402f84510276545430885b50b76483c28983e1031501a602f84510276486a033c13b1f460b8c107404d80be114409d85e1086613f412285012fa2078a01ec0050bc2017c228813b000210543bc81e328d6141c27d81910071005600a8b7a807310cc016c9130236247a00ac735048a0cbc88f4001800a00540008003005a00e407b80eb263a00f406182c30006403c0fa82af053e02f201ec2c3187a370201cc02d000a0054000808729ce096c08998bb2d5e1de420a92ff001a16ec302860b0c1e03fc9f9847f19a216241618039007a07c4040825515a20ccc19092a0807b5d2c8658223011500e6001900f202e63f47fe402da7ce0056026801509be000401c800501d600f4033802d028e03cc034406f800637c2034c44f0006378c81a802f0886085499189250f521e9c3d6900f055a481c87e91bd0cda02442a481b904de0bda016c0010072005426f804d007a019c0758005081e562c22780030b2212640168c350d763492016c5910926103c0018147043e146401694fd091241cc2b094950f6e1ee442b91bd100a12f40dc84f90eaa1aec6fc4067800a113c00180eb01ee39d46b1856107a6122c01880671cbe085406387a90f4e1eb48db90fd237a13e42bb92150eb23a2a033c44f00061b242078e4300ce59a4728404d802a137c00180010072001404380f701d600f4133804d1a86113c2b8917928f201bc9e9945f30fa181cb2080d6809b000c07580f7021a0b0c61e8e50807b000c01c80010b9e560c2924015800200e400a80a101d600f4001814700d201549da80d920d900f601c8001002a013400285910fba103c22693850b22087c00b8409007a10b427093f92cee53f419a93570ba100f6226840f0b22087c00b840912d24e1404398e10bc6626c19a832f0942065c341803c8143000c06d8e74802b02a400080390142001407b80eb002a000c03480a5186e633c69a40a9865a0ca40cb8908814b1364026808700de0292053c4cf1fd1029603480550006051cc3e93b5241237aa037c5bf262e4d34a3c8147086611a4c3b898a80d3000c6e6903d23c647f200ac005000200e4026840f269a) (ReplayFast.packedGroup 6 0x12c6e440bb816602c4000800b00e200f405585b12a52393472d8e711c32110c93740b38176028c059409d9e62027480540b38176002c0008071081e634c058803d015616c406180010b6202ac20784570af211bc32280b324d21eec4c09019051e1774862851b2f42169c8ff97fc81670a3cc698153011e02cc3dd40c3a03e35fc6dc855f170d02ee005800100e202c42d88d5f0002103cc69803d0b8a39c2058c00b00e202c405d80a3000222a405585b11b7a02f432a85dd23e102f6bcc8dce817700040058071016216c4a9480bb01061e9cbec8e5a8177002c03886bd000102ce3d08981203e431415797450b4e47fc6d940b180e202be9128000807b15e422b80870312536426f94e1040e45ec4539835007a006c10f80dc8157199ca95407180e21692054c1550916437c94040a5851e1954378915c813b050c378855f170101c6038804924420dc2045c36311f101c600080710116014400a85c92f3210ea045c08b06e20274230409f8df20a5c917911d0f72108c4028478813b0004005809d04ca1174245855f006a07f204ec2cb05f608e411e82a8811701c41b880010016115c2698575052e054c04787b321fa10e2038c001057e09a4230400b801641f422380710116002c04e809f014a410469e8d3920361ec4b3940a5800258a435d812e813f002c740409d80e2022c0058e810c7e00042078451270a15fc04f90a91ec1022e005907d001601c404584511d02027405280a91b7e49c441a883b240e435c3e4855a8153125420a93330ef102960008dcb0ffe1b84819409d8002016c6f7408baca237ba038c00b0b49005602883e480170054038800b018a404a005c00b088e16cc038800b002a022c370800105f633948058341007b11442bf803c81170004028840b268e0f92038c015001601c40009013051e0f8c02d8de680e301c4370800a80e301c42238015001616cc000808b08aa103c9c2900b0afe027c8c9408b8002016c6de4071888e0054005800100b616cc92583e480b70144b5f805a801739e400580710dca01c40058371002a5abc3bc85a709125954726808b04ee153a045c415000222b49958e6080e3002c2738371002a016c6af85b71c99016eb6881030115002e73c8371002a0004223805b1abe01c40058e491cae59cc08e883a80170dc422880010afe111c000809d013e00c407693470015027e98a803c813b4d1c62740718002016c6af80711ce10236b3f90eb29f901c6000857f08a2103c9c28209020600f4bd5807104ae00c40b884472a722d1c0c085551c3d01c6081840f2f5611449c2804523fe16e4ac9848d020e007c4b587290812101c2aa84b90c5e424c80f836f153d016e2288415104a39c200ac01500b601c4b2886e10d76379a038c45f002a1b8402dc371046a0054b2886e480ab2fec91c40158002015400a96512c52492c6ef401580aa492c230845f002a61343d9883324e210e202ac00106e258a4738403d810e528c01bc0910bce041a005d9071c21000600180011f66002c00080a508a201c401b85e10276015498e80cd020236747c18033046e012401e8c1f1f21015601b813b0bc201c405284510002367471680551f0609d4b35918306fa3e4202ac0372726002c080800100e236747168fa52dfe4d0c3db91d930ca2bb402d8faa807b178422880850866010c09d803d2b2500de0008fb10002023402a8f91111e00040528071006e367402a800b1f06114433392a708ea04c47d281010a92122c076867d0215015600080a500e2023401b8d9d0092002c4498f831f223e9436c88a51c4a17747d587c10096069c95b8fb48097198c04d4037811a01c40058001006e3e9c7178d9f25b63e4a01bc001013a06ac04680710016000c01b8049013e00bc8c187b30f6e42bc419837b00960f7422190bb284a59cc1f9921706020fdca67955d0732086c1a384971042206c44287e50b8e060c2cb85950f2e042440e404b80023e4201bcd991aa236446ca803707ba110c02a94ad0f761ecc3d090af0096509a04ec08d00e200040f38f911b3a38b47d88cb519625e64638409b88a20922046c0a5011a203c20796df0d6659e40428071001600046ce8fb11f4a3e0c02486d91f56634c1038fb5297e01ec38483b6811b01c4052800b0002026c0d5808d1b3a38b408081871f05023620784510cce11bc6ce8e2d1f4a5c142a4802f011a122cc3287b91f562014c6994bf09f1026e052840f00e2002c000804523fe564c6ce8e2d1f623e942d38489005e0a0c04685dd0f7626042fc94bf31a63eacb82800880f7040c407840f2dbe1acc021808508a2124410f847d02721012038c213014a1054005807b0976029420a845100f611cc081800b04f2634c3fe854925fe09bc04282070ef24e1c09880712d5e12242d39651000216e418d82c10c52151c0b7809b1f06027427c886510ba260485780a9055e548a054cf9325963e5a04ec6f50df23ee204dc00b00023e9203dc0a52ca2002c0008e2d196601ec045c03f043e5a5a038c175082602ca02dd39b1e25012e260980d03ba509c3cb94d7099202ac7b6401588aa016c208924f25c2101cb5884a52125002e000800b00063eca005c00b010a0054a588207249a00040258ca90b52022c65380ed00c603dc04d8f132eea2aca025c0710095022e0428207249a)))) (q (q (ReplayFast.packedGroup 6 0xd2402080590b065eec2388645086a01541a1800500065e6480740598ef2000420a84890b6200141a480030ce211cc21a80590b66405a02cc005000601541ee907302aa17741864055800a000c2d98ffc808300140ed4029802a002c000800500060b2c17d84152f9216c43bc96af0d6600fc320935701fe1244c8a82510e121cc423e847f21820cbc1e1801f030a093400e97c9049627fc18b820b04de3a0c014841920f661948434029886a05fc8394015801600042bf800506920e1a005c113000b000400585e100be04ec2288005010a54ac8ef802b2cd601643084005801600a402f84510002010486e80150bc2017c22881e3081e04ec30885bb000a1b42020c05f027617842c194968053002c0f0800b0316002c02f80010052015400c85830af215fc228813b0bc2103c05083ef0d5e3234020405580aa062a02cc05f08a204ec2f0804c80ab017c2c1813b0af217842288433048a15fc207834d31ae174c19794b280830d34c6b402980160784005818b00520164005805f0002160c2bc857f0bc204ec30894b508a2103c20a83e116f6041490287350d22127c02a81cb0081015648a8087028a23948a088e880530164005805f0002160c2bc857f0276178430885bf08a2309c11a967900aa2dec1f087350d22127c04380270032007c0148b011229016600585e100be04ec22880010af2160c308966b009b2dec08299168057017c09d84512982477ca9580850bc21b7c88d913900d601340fc917702b6243c14e801b00c2049c01582e100b1005600a827c80731e3401c89730972240201cc03909662412030d4b7319901664178200805752cc396802a8083249c05c402b86620c84020402982d6021c219811f00550056380805f08a204ec2f0876b0da208041168c00801700040058015005222b43df80590af241c4387908b0dea4f7a02cc001001600a422880a5115a028c3df80610e1e00540219177254e01cc03d822901620162052c7bf014a6452058c00101621bd42af83bb2fc502c68429347209102965a892a72d5e10543fe8203019101ee3df88ad0e1e010c8bb92a708a2021444986672ca201ec23a80550396645c65e40a3acfe43acabf407b84be4122039d06b20f23d5408b903280c301ecb35405980e64052029d683000100a62d280158016000400a802900a602acb49405380a6002c0148001002a06643df8231254e114416280592afe5a4c3338475000222b4b3f96550392040437c8311175a2aa42588ba680b32d4413784510f7e010c8bb80850b4e129478a84e508665a4c2eb866708ea152437c81190bf1014e014800b2d86002c0148001002a066495384510f7e0b14c8a88ad00a602ac12b81b52ffa0b747e04053801600a4000801503321efc11892a708a20b14c8a804322ee22b402c957f1012339cb3f810100a611d43338257036a5ff416e4053800215240e5846d00a632f439a8055201501660058001002a1efc014991504624a9c22882c5008645dc456808521d65a4c333805508ea645c2a481cb197a014e8378f591b5a40da025c03b270e07940e494dc808303ec0e74029802a002c00088ad08a20214449804121f264148bb918b04de1c3cbbb804b00a6260c7b286550051014e38789831e61012e098900b1ea641d41b18053104607ca014c55f00b1005600580292d86002c000804b05f60bd40148085040e005402480610002002c014968300960bd4042820706d614444c19103075901861cf968306d607fc24e402980160214025801500c6115c00080a30f7e098401480610df2055c288809d8992122c1de8aec80c3224c042820708ae056c0c494d909be5a7c8bd8d3b230a02dc946953d21a60182014c04900c60004076802901661272014c085040e010c0ad818925165a7c69d809d0aba4614c85802907760c842918ab681470004005804b010a115c17d82f504c2028c00088930df20214103968306d646c423240a3912615aa00ac01500020b2c15f4053855e5e9200ac00b00020054b4180850096081c1b592a70262224c0cc87bf08ae0b1439c809d00a6028c19f8510814702141df84d1025a60640f640538b7a203424e404b8162028c0258049014a156428e848b00a632dc3c440538c8a195402940a5888e012c05180b10092029436c8264814b15ac2618031014902ce1b1813d2562495c20d985e816301c400540a58bba13c2051c00b00022d4414c8199254e5a0c3df804b00c6021426d845505fe0b1418383cf03963c2c52c809d8de61be42ae404b80961182038c7bf0001012e00580850002033c487812d254e04c4025845f088e31740f684828097156420e8eef0939002e02580a30015012e0258e80801701c400580010b62012c04e8dcb1ac216c405582b51b7d027600580710002026e20795f0809700040058071007a02ac05880b30176012c017809b013a030c93587b706f61ecc419828f005e5574052802f208a3d9422194cf2452050c26484af29ed030ebcc9030813b027480f409b805e012400080ab0cc6026c061926b0f6e1ee48188f3d06f6201434740c3805e3ca47fa86f92f361edc3dc80b586f62014326404b80e2002c05880010b6202cc05580bb1b7a012c05a80bd851e054c378855f011e1eec3dc8981100a4a3c95b404b800216c4055804b017a36f2025c0010b62) (q (ReplayFast.packedGroup 6 0x54097403b8076010c8bb807a807704bc07284e72d2a04bc37c80030bb22d44137803b0bee17e432285a72a5602ecabf80730912152c210403b825e531c44340038112000c049837501064bfc14c85ed0181000e030861b0586020c20a88090b4e4bfc1378135025e431c443884509ce00ec101807d00ae186c001822703f608bc04085b90c965b7c35993870bda021407f849100da190484b81850d32243c85681bb086a0dac1d98715250d04be044812e826b024c04184151012169cb6f8489270e04c497f826f0112431c4468805026a04da049c0930bb2020c20a92ff04de15848cc413786ea1be427c92c70a92558c0664135810600ec2f6918b057900ce0198101051204dcbe68134826f20242d396df091217b430d82cb0176024c9c390c7026206fc44693fb00e5024e0498058826b0b2c0319350806704d432581012f9a0a24019840f00e20ac43fc8214826b105405d413381a604be0298058825b59fcb2093d2802300449ee412b8aa20832093c5dd188e13249e240018002091a092c0010a2904860008e8c823f0004b1f411d80023a5a08dc0010fad04660008e9e822f00046bc4115800235ea089c0011de504460008edc821b00046b6410b80023b7a084c0011d3904160008e9081fb00046b340fb8002319a079c0011d1d03960008e9881c7000464040dd80023ad206dc0011ad503660008d6881ab000475940d38002381a068c0011da1033e0008f08819b000475540cb800235d2064c0011d8903160008ee08187000478240bf80023c0205dc0011aed02e60008f02816f000476140b380023a82058c0011e0d02be0008d7c814f000475e40a3800231fa050c00118d1026e14586d280ff00fc88586a715ae01fa04bd9012d0d025624582ba810700041bc406f80c20164322806f08ed01ee0008eac80e7000477c407180023b6a037c0010c9e15f4781406180023b3202cc0011de10136026843280ab076438d81d680a7024c1ba404da94e013429e40518d22137402698110a79013626e977080971a542f58cd08093021401584510276178403388ad009a1842020c64f07762e32010c15b29ca466a00dc44f0afe134c8bc946b0206021cb67815d2946538411d95c10d5e12348b5801b00424e2434483ea8053000477f40158c9613a4b90975a8017014422887fe800b45c451a400380965642000c003000a0054014800100820124041921f00161e9c029900f215e02fa005c003000a005401480010092002c04187a7215e014c9a397d921760abc80b40538f52481c0008041002a00bc0028003268a3ff2014c041002a012400280030052487c8394029815e002a000c041002a01240058029000a000400180530cda59acb698055268e029a02ac4cf1fa5014e00580290cda0004b3596d3008200542df829b11065304039401580a6018400580010b620014001907f00060014020800b005262ec00083490b62005483986e91ffa3f4c262903c80a7014c00580290cda0004b3596d30082001400180551bd6373424a954b27ca20d46c691b700b2168c6f140599b6219b42bf815d09b25b3c17e81d50f3259040a983111bf2067457c40558002002c20a80290cda595cb6980052cd60104001907300aa1ba483f40559fa640f413d986480a7002c0148005000662ec6f8404180a6018c01480050006010498e809704ae0b0c80e82af0599014e02a84e700060004002800b0052014c02c8c351ac636c4021831d22ee37341c48d8c80b30154273800300020014005802906925abc20a87790b620734b3f80ff0e623a0c953890f16a24fcc97581cb0c1632f4843904b19923daa02ac00b000a000400180550b62358c3df8de280ab000c00080050016015402c8de31cea4a9c487813100dd01663df8e8280ab07ac9128de280a7025cc5d8d628053001400080030052010c02991770f7e3d9c83b80551bea012403d4055800a014c00180010052184c3df9077008645dc7b381eb0b62411c664908280a7014c01480010086025409887bf22ee0014001805509163d8c2648aed23b2218437c84f680ab00140bc405380a6000402a80292be2103c021809502621efc8bb85b1000a000c6c68de31b9a13241ee84430849014e002800300e2148402c804900a613d403dd6bb15d9014e029802880b301540148043000a0004001918b0a4a0584290890f05d6110427a911907390156002802900e2015400080590086438c1378095026245dc03d40598086016202ac071000a000c290852f00aa00a4000813f2d0613d2038c0710051015601480430002438c1378095026245dc001800500aa462c03dc06f000a000c03d903d067a3d7a03dc0050006111c62e840c80df0014001906d206a3bbc7ab40558086071402c852480530014001802900de3a1c6fa809b208e015496d907680ab00a4001800500de37d404d904700f60124312805481370154000809b00f70014001806f005237d4841807b268e411a03dc003000a01bc8418e8700f61b8483b407b815e0152039c005000601cc96d86e1207901be037924b008101be002802900dd01ce836934720690186002806e80b31b1c2994055800600142e780290a4a492c3094029802a002c3bc8489000216c4002800300523a1c83b9083006a00260aa80088053002cb5780150052169c0008415000a) (ReplayFast.packedGroup 6 0x1b840694011817e004400dc00f00510056041801b0b620054069800f2a5600849538b510c8a04c41378025022e00ac07e4025802a034c95381310042003c00d802901ca1be404e4015802a020c2d880bb267a006a00ac0830b62005405d8035004a006c2bc844f00e232ec20782572f9a0404ac5846f26f20a1c04680b90c8a1eec2af901916aa58143aa80a8802b054c0418015007a00a42bc85b1004a006c020810d020a00bc02595090df2103cbcd80c90f6e1ee402780b48097019c80f40418052006c04180150b62010405e88a9015d0106014828f0036023c3db91d90106005401e8aed01c900560148015004a0104068926b0f6e4764147801b0106139c076848b311651b4085810f016d010600d85d9006a00e63259158806b00940304015810616c408b81150bb2020c2d88025021a192c147801b02aa00544c24025810600d404196d30af2113c00d802501a60c9c03a802101ca139c01c800300be02c437a80648073139c061811b023a0272012c0832da6006c01786dd015654ac3228159004a030c067855f013d0096014802f2895006e041802500b2006c069800f089e0c9c424401b8036009404186dd00c1006e00d8083006b16c405d401b80b200940418275311601c420798d3003602fc01a80e4804b016401287bf01a5009604180250082012c02680390506014201cc57501060e5c055844f2982012c012808909a60bb401c8069061201acb1192252db901ae013801903761eac154960304860842034c027003219849e987ab07c244da01cc083089e530417782ed0aea04b402580870032007c03c81d9010a00e43668119015e03b404540398a1600e2028c575025a23cc2ba893d01560e5c56580512cfe250c256840f22d624ea028c44f0aea134c286971306124894ab5404d80820a0c025802501120a9c467404b810657c40258083089e15d4269804d0a7a18a4a95404d8aea012c041812d081e113c2699629008200948bc808905060a9c03491b32ad6013419684a2809b44a406b404b804a020c2ba95f1081e113c269804d00a2012c035404180520096041806d03be113c2ba90dd0082009403e924d0faa033c068827502121ccc1b183a5010101f60418575089e437403681df008200940f0827f019e034408483bb06c6255c49b83a52aee429c89e94c0804b0104041806d03be113c2ba90dd2c06063403e809102760092048c0cf01a204241dd878506c606f44ab407d8082020c03681df089e15d486e84d3249a033c068827502120d8c0a080810122601c277406d889e08ac07383a92c050106041844f0aea437430d82c300fa1f54020822b06160624b01404183be020c227857521ba01b413f81df0106113c269857521ba186c161807d086601041b1814101020244bf0860715c5024622784d3037a5304b0183a52979020626985750106113c0408b6116be1d8c3ad8b630bfe2d92040c083089e134c21986012a55010613f844f09a610cc30d857521ba041415883bb010201043008b588103113c26984330aea02042ff96f30c0e591c5bc408181f6134c2ba844f22f251e49e9407d889e15d486e84d3010e01f413f80850122041432782b1077602044a78933129244b407889512c4e0ddc4a2409184fe43741b18081126e256c048895703521834a6040918ec61d6c4ae912d12bd02161b2909b2c05020615883bb128e22844a4407d810e01b608c8035203d01ae8d981b306621cca034d71308b5019e37880658abe04a202fc00f02ae044a02bc177012d00d601a835c80a71c14334857f039a11d4213936707c203d2024c1ef29f100ae1b18126802b169cb5780ba801f017c35880850bc210cc01584e1012204ec007804300be1ac404285e1086600ac27084e302765454036801500a655fcac9832b27ed00ae015806700bd00ae036802b03360194024938326fe4dbc02b80db01e6029c06e80e92399015e0cd819102920c4456c80572ae20e2a02bc19b01ed0126015819b00ca017c09d85e100da07e4a0c829d00ae03dc301804880cb01a402f404981e6029c27980dc8057017c35880850bc210cc09d806d009207e4a0c861100ae648c0158064809301ac024406581b23c4c06680b302420194188895280d7017c35880850bc210cc26a84d70276545402193f723160282024c05f0d6202142f08433027601ac36f86eb296a0a7c07f804880d7017c35880850bc210cc09d921100fa52d414f806b0093017c036801500a6010cac9804901ee036478980cd0166048407688fb00c901f602f813b0d620054029860f2272477c0b3809880db084c02fc015017d015e09d85e1053e57349b7861080a7017c2f94015a63a005201dc08501a500565a88061002a066c0448375002a010c8bb82b701c90056041801500f6105414f81010106005414f8c9100c24e1c01d866908e611dc21483b900a633ec3c190970c220ccc04040538622285a01dc0610c360b0c1eb917105620c445c2403389ce022402940158c360b0c14f80150166037406d83b90562281412982cc802b018400a823701750056158861b05860a7c16f40118106000e01d801503ce00cc030803b0c36000c097801500ae03a40cd84e70bda004405680728023569c42e886100224764c2a40578336139c2f680ad0256032a00ac0150202224c03040158076))) (q (q (ReplayFast.packedGroup 5 0x9fc0a9890a804710c42178087220a1bb200bc083081e012c0158451002e5b7c0114017802e102401785cb0032644a00bc01700ba0fac98292c10b961012017d385080e10243ee85cb020d008e041802b0342012c20797ab011a11441f383e9094a005c2039093004601ecaca80ba8047034c041857f2c52008c0c7402b8106012c01791c3017600ac07b80ed01be020a017c02f017602fc015804b09ce00d4099402f80e2012c04187792caa02fc2738133009601cc24a802b00f6020c20a8779009600bc2838477028e020c039809b00c200e4336804c805f051c4dc402b817e00ac01780710106012c3638100805700ac017807100b602ec273819b06ea03b4041840f052100be0258083005e10540278072805f012c039804f092a139c05f819b06ea0fc401580830afe012c3bc96af2cae5954017802900a662ec30580b9024a18f2017c0832d5e169c01584e7017e01bc017402b817e00cc014808300561054b2b86452d5e169c3df80d3005f1764852402b80661efc0698083244a15fc02580bf0056044401e802f079e19bc02a403d8106012c02883cf2dc6109c01e40518f7e034c0419225005d00ae041857f0096017c337802b2cfe63745a4876d29462482015c0bb0106017c025866f00a215fc0158a3b147e1d1c3a98a4322922902015c0bb010648940258033017e017c33780510afe11a4032806900ce433c01540698106489405f857f2e26127c01540678106489402580bf00be19bc2bf850d2caa00aa032d149069e0e1202fc083017615fc02594c1084e017c1e7803d00ab4c4c3c9833106420ec4bc7403d810615fc0328703007a2b5c02a4065810615fcb67850d2c3e2484b70405f80960144bb981c12292048a028c04b268e4202019c0830afe012c33690dd00a6595c2148033292e45240e080b8809f4d1c05d404d817e00a4bea80b88097013c041804d082a005407b804b017603bc041857109a6113c8bc96a51152267c4618103025a329c4d284b31339013e041853b004901361cb80828097005403d40418ac2025201ec6a50da100d60388073319e01ea019c4270a1a0f849b3402b80e62fa405c40258106004402c80bf017600cc1cb80d3002a01ec20793cf00e100460158073002a01ec04180bb0022034c0158035004a01cc01e80b90aee11dc20793d100e10096012801101a60a0c05f80250c8e1bc42ec80bb00220964069403d817200e63378060806b02fc01285d9002200e4069402fafaa0312012c0250057004401040258052004406980bb004a01c4039801527a201ea012c02500e6004406980bb002a01ec03083b904b9009635080828043) (ReplayFast.packedGroup 4 0x5b2006c003002a4e1c069898504de58b407c8a748013009c35c800c8007002c02c80030016020c00b800901a6010c008880f2b261acc644401180220062004c011017601cc018848b0011006603980bb05e601c200bc08308a201cc370803b0866004405d8017010601dc038401785e601ca008c0730022003c01040118106008422880a5008d000e03980030022006c06940118022152c26180490105000e261808300221de48e184890006042c1ee843f000e1e749634007826205549c380d28007020c00180d302aa020c00180d30bb21114008877909124b1c1868867000e46ac917400b8056020c01180bb082a5eac00b804b0ef25954016801f2d5e01fcb28800b0076009c00c8153001a142c2838abd005e1dd4366402d802e020c0158451009600cc01a87ff005900d60388073092a10fc07180a30106114403d855710e6039401b94a10ef2034c01a80ba806700ac07180a3010611448e58779005b02ec011c017009601c49a38072802f020c207802b0316005c011803a802f005c041840f23fe16e40229593005611449c280a3020d008e0418017008a564c20791ff0b72012c0158451003e101c20487dd260a0b0419880e1004615fc283802c805f021c02580d52102046408f8056804700ac04184770cce18b4011850b225a)) (q (ReplayFast.packedGroup 3 0x122c00a80f70296267c4ce85772cfe550c05c86f115a62b543af885e800b03a4018800300c600949cd804101c900060028083000600040128663002a035405d864501ee03b42af80c6800b000c0418001004a199c030814b000202ec07480010006009409d80830cc6191401480b90de249d4a11918680030014041866d027610549a6800f01a653443dd87a1000100160028083000615dc22787fc800b000c00a8083082a002cb57807b322a00140fb801c800b03ac041841500060c6c22780150ef200fc003800b2d5e03fc23880090866175c89999150052169c322800d0022034c00983d70df20012008c0150112) (ReplayFast.packedGroup 1 0x580590006005403d80050176020c001844f0002594a002c003000a00a401880e900020104072808700c6009404182070ac2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40808 : (runProg 6 (evenMask 217) (s40808,get4 s40808 0) p40808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h30 h36 h38 h44 h52 h71 h72 h74 h85 h94 h98 h102 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s40808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,Z7662,(R u1 Z3 1)⟩,⟨Z921,(R (R Z4813 u8 8) u72 72),Z921,Z921⟩,⟨Z1801,Z5872,Z1801,Z1801⟩,⟨Z2783,(R Z6893 u71 71),Z2783,Z2783⟩⟩,⟨⟨(R Z192 u72 72),Z3787,(R (R Z7845 u52 52) u116 116),(R Z192 u72 72)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z4925,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u121 Z2102 121),(R (R (R Z6156 u52 52) u71 71) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2932 121),(R (R Z7031 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,Z4086,Z618,Z618⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5135,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2361,Z6584,Z2361,Z2361⟩,⟨Z3195,(R (R (R Z7168 u52 52) u71 71) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z739,Z4710,Z739,Z739⟩,⟨(R u30 Z1513 30),Z5507,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2477,Z6770,Z2477,Z2477⟩,⟨Z3305,Z7429,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3579,Z7685,(R u65 Z25 65)⟩,⟨(R u91 Z964 91),(R (R Z4840 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1883 37),Z6007,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2827,Z6932,Z2827,Z2827⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3830,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1142 u85 85) u94 94),Z4972,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R Z2219 u108 108),Z6304,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2951 57),(R Z7068 u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z654,Z4226,Z654,Z654⟩,⟨(R u91 Z1379 91),Z5190,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,(R (R Z6659 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3240,(R (R Z7316 u52 52) u116 116),Z3240,Z3240⟩⟩,⟨⟨Z781,(R (R Z4745 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1584 91),Z5601,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),Z6791,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3326,Z7467,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R (R Z7791 u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R Z1014 u52 52),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1970 37),Z6042,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2857,Z6956,Z2857,Z2857⟩⟩,⟨⟨(R u10 Z481 10),Z3891,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5022,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2276,Z6370,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7092 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u30 Z679 30),Z4354,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1399 27),Z5350,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2431,(R (R Z6693 u52 52) u116 116),Z2431,Z2431⟩,⟨Z3267,Z7368,Z3267,Z3267⟩⟩,⟨⟨Z809,(R (R Z4765 u8 8) u72 72),Z809,Z809⟩,⟨Z1631,Z5732,Z1631,Z1631⟩,⟨(R u98 Z2587 98),Z6827,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3384,Z7506,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3745,(R (R Z7813 u52 52) u116 116),(R Z139 u71 71)⟩,⟨(R u21 Z1044 21),(R (R Z4899 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6094,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2889,Z7008,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4022 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1227 u8 8),Z5084,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2320 101),Z6476,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3138 121),(R Z7144 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z712,Z4526,Z712,Z712⟩,⟨Z1447,Z5447,Z1447,Z1447⟩,⟨(R u44 Z2448 44),Z6728,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3283,(R (R Z7392 u52 52) u116 116),Z3283,Z3283⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4788 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u98 Z1752 98),Z5789,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u101 Z2729 101),Z6871,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3449,(R (R Z7553 u52 52) u116 116),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3539,Z7673,(R u1 Z9 1)⟩,⟨Z927,(R (R Z4819 u8 8) u72 72),Z927,Z927⟩,⟨(R Z1814 u97 97),Z5955,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2790,(R Z6898 u71 71),Z2790,Z2790⟩⟩,⟨⟨Z247,Z3811,(R (R Z7849 u52 52) u116 116),Z247⟩,⟨Z1108,Z4929,Z1108,Z1108⟩,⟨Z2117,Z6234,Z2117,Z2117⟩,⟨(R u121 Z2936 121),Z7035,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z631,Z4115,Z631,Z631⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5141,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2371,Z6600,Z2371,Z2371⟩,⟨Z3205,(R Z7172 u71 71),Z3205,Z3205⟩⟩,⟨⟨Z754,Z4730,Z754,Z754⟩,⟨(R u30 Z1518 30),Z5521,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2484 u108 108),(R (R Z6775 u52 52) u116 116),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3310,Z7433,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,Z7773,(R u65 Z31 65)⟩,⟨(R u91 Z973 91),(R (R Z4847 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1896 101),Z6011,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2834,Z6940,Z2834,Z2834⟩⟩,⟨⟨(R Z326 u5 5),Z3854,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4989,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u44 Z2226 44),Z6318,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2975 121),(R Z7076 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z666,Z4254,Z666,Z666⟩,⟨(R u91 Z1383 91),Z5196,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2409,(R (R Z6673 u52 52) u116 116),Z2409,Z2409⟩,⟨Z3247,Z7334,Z3247,Z3247⟩⟩,⟨⟨Z789,(R (R Z4751 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1591 91),Z5636,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2548,Z6800,Z2548,Z2548⟩,⟨Z3352,Z7477,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3683,Z7795,(R u1 Z89 1)⟩,⟨Z1021,(R (R Z4874 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u37 Z1974 37),Z6056,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2862,Z6976,Z2862,Z2862⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z3979 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R (R Z1200 u71 71) u85 85),Z5029,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z2285 37),(R (R Z6386 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3074 u52 52),(R Z7112 u71 71),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u30 (R u10 Z683 10) 30),Z4378,(R u30 (R u10 Z683 10) 30),(R u30 (R u10 Z683 10) 30)⟩,⟨(R u27 Z1403 27),Z5382,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2435,Z6702,Z2435,Z2435⟩,⟨Z3271,(R (R Z7373 u52 52) u116 116),Z3271,Z3271⟩⟩,⟨⟨Z816,(R (R Z4770 u8 8) u72 72),Z816,Z816⟩,⟨Z1649,Z5737,Z1649,Z1649⟩,⟨(R Z2618 u52 52),(R (R Z6852 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3390,Z7531,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3750,(R (R Z7833 u52 52) u116 116),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4903 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2043,(R Z6110 u71 71),Z2043,Z2043⟩,⟨Z2899,Z7013,Z2899,Z2899⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4038 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1234,Z5095,Z1234,Z1234⟩,⟨Z2341,Z6484,Z2341,Z2341⟩,⟨(R u121 Z3149 121),(R Z7149 u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z721 u94 94),Z4550,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1496 u94 94),Z5457,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u44 Z2452 44),(R Z6733 u71 71),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3290,Z7396,Z3290,Z3290⟩⟩,⟨⟨Z894,(R (R Z4797 u8 8) u72 72),Z894,Z894⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5822,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u101 Z2740 101),Z6875,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3470,Z7559,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,Z7677,(R u1 Z16 1)⟩,⟨Z933,(R (R Z4823 u8 8) u72 72),Z933,Z933⟩,⟨(R u98 Z1848 98),Z5982,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2800 u102 102),Z6923,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3817,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u30 Z1112 30),Z4952,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6258,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2940 121),(R Z7056 u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4146,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u30 (R u10 Z1324 10) 30),Z5165,(R u30 (R u10 Z1324 10) 30),(R u30 (R u10 Z1324 10) 30)⟩,⟨(R Z2379 u102 102),(R (R Z6616 u52 52) u116 116),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3209 u94 94),Z7301,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z772 u71 71),(R (R Z4736 u8 8) u72 72),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u27 Z1558 27),(R Z5547 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2493 57),Z6779,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3314,(R (R Z7457 u52 52) u116 116),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3620,(R (R Z7783 u52 52) u116 116),(R u10 (R u1 Z37 1) 10)⟩,⟨Z989,(R (R Z4855 u8 8) u72 72),Z989,Z989⟩,⟨(R u101 Z1903 101),Z6018,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2840,Z6944,Z2840,Z2840⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3868,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u21 Z1152 21),Z4999,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2233 44),(R (R Z6333 u52 52) u116 116),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2979 121),(R Z7080 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z671,Z4298,Z671,Z671⟩,⟨(R u91 Z1388 91),Z5234,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,Z6678,Z2415,Z2415⟩,⟨Z3258,(R (R Z7339 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4755 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1598 91),Z5659,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2565 u34 34) u52 52),Z6804,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,⟨Z3359,(R (R Z7483 u52 52) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3692,Z7805,(R u1 Z99 1)⟩,⟨Z1032,(R (R Z4882 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1987 101),Z6070,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2869,Z6980,Z2869,Z2869⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3994 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1206,Z5039,Z1206,Z1206⟩,⟨Z2299,Z6458,Z2299,Z2299⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7116 u71 71),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u30 Z687 30),Z4414,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1423 91),Z5394,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2439,Z6716,Z2439,Z2439⟩,⟨Z3275,Z7383,Z3275,Z3275⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4776 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1653 u94 94),Z5750,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2642 u116 116),Z6857,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3417,Z7536,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z176,Z3756,(R (R Z7837 u52 52) u116 116),Z176⟩,⟨(R u21 Z1096 21),Z4908,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z2059 u72 72) u102 102),(R Z6123 u71 71),(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨(R Z2907 u116 116),(R (R Z7023 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z596,Z4054,Z596,Z596⟩,⟨Z1245,Z5115,Z1245,Z1245⟩,⟨(R Z2350 u38 38),Z6491,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3172,(R (R (R Z7159 u52 52) u71 71) u116 116),Z3172,Z3172⟩⟩,⟨⟨Z725,Z4594,Z725,Z725⟩,⟨(R u30 Z1503 30),Z5474,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2463,(R Z6740 u71 71),Z2463,Z2463⟩,⟨Z3294,Z7403,Z3294,Z3294⟩⟩,⟨⟨Z907,(R (R Z4802 u8 8) u72 72),Z907,Z907⟩,⟨Z1765,Z5848,Z1765,Z1765⟩,⟨Z2764,(R (R Z6879 u52 52) u116 116),Z2764,Z2764⟩,⟨Z3489,Z7565,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z7681,(R u65 Z20 65)⟩,⟨(R u27 Z941 27),(R (R Z4831 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1878 37),Z5998,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2805 u102 102),(R (R Z6928 u52 52) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3824,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1133,Z4962,Z1133,Z1133⟩,⟨Z2207,(R (R Z6277 u52 52) u116 116),Z2207,Z2207⟩,⟨(R u121 Z2944 121),(R (R (R Z7064 u52 52) u71 71) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z645,Z4178,Z645,Z645⟩,⟨(R (R Z1358 u74 74) u94 94),Z5177,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2388,Z6628,Z2388,Z2388⟩,⟨Z3233,Z7311,Z3233,Z3233⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4740 u8 8) u72 72),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1570 27),Z5570,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2516 121),Z6787,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3319,Z7462,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3647,(R (R Z7787 u52 52) u116 116),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1003,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1003,Z1003⟩,⟨(R u37 Z1960 37),Z6026,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2853,Z6951,Z2853,Z2853⟩⟩,⟨⟨(R Z455 u74 74),Z3883,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u21 Z1164 21),(R Z5013 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2242 44),Z6340,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7087 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z675,(R Z4330 u36 36),Z675,Z675⟩,⟨(R u91 Z1392 91),Z5315,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2424,(R (R Z6689 u52 52) u116 116),Z2424,Z2424⟩,⟨Z3263,Z7362,Z3263,Z3263⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4760 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u30 Z1620 30),(R Z5710 u36 36),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u98 Z2577 98),Z6823,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3376,Z7487,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,Z7809,(R u65 Z117 65)⟩,⟨(R Z1039 u116 116),(R (R Z4887 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2011,(R (R Z6085 u52 52) u116 116),Z2011,Z2011⟩,⟨Z2879,Z7004,Z2879,Z2879⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4006 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1219,Z5060,Z1219,Z1219⟩,⟨(R u101 Z2311 101),Z6463,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3117 57),(R Z7140 u71 71),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4474 u36 36),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1427 91),Z5420,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,Z6723,Z2443,Z2443⟩,⟨Z3279,Z7387,Z3279,Z3279⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4784 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1657,(R Z5771 u36 36),Z1657,Z1657⟩,⟨(R u37 Z2703 37),Z6861,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3443,Z7541,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3776,Z7841,(R Z188 u72 72)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z4914,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u57 Z2083 57),(R Z6138 u71 71),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2916 57),(R (R Z7027 u52 52) u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4074,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1252 u72 72),Z5123,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2355 u38 38),Z6571,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u30 Z3178 30),(R (R (R Z7163 u52 52) u71 71) u116 116),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z729,Z4662,Z729,Z729⟩,⟨(R u30 Z1508 30),Z5491,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2470,(R Z6745 u71 71),Z2470,Z2470⟩,⟨Z3300,Z7408,Z3300,Z3300⟩⟩,⟨⟨Z914,(R (R Z4809 u8 8) u72 72),Z914,Z914⟩,⟨Z1791,Z5852,Z1791,Z1791⟩,⟨(R Z2778 u38 38),Z6883,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3496,(R (R Z7656 u52 52) u116 116),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R (R Z7663 u52 52) u116 116),(R u1 Z5 1)⟩,⟨Z922,(R (R Z4814 u8 8) u72 72),Z922,Z922⟩,⟨Z1811,(R (R Z5939 u52 52) u116 116),Z1811,Z1811⟩,⟨Z2784,(R Z6895 u71 71),Z2784,Z2784⟩⟩,⟨⟨(R Z193 u72 72),Z3789,Z7846,(R Z193 u72 72)⟩,⟨(R u21 Z1105 21),Z4926,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2106 121),(R Z6162 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2933 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z621,Z4094,Z621,Z621⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5136,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2362,(R (R Z6586 u52 52) u116 116),Z2362,Z2362⟩,⟨Z3196,(R (R (R Z7169 u52 52) u71 71) u116 116),Z3196,Z3196⟩⟩,⟨⟨Z747,Z4714,Z747,Z747⟩,⟨(R u30 Z1514 30),Z5509,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2481,Z6771,Z2481,Z2481⟩,⟨Z3306,(R (R Z7430 u52 52) u116 116),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3598,Z7770,(R u65 Z26 65)⟩,⟨(R u91 Z967 91),(R (R Z4842 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1885 37),Z6008,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2829,Z6934,Z2829,Z2829⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3835,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4979,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R Z2220 u108 108),Z6313,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2954 57),(R Z7070 u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z657,Z4242,Z657,Z657⟩,⟨(R u91 Z1380 91),Z5191,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2403,Z6662,Z2403,Z2403⟩,⟨Z3241,Z7317,Z3241,Z3241⟩⟩,⟨⟨Z783,(R (R Z4747 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1585 91),Z5604,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2532 121),Z6792,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3327,Z7474,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3666,(R (R Z7792 u52 52) u116 116),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1015 u52 52),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u37 Z1971 37),Z6044,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2858,Z6957,Z2858,Z2858⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z3974 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5026,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u37 Z2278 37),Z6377,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7093 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z680,Z4358,Z680,Z680⟩,⟨(R u27 Z1400 27),Z5356,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2432,(R (R Z6694 u52 52) u116 116),Z2432,Z2432⟩,⟨Z3268,Z7369,Z3268,Z3268⟩⟩,⟨⟨Z810,(R (R Z4766 u8 8) u72 72),Z810,Z810⟩,⟨Z1640,Z5734,Z1640,Z1640⟩,⟨(R Z2589 u116 116),Z6848,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3385,Z7507,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3746,(R (R Z7814 u52 52) u116 116),Z141⟩,⟨(R u21 Z1053 21),(R (R Z4900 u8 8) u72 72),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R Z2036 u8 8) u36 36),Z6098,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2893,Z7010,Z2893,Z2893⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4023 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1229,Z5090,Z1229,Z1229⟩,⟨(R u101 Z2322 101),(R (R Z6478 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3142 121),(R Z7146 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4538,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5450,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2449,Z6729,Z2449,Z2449⟩,⟨Z3284,(R (R Z7393 u52 52) u116 116),Z3284,Z3284⟩⟩,⟨⟨(R u65 Z866 65),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u98 Z1753 98),Z5793,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u101 Z2732 101),Z6872,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3460,Z7554,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3540,(R (R Z7674 u52 52) u116 116),(R u1 Z10 1)⟩,⟨Z930,(R (R Z4820 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1815 u97 97),(R Z5958 u71 71),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2792,(R Z6900 u71 71),Z2792,Z2792⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3813,(R (R Z7850 u52 52) u116 116),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u30 Z1109 30),Z4930,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6238,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2937 121),Z7036,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z634,Z4130,Z634,Z634⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5144,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2374,Z6606,Z2374,Z2374⟩,⟨(R Z3206 u94 94),Z7295,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z757,(R (R Z4733 u8 8) u72 72),Z757,Z757⟩,⟨(R u30 Z1521 30),Z5530,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R Z2486 u108 108),Z6776,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3311,Z7453,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3613,Z7774,(R (R u65 Z34 65) u97 97)⟩,⟨(R u91 Z977 91),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1897 101),Z6012,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2836,Z6941,Z2836,Z2836⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨(R Z1147 u94 94),Z4993,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u44 Z2227 44),Z6320,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2976 121),(R Z7077 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z668,Z4258,Z668,Z668⟩,⟨(R u91 Z1384 91),Z5210,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2411,(R (R Z6674 u52 52) u116 116),Z2411,Z2411⟩,⟨Z3251,Z7335,Z3251,Z3251⟩⟩,⟨⟨Z790,(R (R Z4752 u8 8) u72 72),Z790,Z790⟩,⟨(R u91 Z1592 91),Z5648,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2559,Z6801,Z2559,Z2559⟩,⟨Z3353,(R (R Z7479 u52 52) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3689,Z7796,(R u1 Z90 1)⟩,⟨Z1026,(R (R Z4876 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1983,Z6065,Z1983,Z1983⟩,⟨Z2863,Z6977,Z2863,Z2863⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3982 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1201,Z5033,Z1201,Z1201⟩,⟨(R u37 Z2291 37),(R (R Z6387 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7113 u71 71),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u10 Z684 10),Z4390,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1404 27),Z5383,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2436 44),Z6712,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3272,Z7374,Z3272,Z3272⟩⟩,⟨⟨Z819,(R (R Z4772 u8 8) u72 72),Z819,Z819⟩,⟨Z1650,Z5747,Z1650,Z1650⟩,⟨Z2632,Z6853,Z2632,Z2632⟩,⟨Z3412,Z7533,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3752,Z7834,(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4904,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2045,(R Z6114 u71 71),Z2045,Z2045⟩,⟨Z2900,Z7014,Z2900,Z2900⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4042 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1238,Z5102,Z1238,Z1238⟩,⟨Z2342,Z6486,Z2342,Z2342⟩,⟨(R u121 Z3150 121),(R Z7150 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4562 u36 36),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5465 u36 36),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u44 Z2453 44),(R Z6734 u71 71),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3291,Z7397,Z3291,Z3291⟩⟩,⟨⟨Z898,(R (R Z4799 u8 8) u72 72),Z898,Z898⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5834,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R Z2748 u85 85),Z6876,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3471,(R (R Z7561 u52 52) u116 116),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3548,(R (R Z7678 u52 52) u116 116),(R u1 Z17 1)⟩,⟨Z934,(R (R Z4824 u8 8) u72 72),Z934,Z934⟩,⟨Z1851,Z5984,Z1851,Z1851⟩,⟨(R Z2802 u102 102),Z6924,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z294 u72 72),Z3818,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u30 Z1113 30),Z4954,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2170,Z6262,Z2170,Z2170⟩,⟨(R u121 Z2941 121),(R Z7059 u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4150 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R (R Z1354 u74 74) u94 94),Z5174,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨(R Z2380 u102 102),Z6618,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3210 u94 94),(R (R Z7303 u52 52) u116 116),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z773,(R (R Z4737 u8 8) u72 72),Z773,Z773⟩,⟨(R u27 Z1560 27),Z5559,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2497 57),Z6781,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3315,Z7458,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,Z7784,(R u1 Z38 1)⟩,⟨Z992,(R (R Z4856 u8 8) u72 72),Z992,Z992⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6020,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2843,Z6945,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z443 65),Z3875,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1158,Z5000,Z1158,Z1158⟩,⟨(R u44 Z2235 44),(R (R Z6334 u52 52) u116 116),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2980 121),(R Z7081 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4314,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1389 91),Z5235,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2416,Z6680,Z2416,Z2416⟩,⟨Z3259,Z7340,Z3259,Z3259⟩⟩,⟨⟨Z800,(R (R Z4756 u8 8) u72 72),Z800,Z800⟩,⟨Z1603,Z5691,Z1603,Z1603⟩,⟨(R (R Z2567 u34 34) u52 52),Z6805,(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,⟨Z3372,(R (R Z7484 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3694,Z7806,(R u1 Z100 1)⟩,⟨Z1036,(R (R Z4883 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u101 Z1995 101),Z6078,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2873,Z6981,Z2873,Z2873⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3998 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1208,Z5052,Z1208,Z1208⟩,⟨(R u101 Z2304 101),Z6460,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7117 u71 71),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u30 (R u10 Z688 10) 30),Z4423,(R u30 (R u10 Z688 10) 30),(R u30 (R u10 Z688 10) 30)⟩,⟨(R u91 Z1424 91),Z5399,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2440 44),Z6717,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3276,(R (R Z7384 u52 52) u116 116),Z3276,Z3276⟩⟩,⟨⟨Z826,(R (R Z4777 u8 8) u72 72),Z826,Z826⟩,⟨(R Z1654 u94 94),Z5751,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2644 u116 116),Z6858,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3418,Z7537,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z177,Z3757,(R (R Z7838 u52 52) u116 116),Z177⟩,⟨(R u30 (R u21 Z1097 21) 30),Z4910,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R (R Z2060 u72 72) u102 102),(R Z6134 u71 71),(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨(R Z2908 u116 116),Z7024,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z608,Z4062,Z608,Z608⟩,⟨Z1249,Z5116,Z1249,Z1249⟩,⟨(R Z2351 u38 38),Z6492,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u30 Z3173 30),(R Z7160 u71 71),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z726,Z4610,Z726,Z726⟩,⟨(R u30 Z1504 30),Z5478,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2464,(R Z6742 u71 71),Z2464,Z2464⟩,⟨Z3297,Z7405,Z3297,Z3297⟩⟩,⟨⟨Z908,(R (R (R Z4803 u8 8) u36 36) u72 72),Z908,Z908⟩,⟨(R Z1786 u36 36),Z5849,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2774 u38 38),(R (R Z6880 u52 52) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3491,Z7652,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R (R Z7682 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),(R (R Z4834 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),Z6000,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,Z6929,Z2806,Z2806⟩⟩,⟨⟨(R Z298 u102 102),Z3825,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1134,Z4963,Z1134,Z1134⟩,⟨Z2211,(R (R Z6278 u52 52) u116 116),Z2211,Z2211⟩,⟨(R u121 Z2945 121),(R Z7065 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z647,Z4198,Z647,Z647⟩,⟨(R u27 Z1364 27),Z5187,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2389,Z6654,Z2389,Z2389⟩,⟨Z3234,Z7312,Z3234,Z3234⟩⟩,⟨⟨Z777,(R (R (R Z4741 u8 8) u36 36) u72 72),Z777,Z777⟩,⟨(R u27 Z1571 27),Z5591,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2519 121),Z6788,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3321,Z7463,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,Z7788,(R u65 Z62 65)⟩,⟨Z1006,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1006,Z1006⟩,⟨(R u37 Z1961 37),(R Z6030 u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2854,Z6953,Z2854,Z2854⟩⟩,⟨⟨(R u10 Z462 10),Z3884,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1173,(R Z5014 u36 36),Z1173,Z1173⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6346,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7089 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4338,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1393 91),Z5327,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2427,(R (R Z6690 u52 52) u116 116),Z2427,Z2427⟩,⟨Z3264,Z7365,Z3264,Z3264⟩⟩,⟨⟨Z804,(R (R Z4761 u8 8) u72 72),Z804,Z804⟩,⟨(R u30 Z1621 30),(R Z5714 u36 36),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u98 Z2584 98),Z6824,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3378,Z7488,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,Z7810,(R u65 Z118 65)⟩,⟨(R Z1040 u116 116),(R (R Z4888 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6086 u52 52) u116 116),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R Z2881 u52 52),(R (R Z7005 u52 52) u116 116),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1222 u8 8),(R Z5063 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2313 101),Z6464,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3132 121),(R (R (R Z7141 u52 52) u71 71) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z699,Z4486,Z699,Z699⟩,⟨(R u91 Z1428 91),Z5428,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2444,Z6725,Z2444,Z2444⟩,⟨Z3280,(R (R Z7388 u52 52) u116 116),Z3280,Z3280⟩⟩,⟨⟨Z830,(R (R Z4785 u8 8) u72 72),Z830,Z830⟩,⟨(R Z1658 u94 94),(R Z5772 u36 36),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u37 Z2708 37),Z6862,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3445,(R (R Z7542 u52 52) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3778,Z7842,(R Z189 u72 72)⟩,⟨(R u21 Z1101 21),Z4918,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2093 121),(R Z6140 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),Z7028,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4075,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1253 u72 72),Z5125,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2356,Z6572,Z2356,Z2356⟩,⟨Z3186,(R Z7164 u71 71),Z3186,Z3186⟩⟩,⟨⟨Z733,Z4666,Z733,Z733⟩,⟨(R u30 Z1509 30),Z5493,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2471,(R Z6746 u71 71),Z2471,Z2471⟩,⟨Z3301,Z7425,Z3301,Z3301⟩⟩,⟨⟨Z916,(R (R Z4810 u8 8) u72 72),Z916,Z916⟩,⟨Z1797,Z5869,Z1797,Z1797⟩,⟨(R Z2779 u38 38),(R Z6885 u71 71),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3508,Z7657,Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,Z7664,(R u1 Z6 1)⟩,⟨Z925,(R (R Z4815 u8 8) u72 72),Z925,Z925⟩,⟨(R Z1812 u97 97),Z5953,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2786,(R Z6896 u71 71),Z2786,Z2786⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3792,Z7847,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u30 Z1106 30),(R Z4927 u36 36),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u121 Z2109 121),(R Z6166 u71 71),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2934 121),(R (R Z7033 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z622,Z4110,Z622,Z622⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5137,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2367,(R (R Z6588 u52 52) u116 116),Z2367,Z2367⟩,⟨Z3198,(R Z7170 u71 71),Z3198,Z3198⟩⟩,⟨⟨Z751,Z4722,Z751,Z751⟩,⟨(R u30 Z1515 30),Z5510,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2482 u108 108),Z6773,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3308,Z7431,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3599,Z7771,(R u65 Z28 65)⟩,⟨(R u91 Z970 91),(R (R Z4845 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6009,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2830,Z6937,Z2830,Z2830⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3840,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1144 u85 85),(R Z4981 u36 36),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2221 u108 108),Z6314,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2973 121),(R Z7073 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z660,Z4246,Z660,Z660⟩,⟨(R u91 Z1381 91),Z5192,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2404,Z6666,Z2404,Z2404⟩,⟨Z3245,Z7318,Z3245,Z3245⟩⟩,⟨⟨Z784,(R (R Z4748 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1586 91),Z5625,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2537 u97 97),Z6794,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3341,(R (R Z7475 u52 52) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3668,(R (R Z7793 u52 52) u116 116),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1016,(R (R Z4869 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u37 Z1972 37),Z6046,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2859,Z6973,Z2859,Z2859⟩⟩,⟨⟨(R u10 Z483 10),(R (R Z3975 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5027,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 Z2281 37),Z6379,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7109 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u30 Z681 30),Z4370,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1401 27),Z5366,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2433,(R (R Z6696 u52 52) u116 116),Z2433,Z2433⟩,⟨Z3269,Z7371,Z3269,Z3269⟩⟩,⟨⟨Z813,(R (R Z4767 u8 8) u72 72),Z813,Z813⟩,⟨Z1641,Z5735,Z1641,Z1641⟩,⟨Z2594,Z6850,Z2594,Z2594⟩,⟨Z3386,(R (R Z7508 u52 52) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z149,Z3747,Z7815,Z149⟩,⟨(R u21 Z1057 21),(R (R Z4901 u8 8) u72 72),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6100,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2894,Z7011,Z2894,Z2894⟩⟩,⟨⟨Z565,(R (R Z4034 u8 8) u72 72),Z565,Z565⟩,⟨Z1231,Z5091,Z1231,Z1231⟩,⟨Z2325,(R (R Z6480 u52 52) u116 116),Z2325,Z2325⟩,⟨(R u121 Z3143 121),(R Z7147 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4542,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5452,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2450,Z6730,Z2450,Z2450⟩,⟨Z3285,(R (R Z7394 u52 52) u116 116),Z3285,Z3285⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4792 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u98 Z1758 98),Z5799,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u101 Z2734 101),Z6873,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3463,Z7555,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,Z7675,(R u1 Z11 1)⟩,⟨Z931,(R (R Z4821 u8 8) u72 72),Z931,Z931⟩,⟨(R Z1817 u97 97),Z5966,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2794,Z6917,Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3814,(R (R Z7851 u52 52) u116 116),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u30 Z1110 30),Z4934,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u98 Z2148 98),Z6246,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2938 121),(R Z7053 u71 71),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z637,Z4138,Z637,Z637⟩,⟨Z1307,Z5145,Z1307,Z1307⟩,⟨(R Z2376 u102 102),Z6610,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z3207 u94 94),Z7298,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z760,(R (R Z4734 u8 8) u72 72),Z760,Z760⟩,⟨(R u30 Z1524 30),Z5538,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R Z2487 u108 108),Z6777,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3312,Z7455,Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7775,Z35⟩,⟨(R u91 Z980 91),(R (R Z4851 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1901 101),(R (R Z6014 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2837,(R (R Z6942 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3861,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1148,Z4994,Z1148,Z1148⟩,⟨(R u44 Z2229 44),Z6326,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2977 121),(R (R (R Z7078 u52 52) u71 71) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z669,Z4263,Z669,Z669⟩,⟨(R u91 Z1385 91),Z5230,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2412,(R (R Z6675 u52 52) u116 116),Z2412,Z2412⟩,⟨Z3252,Z7337,Z3252,Z3252⟩⟩,⟨⟨Z796,(R (R Z4753 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1596 91),Z5650,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2562 u34 34) u52 52),(R (R Z6802 u52 52) u116 116),(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,⟨Z3355,Z7480,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,Z7803,(R u1 Z91 1)⟩,⟨Z1027,(R (R Z4879 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1985 101),Z6066,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2867,(R (R Z6978 u52 52) u116 116),Z2867,Z2867⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3986 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1202,Z5034,Z1202,Z1202⟩,⟨(R u37 Z2294 37),(R (R Z6388 u52 52) u116 116),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3100 u116 116),(R (R (R Z7114 u52 52) u71 71) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u30 Z685 30),Z4394,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1421 91),Z5387,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2437,(R Z6713 u71 71),Z2437,Z2437⟩,⟨Z3273,Z7375,Z3273,Z3273⟩⟩,⟨⟨Z822,(R (R Z4773 u8 8) u72 72),Z822,Z822⟩,⟨Z1651,Z5748,Z1651,Z1651⟩,⟨Z2639,Z6854,Z2639,Z2639⟩,⟨Z3413,Z7534,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3753,Z7835,(R Z165 u36 36)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4906,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2054,(R Z6121 u71 71),Z2054,Z2054⟩,⟨Z2901,Z7015,Z2901,Z2901⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4046 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1240,Z5104,Z1240,Z1240⟩,⟨Z2345,Z6488,Z2345,Z2345⟩,⟨Z3155,(R Z7151 u71 71),Z3155,Z3155⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z4574 u36 36),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u30 Z1501 30),(R Z5466 u36 36),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u44 Z2454 44),(R Z6736 u71 71),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3292,Z7399,Z3292,Z3292⟩⟩,⟨⟨Z904,(R (R Z4800 u8 8) u72 72),Z904,Z904⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5836,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2753,Z6877,Z2753,Z2753⟩,⟨Z3472,(R (R Z7562 u52 52) u116 116),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3550,Z7679,(R (R u1 Z18 1) u5 5)⟩,⟨Z935,(R (R Z4826 u8 8) u72 72),Z935,Z935⟩,⟨(R u98 Z1857 98),Z5993,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2803 u102 102),Z6926,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3820,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1114,Z4957,Z1114,Z1114⟩,⟨(R u44 Z2175 44),Z6270,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2942 121),(R Z7060 u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4154,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1355 u94 94),Z5175,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2381 u102 102),Z6622,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3211,Z7304,Z3211,Z3211⟩⟩,⟨⟨(R Z774 u71 71),(R (R Z4738 u8 8) u72 72),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1564 27),Z5562,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2499 57),Z6784,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3316,Z7459,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3644,Z7785,(R u10 (R u1 Z40 1) 10)⟩,⟨Z995,(R (R Z4857 u8 8) u72 72),Z995,Z995⟩,⟨Z1958,Z6022,Z1958,Z1958⟩,⟨Z2847,Z6947,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1160 21),Z5009,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 Z2236 44),(R (R Z6335 u52 52) u116 116),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2981 121),(R Z7083 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z673,Z4318,Z673,Z673⟩,⟨(R u91 Z1390 91),Z5239,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,Z6684,Z2418,Z2418⟩,⟨Z3260,Z7341,Z3260,Z3260⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4757 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1606,Z5703,Z1606,Z1606⟩,⟨(R u98 Z2573 98),Z6820,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3373,(R (R Z7485 u52 52) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3696,Z7807,(R u1 Z101 1)⟩,⟨(R Z1037 u116 116),(R (R Z4885 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1996 101),Z6082,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2874,Z7001,Z2874,Z2874⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4002 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1210,Z5054,Z1210,Z1210⟩,⟨(R u101 Z2307 101),Z6461,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3111 57),(R Z7137 u71 71),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u10 Z689 10),Z4455,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1425 91),Z5400,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2441 44),Z6719,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3277,Z7385,Z3277,Z3277⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4780 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1655 u94 94),(R Z5761 u36 36),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2645 u116 116),(R (R Z6859 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3420,Z7538,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z182,Z3763,(R (R Z7839 u52 52) u116 116),Z182⟩,⟨(R u21 Z1098 21),(R Z4911 u36 36),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z2061 u72 72) u102 102),(R Z6135 u71 71),(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨(R Z2910 u116 116),Z7025,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R Z612 u74 74),Z4066,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1250 u72 72),(R Z5117 u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2353 u38 38),Z6569,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u30 Z3174 30),(R Z7161 u71 71),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z727,Z4658,Z727,Z727⟩,⟨(R u30 Z1506 30),Z5481,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2465,(R Z6743 u71 71),Z2465,Z2465⟩,⟨Z3298,Z7406,Z3298,Z3298⟩⟩,⟨⟨Z910,(R (R Z4804 u8 8) u72 72),Z910,Z910⟩,⟨(R Z1787 u36 36),Z5850,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2776 u38 38),Z6881,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3493,Z7654,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R Z7683 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u27 Z947 27),(R (R Z4836 u8 8) u72 72),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 Z1880 37),Z6005,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2811,Z6930,Z2811,Z2811⟩⟩,⟨⟨Z317,Z3826,Z317,Z317⟩,⟨Z1137,Z4964,Z1137,Z1137⟩,⟨Z2214,Z6282,Z2214,Z2214⟩,⟨(R u57 Z2948 57),(R Z7066 u71 71),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z648,Z4210,Z648,Z648⟩,⟨(R u27 Z1377 27),Z5188,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2392,(R (R Z6657 u52 52) u116 116),Z2392,Z2392⟩,⟨Z3236,Z7314,Z3236,Z3236⟩⟩,⟨⟨Z778,(R (R Z4742 u8 8) u72 72),Z778,Z778⟩,⟨(R u27 Z1572 27),Z5594,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2523 121),(R (R Z6789 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3323,(R (R Z7464 u52 52) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,Z7789,(R u65 Z64 65)⟩,⟨(R Z1011 u52 52),(R (R (R Z4864 u8 8) u36 36) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1962 37),Z6038,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2855,Z6954,Z2855,Z2855⟩⟩,⟨⟨(R u10 Z475 10),Z3888,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1181,(R Z5018 u36 36),Z1181,Z1181⟩,⟨(R u44 Z2246 44),Z6366,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7090 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u30 (R u10 Z677 10) 30),Z4342,(R u30 (R u10 Z677 10) 30),(R u30 (R u10 Z677 10) 30)⟩,⟨(R u27 Z1396 27),Z5328,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2429,(R (R Z6691 u52 52) u116 116),Z2429,Z2429⟩,⟨Z3265,(R (R Z7366 u52 52) u116 116),Z3265,Z3265⟩⟩,⟨⟨Z806,(R (R Z4762 u8 8) u72 72),Z806,Z806⟩,⟨(R u30 Z1622 30),(R Z5716 u36 36),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2585,(R (R Z6825 u52 52) u116 116),Z2585,Z2585⟩,⟨Z3380,Z7503,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,Z7811,(R u65 Z129 65)⟩,⟨(R Z1041 u116 116),(R (R Z4892 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6088 u52 52) u116 116),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2887,Z7006,Z2887,Z2887⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4014 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1224 u8 8),Z5066,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2316 101),Z6470,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3136 121),(R Z7142 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z701,Z4498,Z701,Z701⟩,⟨(R u91 Z1429 91),Z5430,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2446 44),Z6726,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3281,Z7389,Z3281,Z3281⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4786 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5773 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6869,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3446,Z7544,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3784,(R (R Z7843 u52 52) u116 116),(R Z190 u72 72)⟩,⟨(R u21 Z1102 21),Z4922,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2096 121),(R Z6146 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2930 121),Z7029,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4078,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1254,Z5127,Z1254,Z1254⟩,⟨Z2358,Z6578,Z2358,Z2358⟩,⟨Z3187,(R Z7165 u71 71),Z3187,Z3187⟩⟩,⟨⟨Z735,Z4667,Z735,Z735⟩,⟨(R u30 Z1510 30),Z5503,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2475,(R Z6747 u71 71),Z2475,Z2475⟩,⟨Z3302,Z7426,Z3302,Z3302⟩⟩,⟨⟨Z918,(R (R Z4811 u8 8) u72 72),Z918,Z918⟩,⟨Z1799,Z5870,Z1799,Z1799⟩,⟨Z2780,(R Z6886 u71 71),Z2780,Z2780⟩,⟨Z3517,Z7658,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3525,Z7665,(R u1 Z7 1)⟩,⟨Z926,(R (R (R Z4816 u8 8) u36 36) u72 72),Z926,Z926⟩,⟨(R Z1813 u97 97),Z5954,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2788,(R (R (R Z6897 u52 52) u71 71) u116 116),Z2788,Z2788⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3810,Z7848,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1107,Z4928,Z1107,Z1107⟩,⟨(R Z2112 u97 97),(R Z6168 u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2935 121),Z7034,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z628,Z4114,Z628,Z628⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5140,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2368,Z6598,Z2368,Z2368⟩,⟨Z3201,(R Z7171 u71 71),Z3201,Z3201⟩⟩,⟨⟨Z753,Z4726,Z753,Z753⟩,⟨(R u30 Z1516 30),Z5519,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2483 u108 108),Z6774,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3309,Z7432,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3602,(R (R Z7772 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R u91 Z971 91),(R (R Z4846 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1895 101),Z6010,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2833,Z6938,Z2833,Z2833⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3841,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4982,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u44 Z2224 44),Z6316,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2974 121),(R Z7074 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z665,Z4250,Z665,Z665⟩,⟨(R u91 Z1382 91),Z5194,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2406,Z6667,Z2406,Z2406⟩,⟨Z3246,Z7319,Z3246,Z3246⟩⟩,⟨⟨Z787,(R (R Z4749 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1590 91),Z5630,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,Z6798,Z2541,Z2541⟩,⟨Z3351,Z7476,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3670,Z7794,Z88⟩,⟨Z1018,(R (R Z4872 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u37 Z1973 37),Z6054,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2861,Z6974,Z2861,Z2861⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z3978 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1199 u71 71),Z5028,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z2284 37),(R (R Z6385 u52 52) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7110 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z682 10),Z4374,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1402 27),(R Z5375 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2434,(R (R Z6698 u52 52) u116 116),Z2434,Z2434⟩,⟨Z3270,Z7372,Z3270,Z3270⟩⟩,⟨⟨Z815,(R (R Z4769 u8 8) u72 72),Z815,Z815⟩,⟨Z1642,Z5736,Z1642,Z1642⟩,⟨(R Z2616 u52 52),Z6851,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3388,Z7509,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3749,Z7816,(R Z162 u8 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4902 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2042,(R Z6106 u71 71),Z2042,Z2042⟩,⟨Z2895,(R (R Z7012 u52 52) u116 116),Z2895,Z2895⟩⟩,⟨⟨Z570,(R (R Z4035 u8 8) u72 72),Z570,Z570⟩,⟨Z1232,(R Z5092 u36 36),Z1232,Z1232⟩,⟨Z2329,Z6482,Z2329,Z2329⟩,⟨(R u121 Z3144 121),(R (R (R Z7148 u52 52) u71 71) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4546,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5455,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2451,(R Z6732 u71 71),Z2451,Z2451⟩,⟨Z3288,Z7395,Z3288,Z3288⟩⟩,⟨⟨Z883,(R (R Z4795 u8 8) u72 72),Z883,Z883⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5820,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u101 Z2738 101),(R (R Z6874 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3469,(R (R Z7557 u52 52) u116 116),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,Z7676,(R u1 Z15 1)⟩,⟨Z932,(R (R Z4822 u8 8) u72 72),Z932,Z932⟩,⟨(R u98 Z1845 98),Z5974,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2797,Z6920,Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3816,Z7852,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1111,Z4935,Z1111,Z1111⟩,⟨(R u98 Z2160 98),Z6248,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2939 121),(R Z7054 u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4142,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u30 (R u10 Z1319 10) 30),Z5146,(R u30 (R u10 Z1319 10) 30),(R u30 (R u10 Z1319 10) 30)⟩,⟨(R Z2377 u102 102),(R (R Z6614 u52 52) u116 116),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3208 u94 94),Z7299,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z771 u71 71),(R (R Z4735 u8 8) u72 72),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u30 Z1526 30),Z5540,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u57 Z2490 57),Z6778,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3313,Z7456,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,Z7782,(R u1 Z36 1)⟩,⟨Z985,(R (R Z4852 u8 8) u72 72),Z985,Z985⟩,⟨(R u101 Z1902 101),(R (R Z6016 u52 52) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2839,Z6943,Z2839,Z2839⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3866,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u21 Z1151 21),Z4995,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2230 44),Z6332,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2978 121),(R Z7079 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z670,(R Z4274 u36 36),Z670,Z670⟩,⟨(R u91 Z1387 91),Z5231,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,(R (R Z6676 u52 52) u116 116),Z2414,Z2414⟩,⟨Z3257,Z7338,Z3257,Z3257⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4754 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1597 91),Z5656,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2564 u34 34) u52 52),Z6803,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,⟨Z3357,Z7481,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R (R Z7804 u52 52) u116 116),(R u1 Z92 1)⟩,⟨Z1029,(R (R Z4881 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1986 101),Z6068,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2868,Z6979,Z2868,Z2868⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z3990 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1205,Z5035,Z1205,Z1205⟩,⟨(R u37 Z2296 37),Z6390,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3101 u108 108),(R Z7115 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z686,Z4406,Z686,Z686⟩,⟨(R u91 Z1422 91),Z5390,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2438,Z6715,Z2438,Z2438⟩,⟨Z3274,Z7376,Z3274,Z3274⟩⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4774 u8 8) u36 36) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1652,Z5749,Z1652,Z1652⟩,⟨(R Z2641 u116 116),Z6855,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3415,(R (R Z7535 u52 52) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3754,Z7836,(R (R Z167 u8 8) u36 36)⟩,⟨Z1095,Z4907,Z1095,Z1095⟩,⟨(R Z2058 u102 102),(R Z6122 u71 71),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2905,Z7022,Z2905,Z2905⟩⟩,⟨⟨(R u44 Z583 44),Z4050,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1242,Z5106,Z1242,Z1242⟩,⟨Z2348,Z6489,Z2348,Z2348⟩,⟨Z3158,(R Z7158 u71 71),Z3158,Z3158⟩⟩,⟨⟨Z724,(R Z4578 u36 36),Z724,Z724⟩,⟨(R u30 Z1502 30),(R Z5470 u36 36),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2455,(R Z6739 u71 71),Z2455,Z2455⟩,⟨Z3293,Z7402,Z3293,Z3293⟩⟩,⟨⟨Z906,(R (R Z4801 u8 8) u72 72),Z906,Z906⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5847,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2755,(R (R Z6878 u52 52) u116 116),Z2755,Z2755⟩,⟨Z3475,(R (R Z7563 u52 52) u116 116),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,Z7680,(R u65 Z19 65)⟩,⟨Z936,(R (R Z4827 u8 8) u72 72),Z936,Z936⟩,⟨(R (R Z1869 u108 108) u116 116),Z5995,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2804 u102 102),Z6927,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3823,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u30 Z1115 30),Z4959,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u44 Z2179 44),Z6274,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2943 121),(R Z7062 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4158,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R (R Z1356 u74 74) u94 94),Z5176,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2382,Z6624,Z2382,Z2382⟩,⟨Z3219,Z7308,Z3219,Z3219⟩⟩,⟨⟨(R Z775 u71 71),(R (R Z4739 u8 8) u72 72),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u27 Z1565 27),Z5568,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2503 57),Z6785,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3317,Z7460,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,Z7786,(R u1 Z41 1)⟩,⟨Z1001,(R (R Z4858 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u37 Z1959 37),Z6024,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2849,Z6950,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1162 21),Z5010,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u44 Z2239 44),(R (R Z6336 u52 52) u116 116),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2982 121),(R Z7086 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u30 Z674 30),Z4322,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1391 91),(R Z5269 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2420,Z6686,Z2420,Z2420⟩,⟨Z3262,Z7342,Z3262,Z3262⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4759 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u30 Z1618 30),(R Z5709 u36 36),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2574,Z6821,Z2574,Z2574⟩,⟨Z3375,Z7486,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3727,(R (R Z7808 u52 52) u116 116),(R u65 Z116 65)⟩,⟨(R Z1038 u116 116),(R (R Z4886 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1998 101),Z6084,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2875,Z7003,Z2875,Z2875⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4003 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1214,Z5055,Z1214,Z1214⟩,⟨(R u101 Z2310 101),Z6462,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3112 57),(R Z7139 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u30 (R u10 Z690 10) 30),Z4470,(R u30 (R u10 Z690 10) 30),(R u30 (R u10 Z690 10) 30)⟩,⟨(R u91 Z1426 91),Z5402,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2442 44),Z6722,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3278,Z7386,Z3278,Z3278⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4783 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1656 u94 94),(R Z5765 u36 36),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2700,Z6860,Z2700,Z2700⟩,⟨Z3441,Z7540,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z187,Z3775,Z7840,Z187⟩,⟨(R u21 Z1099 21),Z4913,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z2063 u72 72) u102 102),(R Z6136 u71 71),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R Z2911 u116 116),Z7026,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4071,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1251 u72 72),Z5119,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2354 u38 38),Z6570,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u30 Z3176 30),(R Z7162 u71 71),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z728,Z4659,Z728,Z728⟩,⟨(R u30 Z1507 30),Z5490,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2469,(R (R (R Z6744 u52 52) u71 71) u116 116),Z2469,Z2469⟩,⟨Z3299,(R (R Z7407 u52 52) u116 116),Z3299,Z3299⟩⟩,⟨⟨Z913,(R (R Z4806 u8 8) u72 72),Z913,Z913⟩,⟨(R Z1788 u36 36),Z5851,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2777 u38 38),Z6882,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3495,Z7655,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,(R (R Z7684 u52 52) u116 116),(R u65 Z24 65)⟩,⟨(R u27 Z954 27),(R (R Z4838 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1882 37),Z6006,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2813,Z6931,Z2813,Z2813⟩⟩,⟨⟨Z320,Z3828,Z320,Z320⟩,⟨Z1140,(R Z4969 u36 36),Z1140,Z1140⟩,⟨(R Z2217 u108 108),Z6286,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2950 57),(R Z7067 u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z651,(R Z4214 u36 36),Z651,Z651⟩,⟨(R u91 Z1378 91),Z5189,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2398,(R (R Z6658 u52 52) u116 116),Z2398,Z2398⟩,⟨Z3239,Z7315,Z3239,Z3239⟩⟩,⟨⟨Z780,(R (R Z4744 u8 8) u72 72),Z780,Z780⟩,⟨(R u91 Z1580 91),Z5596,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2525 121),Z6790,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3325,Z7465,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3663,Z7790,(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1012 u52 52),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u37 Z1969 37),Z6040,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2856,(R (R Z6955 u52 52) u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u10 Z480 10),Z3890,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1183,Z5021,Z1183,Z1183⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6368,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7091 u52 52) u71 71) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4350,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1398 27),Z5333,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2430,(R (R Z6692 u52 52) u116 116),Z2430,Z2430⟩,⟨Z3266,Z7367,Z3266,Z3266⟩⟩,⟨⟨Z807,(R (R Z4764 u8 8) u72 72),Z807,Z807⟩,⟨Z1626,Z5731,Z1626,Z1626⟩,⟨(R u98 Z2586 98),Z6826,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3382,Z7504,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3743,(R (R Z7812 u52 52) u116 116),(R u65 Z130 65)⟩,⟨(R u21 Z1043 21),(R (R Z4898 u8 8) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6090,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2888,Z7007,Z2888,Z2888⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4018 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1225 u8 8),Z5076,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2317 101),Z6474,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3137 121),(R Z7143 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z706,Z4506,Z706,Z706⟩,⟨(R u91 Z1430 91),Z5443,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2447 44),(R (R Z6727 u52 52) u116 116),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3282,Z7390,Z3282,Z3282⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4787 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5784 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6870 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3447,Z7545,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z191,Z3786,(R (R Z7844 u52 52) u116 116),Z191⟩,⟨(R u30 (R u21 Z1103 21) 30),Z4924,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u121 Z2100 121),(R (R (R Z6154 u52 52) u71 71) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2931 121),Z7030,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4082 u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5131,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2359,Z6582,Z2359,Z2359⟩,⟨Z3192,(R (R (R Z7167 u52 52) u71 71) u116 116),Z3192,Z3192⟩⟩,⟨⟨Z738,Z4670,Z738,Z738⟩,⟨(R u30 Z1511 30),Z5505,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2476,Z6767,Z2476,Z2476⟩,⟨Z3303,Z7428,Z3303,Z3303⟩⟩,⟨⟨Z920,(R (R Z4812 u8 8) u72 72),Z920,Z920⟩,⟨Z1800,Z5871,Z1800,Z1800⟩,⟨Z2781,(R Z6892 u71 71),Z2781,Z2781⟩,⟨Z3519,Z7661,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40808 ok40808)
