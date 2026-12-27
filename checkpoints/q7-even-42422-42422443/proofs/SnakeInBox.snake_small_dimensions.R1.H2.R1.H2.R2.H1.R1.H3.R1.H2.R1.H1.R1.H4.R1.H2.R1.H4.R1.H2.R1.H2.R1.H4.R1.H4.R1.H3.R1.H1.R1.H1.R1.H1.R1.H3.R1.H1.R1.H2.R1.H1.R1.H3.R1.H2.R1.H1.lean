import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s38553 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3440955) (lf 122058407919676) (lf 155655)) (node (lf 12416524453) (lf 1638444) (lf 12416524453) (lf 12416524453)) (node (lf 123159329734856) (lf 963886881912307796) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590605) (lf 1044909887320080392) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112159649513604) (lf 3309933) (lf 8781388857392947822624) (lf 112159649513604)) (node (lf 417831) (lf 8412426949922274918424) (lf 417831) (lf 417831)) (node (lf 14967070931) (lf 98415417606152) (lf 14967070931) (lf 14967070931)) (node (lf 16712114357) (lf 8707863076682223829000) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129237069837) (lf 109964250251288) (lf 9445732873716808532038) (lf 51129237069837)) (node (lf 35738221912093) (lf 9371810766343270563868) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657838175) (lf 114354578415630) (lf 8657838175) (lf 8657838175)) (node (lf 139104664527069) (lf 8560136003903971360780) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123705863954585) (lf 139651400097918) (lf 123705863954585) (lf 123705863954585)) (node (lf 2654292) (lf 1135006070465789996) (lf 2654292) (lf 2654292)) (node (lf 128108608643271) (lf 990890335318802468) (lf 128108608643271) (lf 128108608643271)) (node (lf 1157564758855778496) (lf 936838887815544846) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1335443) (lf 3342661) (lf 130855843250256) (lf 1335443)) (node (lf 1342130966965370914) (lf 12080513076) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1744981) (lf 1117018065336205412) (lf 1744981) (lf 1744981)) (node (lf 139654017663206) (lf 6936669400828223897608) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5838725143) (lf 3375481) (lf 9445723845626832846880) (lf 5838725143)) (node (lf 2023591) (lf 8412670144302153367576) (lf 2023591) (lf 2023591)) (node (lf 12839492372788973043740) (lf 76973800013836) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658034793) (lf 999876089398542348) (lf 8658034793) (lf 8658034793))) (node (node (lf 121508719730829) (lf 837756401438113822) (lf 9445732885811436437596) (lf 121508719730829)) (node (lf 139101174472861) (lf 1026906484464451612) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345490653) (lf 11006828580) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985951) (lf 8560280119092047478796) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15235063971) (lf 1135032463510175844) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614601) (lf 1135023662652096556) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454243881) (lf 1062958375723958342) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244301) (lf 990906273405468686) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3260753) (lf 140753461313646) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 15436677222) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 118211661586583) (lf 9298185950421209350228) (lf 118211661586583) (lf 118211661586583)) (node (lf 13577380161132188991568) (lf 8707583853505326350344) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 88520954929289) (lf 13087473688) (lf 8117459195324550135844) (lf 88520954929289)) (node (lf 12953526441) (lf 7822131141761518780444) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 936847138179645452) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 140746884644876) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614550798358) (lf 963877534318641198) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341855) (lf 8265006123018195828766) (lf 8523341855) (lf 8523341855)) (node (lf 7181475939) (lf 15570231400) (lf 7181475939) (lf 7181475939)) (node (lf 70927023808625) (lf 11006148622) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 125906229436549) (lf 10201464856) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794243) (lf 1008916279774150708) (lf 1794243) (lf 1794243)) (node (lf 136904835670185) (lf 1112519964743286878) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326235) (lf 90170288537626) (lf 3326235) (lf 3326235)))) (node (node (node (lf 110512261243017) (lf 3244383) (lf 8560226083593100328986) (lf 110512261243017)) (node (lf 1482931) (lf 139653278580836) (lf 1482931) (lf 1482931)) (node (lf 8120967193) (lf 9372063005305799114848) (lf 8120967193) (lf 8120967193)) (node (lf 1859795) (lf 8781496930589865377800) (lf 1859795) (lf 1859795))) (node (node (lf 10404369013426366930962) (lf 14228676692) (lf 9445732855025110859812) (lf 10404369013426366930962)) (node (lf 9224227824150620029082) (lf 85769423519772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862871) (lf 1071933684510515212) (lf 140202833862871) (lf 140202833862871)) (node (lf 68727329366109) (lf 8191075021639542636556) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 35736342749213) (lf 1035935129564659776) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575613) (lf 109962437984296) (lf 12953575613) (lf 12953575613)) (node (lf 128108474425509) (lf 1112497970349654048) (lf 128108474425509) (lf 128108474425509)) (node (lf 116061638510497148659564608) (lf 1044919782924828686) (lf 116061638510497148659564608) (lf 116061638510497148659564608))) (node (node (lf 15503515783) (lf 139648446742556) (lf 15503515783) (lf 15503515783)) (node (lf 6375989319) (lf 1008916280579457088) (lf 6375989319) (lf 6375989319)) (node (lf 16040943843) (lf 7674476113383164837896) (lf 16040943843) (lf 16040943843)) (node (lf 3457321) (lf 127554087092256) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3309885) (lf 140750105870396) (lf 1106053)) (node (lf 128105521160357) (lf 15435874348) (lf 128105521160357) (lf 128105521160357)) (node (lf 5839167571) (lf 116561655234644) (lf 5839167571) (lf 5839167571)) (node (lf 138554371817676) (lf 84671522357256) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 1216014782356905990) (lf 3309935) (lf 8191201133424225517600) (lf 1216014782356905990)) (node (lf 1515699) (lf 954846689523761176) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 9127780360) (lf 16846119067) (lf 16846119067)) (node (lf 16443547861) (lf 8781695088973470040072) (lf 16443547861) (lf 16443547861))) (node (node (lf 51131384602653) (lf 756690508633669660) (lf 8781641085360360095824) (lf 51131384602653)) (node (lf 68723570810925) (lf 1117002669220626460) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010329633) (lf 135804450734094) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445872513900345131228) (lf 8191246158425383026700) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123708011454621) (lf 1117009265149542484) (lf 123708011454621) (lf 123708011454621)) (node (lf 1468229559387799623) (lf 109964048203820) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 131407143526599) (lf 1071955128611618852) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227907) (lf 1062939679260966926) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 129757136912476) (lf 9463472261)) (node (lf 4094009357) (lf 12483166266) (lf 4094009357) (lf 4094009357)) (node (lf 7852499029) (lf 138551887888496) (lf 7852499029) (lf 7852499029)) (node (lf 1144045712696983726) (lf 8191047997842755108872) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429659287) (lf 3473785) (lf 9445732852826087604256) (lf 14429659287)) (node (lf 4362543157) (lf 9371900836136794882072) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766869) (lf 720652909616037900) (lf 139103053766869) (lf 139103053766869)) (node (lf 141303956185273) (lf 1152998479010840588) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8117414157133615939724) (lf 107212987826206) (lf 8781713149551467921500) (lf 8117414157133615939724)) (node (lf 1135012671898730652) (lf 1116978477548830748) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 141302345490593) (lf 13289021510) (lf 141302345490593) (lf 141302345490593)) (node (lf 140204578824415) (lf 8560289126291302236172) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 55528088969251) (lf 136348770959472) (lf 55528088969251) (lf 55528088969251)) (node (lf 114362699792520) (lf 1026930677881012270) (lf 114362699792520) (lf 114362699792520)) (node (lf 66527500738601) (lf 1044949474772582480) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162383) (lf 1044956066809085966) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355901063) (lf 3211609) (lf 8560009910810986151962) (lf 13355901063)) (node (lf 12953444521) (lf 17047289982) (lf 12953444521) (lf 12953444521)) (node (lf 1108003719927611542) (lf 1144030862041284692) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 111830139851395718072385586) (lf 7305649318299359805448) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101165338640520) (lf 13087522846) (lf 9445624768634053771300) (lf 101165338640520)) (node (lf 16711622825) (lf 9371657643955939688476) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 990868891822161932) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816699) (lf 7305604284502109274124) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606352326807) (lf 878307492533633076) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114341567) (lf 1026907583976079390) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 15838666860) (lf 15504007331) (lf 15504007331)) (node (lf 70927023743041) (lf 14764703758) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8412526037914533249156) (lf 86871887822876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925259) (lf 1026919678603984948) (lf 1925259) (lf 1925259)) (node (lf 1117020815994978472) (lf 1071984262649856104) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3490079) (lf 120956614574106) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7379454317793297612932) (lf 3514795) (lf 8781641055673546145818) (lf 7379454317793297612932)) (node (lf 1482805) (lf 16912449648) (lf 1482805) (lf 1482805)) (node (lf 1549304248956256280) (lf 1117018059967430756) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8389599349) (lf 8560181037701221892104) (lf 8389599349) (lf 8389599349))) (node (node (lf 102814874558611) (lf 15301959780) (lf 8560181066288524214332) (lf 102814874558611)) (node (lf 35738222026805) (lf 7084360458003596869660) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 1153057303689166860) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768237) (lf 9445453618654073847820) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 53330676293663) (lf 1116999922857476160) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953559225) (lf 9298122875837170237480) (lf 12953559225) (lf 12953559225)) (node (lf 134705812644005) (lf 990879886938439712) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304359002361) (lf 738678302235164686) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 31338833158153) (lf 136350046027806) (lf 31338833158153) (lf 31338833158153)) (node (lf 6375989263) (lf 8265096213702441074752) (lf 6375989263) (lf 6375989263)) (node (lf 68727060930667) (lf 8707493781512778776584) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309867) (lf 103365099356196) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 127556637229126) (lf 1597573)) (node (lf 15637749897) (lf 17046683692) (lf 15637749897) (lf 15637749897)) (node (lf 12470404365078758055954) (lf 1008923977697722454) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 69826572574823) (lf 108860778528776) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10109185075051814371347) (lf 3482023) (lf 8707755003485306273824) (lf 10109185075051814371347)) (node (lf 2023609) (lf 8412580072309605793816) (lf 2023609) (lf 2023609)) (node (lf 68725987057755) (lf 1112477078017802248) (lf 68725987057755) (lf 68725987057755)) (node (lf 1040503) (lf 9395355660) (lf 1040503) (lf 1040503))) (node (node (lf 103914654638235) (lf 963856091493089308) (lf 8781650092559614853200) (lf 103914654638235)) (node (lf 95509714816837451367415836) (lf 954848890426392604) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010313297) (lf 140749501890574) (lf 70925010313297) (lf 70925010313297)) (node (lf 9335178535360133824700) (lf 9445624755439914237964) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8265006124671624773784) (lf 123154631360608) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127007083520135) (lf 1144019866924613676) (lf 127007083520135) (lf 127007083520135)) (node (lf 9076843046387410583718) (lf 1044938479656304700) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 990895278289027086) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3195211) (lf 129757271130206) (lf 1105927)) (node (lf 59927477723173) (lf 126456722931776) (lf 59927477723173) (lf 59927477723173)) (node (lf 16376307922) (lf 8412679184486756958292) (lf 16376307922) (lf 16376307922)) (node (lf 70926084202601) (lf 9445426594857286320136) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14429708439) (lf 3391869) (lf 8781713116566119088160) (lf 14429708439)) (node (lf 8120705081) (lf 9298122867041077215256) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218653) (lf 806234502648332300) (lf 139103322218653) (lf 139103322218653)) (node (lf 1121531563521933496) (lf 103363488743436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18144022454287) (lf 109962438205480) (lf 8781713150650979549278) (lf 18144022454287)) (node (lf 4362592315) (lf 9372080982320913285148) (lf 4362592315) (lf 4362592315)) (node (lf 141302345375905) (lf 13959618640) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445881521099734106302) (lf 8707908114877520871436) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894341157) (lf 1135043458626453624) (lf 55528894341157) (lf 55528894341157)) (node (lf 745551) (lf 8264979113515059462196) (lf 745551) (lf 745551)) (node (lf 136904835916005) (lf 1044956066809086003) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293455) (lf 1044957166320730126) (lf 3293455) (lf 3293455)))) (node (node (node (lf 145137145552902) (lf 3490139) (lf 8191093043734633545754) (lf 145137145552902)) (node (lf 1573038) (lf 123159664394326) (lf 1573038) (lf 1573038)) (node (lf 8120885333) (lf 1117010363386036310) (lf 8120885333) (lf 8120885333)) (node (lf 2007251) (lf 8560027915313891016712) (lf 2007251) (lf 2007251))) (node (node (lf 32437673631771) (lf 12080734260) (lf 8707800041680603316260) (lf 32437673631771)) (node (lf 4094124059) (lf 8486258964412544385052) (lf 4094124059) (lf 4094124059)) (node (lf 69825364418639) (lf 1112511163147206668) (lf 69825364418639) (lf 69825364418639)) (node (lf 2072701) (lf 8559982881516640485388) (lf 2072701) (lf 2072701))) (node (node (lf 855771900802187414) (lf 109963646165050) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819226783) (lf 109962437427240) (lf 12819226783) (lf 12819226783)) (node (lf 59930162520101) (lf 17181335680) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926889525345) (lf 15972810766) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 6912548903) (lf 105563585773596) (lf 6912548903) (lf 6912548903)) (node (lf 14027432077) (lf 864793390553235514) (lf 14027432077) (lf 14027432077)) (node (lf 893035) (lf 1153057310265835630) (lf 893035) (lf 893035)) (node (lf 3326241) (lf 130852219371546) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1269899) (lf 3408231) (lf 9445732849527552720922) (lf 1269899)) (node (lf 134702859460773) (lf 139654889193596) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869851) (lf 1135043453861691504) (lf 6241869851) (lf 6241869851)) (node (lf 8389566565) (lf 8560226073697495678984) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043618172539944263818) (lf 16644137080) (lf 8117504250012521594950) (lf 8043618172539944263818)) (node (lf 33539064504365) (lf 9297969746852769595420) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144037465621446814) (lf 2023438) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139105067180221) (lf 8117306059743079727116) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10625756950164884652056) (lf 117661167542358) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953526433) (lf 9150611973642008690728) (lf 12953526433) (lf 12953526433)) (node (lf 1099005867797004452) (lf 1044923082466983968) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304358969537) (lf 990879885126008846) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10920940896786378440712) (lf 125355600674856) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1513271053890756686) (lf 1008911877164236864) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 68727060930605) (lf 693629111150690312) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375413) (lf 122056797306916) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 120960238452816) (lf 1597575)) (node (lf 1342104577880981538) (lf 105565196386356) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14698602707) (lf 1117015866312949856) (lf 14698602707) (lf 14698602707)) (node (lf 110621361578709332567834702) (lf 127552476479496) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 945853788618670227) (lf 3473779) (lf 8191345248612301635616) (lf 945853788618670227)) (node (lf 1564839) (lf 1026930676404617240) (lf 1564839) (lf 1564839)) (node (lf 68725718556701) (lf 1112516660436992008) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089207) (lf 846753699786244108) (lf 2089207) (lf 2089207))) (node (node (lf 121508719730843) (lf 1116999920441557020) (lf 9445804936808404729936) (lf 121508719730843)) (node (lf 139101174472891) (lf 1008892085954936860) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510223393) (lf 12013797408) (lf 6510223393) (lf 6510223393)) (node (lf 115457138711704186634747966) (lf 8707800028486463782924) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1335331) (lf 1144037459983581280) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 13422690348) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454243941) (lf 1112503470458011718) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227913) (lf 999907975236206606) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543626759) (lf 3342667) (lf 130857453863016) (lf 1543626759)) (node (lf 3154436111) (lf 139650862661696) (lf 3154436111) (lf 3154436111)) (node (lf 5839151175) (lf 8412724220483030745172) (lf 5839151175) (lf 5839151175)) (node (lf 62129722695761) (lf 7674566185375712411656) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677910025) (lf 3441023) (lf 8560136017098110894116) (lf 1677910025)) (node (lf 12953526453) (lf 9298275989428408090648) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344028) (lf 891789696731340812) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8389615675) (lf 122055186694156) (lf 8389615675) (lf 8389615675))) (node (node (lf 52229017165839) (lf 1135014319756378152) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341807) (lf 1144001175226777630) (lf 4228341807) (lf 4228341807)) (node (lf 9445746397716005126304) (lf 14764925020) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105473) (lf 9445795892225754628108) (lf 2105473) (lf 2105473))) (node (node (lf 125905424130211) (lf 13423018008) (lf 125905424130211) (lf 125905424130211)) (node (lf 1679555) (lf 864790092018352180) (lf 1679555) (lf 1679555)) (node (lf 128108608430249) (lf 1044957166320730163) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195163) (lf 1071984262045827086) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110511187370119) (lf 3277149) (lf 8560136011600552755226) (lf 110511187370119)) (node (lf 434227) (lf 139653010145376) (lf 434227) (lf 434227)) (node (lf 8120885273) (lf 1117015860944175200) (lf 8120885273) (lf 8120885273)) (node (lf 2023603) (lf 7305757404690416893960) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707987) (lf 12886040640) (lf 8781641061171104284708) (lf 50031738707987)) (node (lf 138001394393243) (lf 837755296490553372) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424395685918) (lf 1112516660705427468) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889558125) (lf 6936696424625011425292) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 999903581619609750) (lf 1144021520219095098) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 35738222010401) (lf 954873083440300072) (lf 35738222010401) (lf 35738222010401)) (node (lf 7852630117) (lf 1062947928685772826) (lf 7852630117) (lf 7852630117)) (node (lf 70926621089857) (lf 891797393312530446) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 11745419427) (lf 123155772080156) (lf 11745419427) (lf 11745419427)) (node (lf 5436465223) (lf 109963645943866) (lf 5436465223) (lf 5436465223)) (node (lf 1007723) (lf 5903588682303826657288) (lf 1007723) (lf 1007723)) (node (lf 3309861) (lf 108862389141536) (lf 3309861) (lf 3309861)))) (node (node (node (lf 147337511141389) (lf 3178861) (lf 8117306070738196004896) (lf 147337511141389)) (node (lf 1098979476296319140) (lf 9150287705672744402968) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967087323) (lf 630578718045208584) (lf 14967087323) (lf 14967087323)) (node (lf 7852564533) (lf 8560280116893024223240) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888236557) (lf 702645114081869848) (lf 8560280150977884684358) (lf 18143888236557)) (node (lf 68723570860077) (lf 9297996768450533867548) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051153) (lf 103366105989134) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719037) (lf 8781388846397831544844) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88521357631641) (lf 13423370352) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630403) (lf 1144006672785473576) (lf 1630403) (lf 1630403)) (node (lf 61029942616135) (lf 1153057305031344160) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224555201) (lf 1071944679626637326) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 128104447402149) (lf 138549740404776) (lf 128104447402149) (lf 128104447402149)) (node (lf 1513271053890756686) (lf 1116998268758130752) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13429788193594314407980) (lf 891787497707782152) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359031) (lf 140748495257636) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286727) (lf 3506491) (lf 127555966140476) (lf 286727)) (node (lf 11342749833) (lf 14227767340) (lf 11342749833) (lf 11342749833)) (node (lf 14027423944) (lf 1008922878186094676) (lf 14027423944) (lf 14027423944)) (node (lf 1135037413930598604) (lf 1062924286097997832) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112160656171146) (lf 3162479) (lf 9445471644047699640352) (lf 112160656171146)) (node (lf 516135) (lf 8412471985918548705304) (lf 516135) (lf 516135)) (node (lf 16846151899) (lf 135798812950536) (lf 16846151899) (lf 16846151899)) (node (lf 16980549861) (lf 8781650052977196253192) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384569883) (lf 1008889888743620632) (lf 9445777909713082318918) (lf 51131384569883)) (node (lf 68723839311917) (lf 954873082634993692) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510338081) (lf 114361222430734) (lf 6510338081) (lf 6510338081)) (node (lf 139104664527037) (lf 8781496932788888633356) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123708011454623) (lf 1026937276360065108) (lf 123708011454623) (lf 123708011454623)) (node (lf 2654308) (lf 864793387331960876) (lf 2654308) (lf 2654308)) (node (lf 131407277777095) (lf 1062939679261089828) (lf 131407277777095) (lf 131407277777095)) (node (lf 1157563659344150720) (lf 990882084149297166) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1597587) (lf 3162439) (lf 140751448047696) (lf 1597587)) (node (lf 4094009381) (lf 105565599039546) (lf 4094009381) (lf 4094009381)) (node (lf 696403) (lf 126457259884646) (lf 696403) (lf 696403)) (node (lf 131407344877742) (lf 7305604282303086018568) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10268893331) (lf 3408249) (lf 8560289137286418513952) (lf 10268893331)) (node (lf 2023575) (lf 954846691403137048) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441811996) (lf 135799081385996) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 113643749955258445950943288) (lf 1044912086343335948) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 846764701413228684) (lf 864777999202385950) (lf 8707908158857985982556) (lf 846764701413228684)) (node (lf 139100905971869) (lf 9150611967044938924060) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025212065) (lf 12616958003) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358887647) (lf 8707854071681992327180) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15235080355) (lf 126456924340326) (lf 15235080355) (lf 15235080355)) (node (lf 128106595147913) (lf 1026943867054456876) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500754985) (lf 1071965574978715718) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260685) (lf 1044949469739221006) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134560903) (lf 3293521) (lf 6936696432321592819738) (lf 10134560903)) (node (lf 16040452263) (lf 1638512) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 1035944470044786772) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007733) (lf 8781370829800298774536) (lf 1007733) (lf 1007733))) (node (node (lf 101715631349897) (lf 10470121500) (lf 8191246171619522560036) (lf 101715631349897)) (node (lf 12953526425) (lf 7895918118056491204636) (lf 12953526425) (lf 12953526425)) (node (lf 53332690034775) (lf 1112503466565697548) (lf 53332690034775) (lf 53332690034775)) (node (lf 16980598971) (lf 5903651734897633214476) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357615255) (lf 1035923581135798318) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575611) (lf 1026930676807270430) (lf 12953575611) (lf 12953575611)) (node (lf 7181492323) (lf 16577790056) (lf 7181492323) (lf 7181492323)) (node (lf 70927023808609) (lf 12616957966) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 810740302977712260) (lf 136349643374616) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1925315) (lf 1035937877538422836) (lf 1925315) (lf 1925315)) (node (lf 1117020816129425576) (lf 1153043562411065438) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3473693) (lf 103364428267546) (lf 3473693) (lf 3473693)))) (node (node (node (lf 756688309476966532) (lf 3277151) (lf 9445669799132769419290) (lf 756688309476966532)) (node (lf 1532083) (lf 15435956326) (lf 1532083) (lf 1532083)) (node (lf 1549304248956272724) (lf 9372081019704308629600) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1859763) (lf 7674737322161552801800) (lf 1859763) (lf 1859763))) (node (node (lf 10404369013426501148690) (lf 14362894422) (lf 9445804912619148918820) (lf 10404369013426501148690)) (node (lf 1126003273486450842) (lf 1134992876326191132) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025162911) (lf 1071955127001006092) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727329366077) (lf 8560009903114404757516) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 53328528793629) (lf 105562445316160) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691421857) (lf 1117002670025932840) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307497681061) (lf 936847139521822752) (lf 130307497681061) (lf 130307497681061)) (node (lf 116061638510497148122693696) (lf 1062934181702746126) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 8486285992611741450374) (lf 102265185058846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731143) (lf 109964048597056) (lf 7449731143) (lf 7449731143)) (node (lf 16846282987) (lf 8117197971152999383048) (lf 16846282987) (lf 16846282987)) (node (lf 3162411) (lf 129753110380576) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 114362497499206) (lf 1138821)) (node (lf 128104447385737) (lf 917548) (lf 128104447385737) (lf 128104447385737)) (node (lf 6107603027) (lf 1117009269243183188) (lf 6107603027) (lf 6107603027)) (node (lf 138554371768524) (lf 87970057289736) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 1216014783430647814) (lf 3342703) (lf 8560136014899087638560) (lf 1216014783430647814)) (node (lf 1564857) (lf 1008889885857513496) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 16577003528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547829) (lf 8781713103371979554824) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569869) (lf 864776899690758172) (lf 9445723872015111913552) (lf 51131384569869)) (node (lf 68723570810909) (lf 1135017067730141212) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321745) (lf 127555362160654) (lf 6510321745) (lf 6510321745)) (node (lf 9445872513900345131196) (lf 8560181039900245147660) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 123708011454617) (lf 1135023663659057236) (lf 123708011454617) (lf 123708011454617)) (node (lf 1468220762757849094) (lf 105560632983596) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 131407143297191) (lf 1153019921904435236) (lf 131407143297191) (lf 131407143297191)) (node (lf 3252619) (lf 1071946878649925646) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 130856648556636) (lf 11074084997)) (node (lf 7315365933) (lf 138550948364346) (lf 7315365933) (lf 7315365933)) (node (lf 134155184283858) (lf 139651399532656) (lf 134155184283858) (lf 134155184283858)) (node (lf 62129856946281) (lf 8559982879317617229832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546515) (lf 3539321) (lf 8707908125872637149216) (lf 10671546515)) (node (lf 3825639465) (lf 8265105198911463276568) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218709) (lf 806232303625043980) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315284712) (lf 84671790792716) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 990895282651873420) (lf 107213658357800) (lf 9445804943405474496604) (lf 990895282651873420)) (node (lf 1135011022429913244) (lf 1134992876326748188) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 141302345474257) (lf 13288529990) (lf 141302345474257) (lf 141302345474257)) (node (lf 140204578824383) (lf 8707863078881247084556) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 29140078370853) (lf 136352529055856) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044949476249747592) (lf 109962840637486) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66528037642281) (lf 1062963873282097232) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211535) (lf 1062970465587003406) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13356032135) (lf 3227993) (lf 6936714446720102334490) (lf 13356032135)) (node (lf 12886327464) (lf 123159530176596) (lf 12886327464) (lf 12886327464)) (node (lf 1108007568553853078) (lf 9298276022413756923988) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023669) (lf 7674584199774221926408) (lf 2023669) (lf 2023669))) (node (node (lf 828750302635278472) (lf 13087604776) (lf 8117504231320823922724) (lf 828750302635278472)) (node (lf 16711622809) (lf 900812294920142876) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 1112510063635562508) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846250171) (lf 7674539165976971395084) (lf 16846250171) (lf 16846250171))) (node (node (lf 122608365609119) (lf 1026927929504596020) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325103) (lf 1116979577060458526) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 16577822828) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023611969) (lf 14898937870) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1026919682161262724) (lf 10469343260) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1053962173263921290) (lf 1135006070466281524) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 1925227) (lf 1112519965414375528) (lf 1925227) (lf 1925227)) (node (lf 3178785) (lf 122056126218266) (lf 3178785) (lf 3178785)))) (node (node (node (lf 900812294652502150) (lf 3391845) (lf 9445723842328297963546) (lf 900812294652502150)) (node (lf 93091568025198314593337380) (lf 17046683760) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 1135032458745348196) (lf 1794139) (lf 1794139)) (node (lf 8121131109) (lf 9445624753240890982408) (lf 8121131109) (lf 8121131109))) (node (node (lf 102815008776339) (lf 15302418532) (lf 8560280145480326545468) (lf 102815008776339)) (node (lf 35738222026797) (lf 900818891990007836) (lf 35738222026797) (lf 35738222026797)) (node (lf 1144037465621479638) (lf 417806) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224768221) (lf 6936714439023520940044) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 35736342732825) (lf 1135014321366990912) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559201) (lf 1008898683024703528) (lf 12953559201) (lf 12953559201)) (node (lf 134706081079461) (lf 999897534305124384) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002337) (lf 846764694902669326) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 57727112224777) (lf 11274649640) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731087) (lf 954868681635692608) (lf 7449731087) (lf 7449731087)) (node (lf 68726792478821) (lf 8781280757807751200776) (lf 68726792478821) (lf 68726792478821)) (node (lf 3326251) (lf 108862657576996) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 129755660517446) (lf 1138823)) (node (lf 128105521160329) (lf 13423198254) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430150867) (lf 1026943873765376096) (lf 14430150867) (lf 14430150867)) (node (lf 62129856897071) (lf 114358336749576) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403111059) (lf 3359091) (lf 9445624766435030515744) (lf 10403111059)) (node (lf 1564851) (lf 864774698855563288) (lf 1564851) (lf 1564851)) (node (lf 68725718605909) (lf 846775145363636232) (lf 68725718605909) (lf 68725718605909)) (node (lf 974951) (lf 693631310173945868) (lf 974951) (lf 974951))) (node (node (lf 121506840682651) (lf 1008892087766876188) (lf 9445732879214366670928) (lf 121506840682651)) (node (lf 95509714830349899516968988) (lf 9150539909450900865052) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332555735073) (lf 10335182874) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872510601273245884) (lf 8117504218126684389388) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1008911880453079196) (lf 123158389456992) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127008023044231) (lf 116561655005228) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 936857579513495603) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3383707) (lf 1044938474622779406) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3244363) (lf 130856782774366) (lf 1006706695)) (node (lf 59926403915789) (lf 12885819456) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184283858) (lf 963886876006727764) (lf 134155184283858) (lf 134155184283858)) (node (lf 62129856913489) (lf 6051252706886319079432) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429642887) (lf 3416479) (lf 9445804910420125663264) (lf 14429642887)) (node (lf 3825541145) (lf 9371909843336049639448) (lf 3825541145) (lf 3825541145)) (node (lf 139103053717661) (lf 738667312688955404) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315186360) (lf 108861046964236) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 52229017165851) (lf 1026927928699289640) (lf 9445804944504986124382) (lf 52229017165851)) (node (lf 4362592303) (lf 837756396002181150) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 16577593424) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099733975230) (lf 8781695091172493295628) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10773348923201055662114) (lf 1144050654123114616) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 876623) (lf 837768494254080052) (lf 876623) (lf 876623)) (node (lf 128108608659657) (lf 1044956071842349148) (lf 128108608659657) (lf 128108608659657)) (node (lf 3326223) (lf 1071978764487606286) (lf 3326223) (lf 3326223)))) (node (node (node (lf 145138219294726) (lf 3178845) (lf 8707601877799440515098) (lf 145138219294726)) (node (lf 12886327464) (lf 15033303136) (lf 12886327464) (lf 12886327464)) (node (lf 5839167513) (lf 1026943867859796064) (lf 5839167513) (lf 5839167513)) (node (lf 2007219) (lf 8707601867903835865096) (lf 2007219) (lf 2007219))) (node (node (lf 32437673615379) (lf 13087703092) (lf 8781587017975575740452) (lf 32437673615379)) (node (lf 94905178124558541550665754) (lf 756690506821730332) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 1044912086343639052) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889607277) (lf 8707556834106585333772) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 999887088878043286) (lf 102263910432826) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 17114325167) (lf 1035920280117411880) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 806234503587856410) (lf 7315726437) (lf 7315726437)) (node (lf 70926889525313) (lf 17180917774) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 6912598055) (lf 13423050780) (lf 6912598055) (lf 6912598055)) (node (lf 15906611405) (lf 9298023806540972556346) (lf 15906611405) (lf 15906611405)) (node (lf 7449960547) (lf 630578715562180616) (lf 7449960547) (lf 7449960547)) (node (lf 3178789) (lf 140747824168986) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155085) (lf 3424615) (lf 6936714450018637217824) (lf 1155085)) (node (lf 846777897163571364) (lf 5829873772398985314328) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8255168603) (lf 1144050653250650224) (lf 8255168603) (lf 8255168603)) (node (lf 8389566549) (lf 8781587002582412951560) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043618171440365453450) (lf 16644595832) (lf 8191291226307494019142) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 7084387479601361141788) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144036915530088606) (lf 98416625664014) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139105067049149) (lf 8191093036038052151308) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10625756967207516225564) (lf 123158725681248) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17248559289) (lf 1035920280788975656) (lf 17248559289) (lf 17248559289)) (node (lf 1099008066820260004) (lf 1153009474127421472) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304358772929) (lf 999887084514967566) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10920940896786378424328) (lf 126455112319016) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 184724396580942) (lf 9150593972437638709312) (lf 184724396580942) (lf 184724396580942)) (node (lf 68726792429613) (lf 720650709317566472) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391797) (lf 127554355527716) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 122059750096976) (lf 1204363)) (node (lf 1342130966160048162) (lf 13423247412) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14430134419) (lf 1135030264822464608) (lf 14430134419) (lf 14430134419)) (node (lf 110620845065368920025317422) (lf 129751499767816) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 3506547) (lf 8560280130087163756576) (lf 1237015)) (node (lf 1564823) (lf 109961364242456) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861204) (lf 1071955126732570632) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023655) (lf 891789696731037708) (lf 2023655) (lf 2023655))) (node (node (lf 103914654638221) (lf 1135014318951071772) (lf 8560289170271767347292) (lf 103914654638221)) (node (lf 139100906021045) (lf 9150593952646429409308) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838113) (lf 10738393120) (lf 8657838113) (lf 8657838113)) (node (lf 115457138711704186634616894) (lf 8781587004781436207116) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 303139) (lf 1035953271707844708) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 136352864600108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 990900781685899334) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326217) (lf 1044943972181000206) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3178833) (lf 140753058660456) (lf 2617368583)) (node (lf 4228243471) (lf 14228717652) (lf 4228243471) (lf 4228243471)) (node (lf 6376054855) (lf 1008922872280514644) (lf 6376054855) (lf 6376054855)) (node (lf 70926084186193) (lf 8117288043145546956808) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 31338296188937) (lf 3473791) (lf 8707709969688055742500) (lf 31338296188937)) (node (lf 12416622761) (lf 9372062965723380514840) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811278492) (lf 891811141905858572) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523833435) (lf 127552744914956) (lf 8523833435) (lf 8523833435))) (node (node (lf 52228882915343) (lf 107214463729708) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 6862999530218191224862) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564843680) (lf 14899634270) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70927023841401) (lf 9445804899425009385484) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125906229436579) (lf 116558433779736) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794253) (lf 9298023803242437673012) (lf 1794253) (lf 1794253)) (node (lf 136904835899593) (lf 1044957167327445086) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244315) (lf 1153049056546455566) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110512261111943) (lf 3342685) (lf 8191246166121964421146) (lf 110512261111943)) (node (lf 483379) (lf 126459138850916) (lf 483379) (lf 483379)) (node (lf 8120967253) (lf 1135030259722092640) (lf 8120967253) (lf 8120967253)) (node (lf 2056419) (lf 8117414143935113560072) (lf 2056419) (lf 2056419))) (node (node (lf 10404224882845128286226) (lf 13087801408) (lf 9445723847825856102436) (lf 10404224882845128286226)) (node (lf 138001528610971) (lf 864776894657429532) (lf 138001528610971) (lf 138001528610971)) (node (lf 105785658223678075989245982) (lf 1062926485121556492) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 70926889492573) (lf 7305631306099873546252) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 999903581552459926) (lf 109964250579008) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 70922862567457) (lf 1008916278968844328) (lf 70922862567457) (lf 70922862567457)) (node (lf 7315693605) (lf 1071955127940530202) (lf 7315693605) (lf 7315693605)) (node (lf 70926620958785) (lf 936833390257324046) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15503515811) (lf 10469900316) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 9298167921729048674362) (lf 6376005711) (lf 6376005711)) (node (lf 16040960235) (lf 6051162634893771505672) (lf 16040960235) (lf 16040960235)) (node (lf 3375401) (lf 114359947362336) (lf 3375401) (lf 3375401)))) (node (node (node (lf 147337511141389) (lf 3195245) (lf 8191093047033168429088) (lf 147337511141389)) (node (lf 1098981675319574692) (lf 711652306961285144) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14832853203) (lf 806221308240166920) (lf 14832853203) (lf 14832853203)) (node (lf 16980582645) (lf 8707854069482969071624) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477275) (lf 711652313336627224) (lf 8707854103567829532742) (lf 33537319477275)) (node (lf 35738221977645) (lf 900825489059872796) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329693) (lf 108856349188110) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224653533) (lf 9445471633052583362572) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 106113677910173) (lf 136352864755832) (lf 106113677910173) (lf 106113677910173)) (node (lf 1728707) (lf 837768490630152236) (lf 1728707) (lf 1728707)) (node (lf 61029808365639) (lf 846775147242684452) (lf 61029808365639) (lf 61029808365639)) (node (lf 141303956119745) (lf 1153009474127265806) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11342766217) (lf 12080021548) (lf 11342766217) (lf 11342766217)) (node (lf 184725470445649) (lf 1135012667536048192) (lf 184725470445649) (lf 184725470445649)) (node (lf 13429788191944845590572) (lf 936823494652575752) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3408183) (lf 108864268189756) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286739) (lf 3195197) (lf 129754989428796) (lf 286739)) (node (lf 15637749925) (lf 15033172012) (lf 15637749925) (lf 15637749925)) (node (lf 15034097868) (lf 1026937276695609428) (lf 15034097868) (lf 15034097868)) (node (lf 138554371817700) (lf 1071931485486956552) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 918820095354028164) (lf 3211631) (lf 7305757417884556427296) (lf 918820095354028164)) (node (lf 974887) (lf 837753097467297816) (lf 974887) (lf 974887)) (node (lf 14967070875) (lf 9127223304) (lf 14967070875) (lf 14967070875)) (node (lf 16980549845) (lf 9445732839631948070920) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537319477261) (lf 107212585173016) (lf 8191345275000580702288) (lf 33537319477261)) (node (lf 68723839311901) (lf 1008916278163537948) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010329681) (lf 114357195898894) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664395965) (lf 7674737324360576057356) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 106113677893785) (lf 116557561593940) (lf 106113677893785) (lf 106113677893785)) (node (lf 21744091220) (lf 109963645501484) (lf 21744091220) (lf 21744091220)) (node (lf 131407277777063) (lf 1062947929356861476) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162371) (lf 999889283538255886) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3211591) (lf 122060555403356) (lf 1597603)) (node (lf 3020201997) (lf 13423296570) (lf 3020201997) (lf 3020201997)) (node (lf 6241820755) (lf 1117019164847833190) (lf 6241820755) (lf 6241820755)) (node (lf 139654017663150) (lf 7674539163777948139528) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10671562903) (lf 3424633) (lf 8707863089876363362336) (lf 10671562903)) (node (lf 9076653869361316282518) (lf 9150539907251877609496) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218715) (lf 12013633548) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956283625) (lf 1062926485121253388) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990879889489084556) (lf 109961767116830) (lf 8781695135152958406748) (lf 990879889489084556)) (node (lf 864795044787683484) (lf 1035913683719208988) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 141302345490641) (lf 12617932860) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358887615) (lf 8781641047976964751372) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1017911383462019235) (lf 1117019164512288870) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 128107132035209) (lf 138546787516460) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642341) (lf 1112510068198965328) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293453) (lf 1153035862406725646) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3342673) (lf 7674566195271317061658) (lf 11208302727)) (node (lf 16040583343) (lf 16644636792) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951430) (lf 1117009263874408532) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974947) (lf 9445453616455050592264) (lf 974947) (lf 974947))) (node (node (lf 87971199107208) (lf 13087506460) (lf 8560181053094384680996) (lf 87971199107208)) (node (lf 16711688377) (lf 8264852999531353325596) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701915) (lf 990868890009886732) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114816747) (lf 6051225687487578062860) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014166282395) (lf 1035935128356700206) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575599) (lf 8412679154799943008286) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 15838576691) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808577) (lf 13288128526) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1026919682362613922) (lf 138548666662936) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1925339) (lf 109963243290676) (lf 1925339) (lf 1925339)) (node (lf 1049465172316979368) (lf 1062977067421630568) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359007) (lf 108861986488346) (lf 3359007) (lf 3359007)))) (node (node (node (lf 900803497552822404) (lf 3318163) (lf 8191345245313766752282) (lf 900803497552822404)) (node (lf 1466531) (lf 136354877866086) (lf 1466531) (lf 1466531)) (node (lf 1549291054145634328) (lf 1035953266137808996) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1728691) (lf 8117459179931387346952) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 15033524320) (lf 8117459208518689669180) (lf 102815008792731)) (node (lf 1126004372998078618) (lf 900815593455075356) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862815) (lf 1071933685114978316) (lf 140202833862815) (lf 140202833862815)) (node (lf 68726792364093) (lf 8707583855704349605900) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 35736342749209) (lf 107215269527616) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575585) (lf 8412670153098246389800) (lf 12953575585) (lf 12953575585)) (node (lf 134706081112293) (lf 936836691409895456) (lf 134706081112293) (lf 134706081112293)) (node (lf 116061638510494949099438144) (lf 1071941381091704846) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 1384489) (lf 123155906297886) (lf 1384489) (lf 1384489)) (node (lf 5302181903) (lf 1117002671636545600) (lf 5302181903) (lf 5302181903)) (node (lf 1941613) (lf 8190984947447971807240) (lf 1941613) (lf 1941613)) (node (lf 3195179) (lf 130852622024736) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 120959567364166) (lf 1204357)) (node (lf 12416524425) (lf 16643981356) (lf 12416524425) (lf 12416524425)) (node (lf 6107619411) (lf 1135023667752697940) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 90169080578056) (lf 1957999) (lf 1957999))) (node (node (lf 1216014783430770703) (lf 3441009) (lf 8781496943784004911136) (lf 1216014783430770703)) (node (lf 1515687) (lf 8264979098121896673304) (lf 1515687) (lf 1515687)) (node (lf 1810525) (lf 720650710592782344) (lf 1810525) (lf 1810525)) (node (lf 16443416757) (lf 9445795890026731372552) (lf 16443416757) (lf 16443416757))) (node (node (lf 10478164998020239958028) (lf 109961632899100) (lf 8560289163674697580624) (lf 10478164998020239958028)) (node (lf 68723570745373) (lf 8265096193911231774748) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838173) (lf 129754385448974) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513900345000124) (lf 8707754992490189996044) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 864779649745649816) (lf 1135023667417153620) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1468229558850871302) (lf 1116998268757737516) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 9076870068535266394310) (lf 891816085010481203) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 1153011673150554126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 140752253354076) (lf 11074117765)) (node (lf 7315234829) (lf 13423345728) (lf 7315234829) (lf 7315234829)) (node (lf 14765695186) (lf 1144050658216755320) (lf 14765695186) (lf 14765695186)) (node (lf 70926084202605) (lf 8707556831907562078216) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14429642899) (lf 3187075) (lf 8781695102167609573408) (lf 14429642899)) (node (lf 8120639541) (lf 963853890657894424) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928797) (lf 720652914179440652) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445854497302812360888) (lf 87970325725196) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990895282853224588) (lf 878300894658461736) (lf 8781695136252470034526) (lf 990895282853224588)) (node (lf 1135012671898681500) (lf 1144000075715706908) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 123709890896033) (lf 13959299123) (lf 123709890896033) (lf 123709890896033)) (node (lf 140203773386943) (lf 8781650055176219508748) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528357437477) (lf 138551552344176) (lf 55528357437477) (lf 55528357437477)) (node (lf 127556839325832) (lf 1135017068938100782) (lf 127556839325832) (lf 127556839325832)) (node (lf 13282196226605860044900) (lf 1071971072536854608) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244303) (lf 1071977664975962126) (lf 3244303) (lf 3244303)))) (node (node (node (lf 891803995751907463) (lf 3277145) (lf 7674584209669826576410) (lf 891803995751907463)) (node (lf 12886327464) (lf 125358553464916) (lf 12886327464) (lf 12886327464)) (node (lf 9076798001593970114710) (lf 9372081013107238862932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 8117306057544056471560) (lf 2056437) (lf 2056437))) (node (node (lf 101165808427144) (lf 1597484) (lf 8191291207615796346916) (lf 101165808427144)) (node (lf 1531963) (lf 8264898035527627112476) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 999897532962947084) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846119099) (lf 8117261023746805940236) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606218076311) (lf 107214464221236) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 1144001175227334686) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 15972810803) (lf 1876069) (lf 1876069)) (node (lf 70926889590897) (lf 15570108430) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1026919682362613892) (lf 98966515908636) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14832771277) (lf 1144013269855240244) (lf 14832771277) (lf 14832771277)) (node (lf 7449976939) (lf 1071986465699643500) (lf 7449976939) (lf 7449976939)) (node (lf 3211553) (lf 127553684439066) (lf 3211553) (lf 3211553)))) (node (node (node (lf 900812294652502148) (lf 3457381) (lf 8560289133987883630618) (lf 900812294652502148)) (node (lf 11363716799950966136882) (lf 138555109113976) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376104027) (lf 1117019159479058534) (lf 6376104027) (lf 6376104027)) (node (lf 8121131093) (lf 8117504215927661133832) (lf 8121131093) (lf 8121131093))) (node (node (lf 6862900449933387776138) (lf 15436636262) (lf 8781641074365243818044) (lf 6862900449933387776138)) (node (lf 35738222026781) (lf 8264952078723155656732) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008928926708973726) (lf 1466382) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224768189) (lf 7305649320498383061004) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 53328528777241) (lf 1144019867797536832) (lf 53328528777241) (lf 53328528777241)) (node (lf 17248559293) (lf 8486529186987256873000) (lf 17248559293) (lf 17248559293)) (node (lf 1099008067021611234) (lf 1044923081459916832) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304359002305) (lf 891800691847462926) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10920940896786378440740) (lf 13423149096) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1712209) (lf 9298113881832055013440) (lf 1712209) (lf 1712209)) (node (lf 68727060930661) (lf 9445363544462503018504) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440943) (lf 114360215797796) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 130855172161606) (lf 1204359)) (node (lf 8560118005452542083208) (lf 11677859886) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14698586323) (lf 1035951073020133472) (lf 14698586323) (lf 14698586323)) (node (lf 69826572574767) (lf 120955406614536) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 3391859) (lf 8191291205416773091360) (lf 14161207443)) (node (lf 1466535) (lf 9298023787849274884120) (lf 1466535) (lf 1466535)) (node (lf 51133398294557) (lf 990890333439754248) (lf 51133398294557) (lf 51133398294557)) (node (lf 974935) (lf 720652908340822028) (lf 974935) (lf 974935))) (node (node (lf 103914386186381) (lf 85771236016156) (lf 9445777915210640457808) (lf 103914386186381)) (node (lf 106115557187765) (lf 9298113862040845713436) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010313249) (lf 12013748250) (lf 70925010313249) (lf 70925010313249)) (node (lf 2089087) (lf 8191291194421656813580) (lf 2089087) (lf 2089087))) (node (node (lf 1008911880453079192) (lf 1117015862219309152) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1035945575462789314) (lf 123158724870188) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9076870067985174806694) (lf 936857586157355078) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178761) (lf 1071960072789655566) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3260747) (lf 140752387571806) (lf 1543577607)) (node (lf 59927477723149) (lf 136352327729216) (lf 59927477723149) (lf 59927477723149)) (node (lf 16376365269) (lf 9150548947436481200212) (lf 16376365269) (lf 16376365269)) (node (lf 70926084202577) (lf 6936696422425988169736) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7895918115861830975622) (lf 3359103) (lf 7305757420083579682852) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 9150593950447406153752) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344076) (lf 1112479277309526028) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2056315) (lf 114358605185036) (lf 2056315) (lf 2056315))) (node (node (lf 18144022421519) (lf 107213658914856) (lf 9445795942803289505896) (lf 18144022421519)) (node (lf 4362592287) (lf 109961766338590) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714698912) (lf 14764703795) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9445881518900173848766) (lf 9445777877827245113356) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10773348927599370608674) (lf 1144052856904466556) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 876635) (lf 9297996781644673400884) (lf 876635) (lf 876635)) (node (lf 128108608659625) (lf 1044956067815817308) (lf 128108608659625) (lf 128108608659625)) (node (lf 3391763) (lf 1153043558988234766) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1188972293469052934) (lf 3195229) (lf 9445471640749164757018) (lf 1188972293469052934)) (node (lf 1573032) (lf 136354475212896) (lf 1573032) (lf 1573032)) (node (lf 8120967255) (lf 9298185957018279116896) (lf 8120967255) (lf 8120967255)) (node (lf 2056439) (lf 8781388844198808289288) (lf 2056439) (lf 2056439))) (node (node (lf 50029859659795) (lf 12483387450) (lf 8191345250811324891172) (lf 50029859659795)) (node (lf 105016045559963) (lf 9150341751067296202780) (lf 105016045559963) (lf 105016045559963)) (node (lf 105784551419033653416149022) (lf 1044933529236733964) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68727732019293) (lf 9445426597056309575692) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8191210140627843104918) (lf 107214866874426) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 900818892795314216) (lf 17114325151) (lf 17114325151)) (node (lf 59930430971941) (lf 891811142845382682) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889394241) (lf 738675003700232206) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11745435815) (lf 116558702215196) (lf 11745435815) (lf 11745435815)) (node (lf 14832738445) (lf 1026930678686318650) (lf 14832738445) (lf 14832738445)) (node (lf 8255299691) (lf 76974940848136) (lf 8255299691) (lf 8255299691)) (node (lf 3195173) (lf 90170691190816) (lf 3195173) (lf 3195173)))) (node (node (node (lf 17985404941) (lf 3539303) (lf 7305649331493499338784) (lf 17985404941)) (node (lf 9002857885867424759972) (lf 7084252369413516525592) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087579) (lf 1144052852273938544) (lf 6376087579) (lf 6376087579)) (node (lf 8389566517) (lf 9445669789237164769288) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618172539877081226) (lf 16913031292) (lf 8560226107782356140102) (lf 8043618172539877081226)) (node (lf 68723570860085) (lf 900822190524940316) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 98417028366350) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 8560027917512914272268) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10625756967207516225560) (lf 126457260105830) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17248559265) (lf 9150620980841263448104) (lf 17248559265) (lf 17248559265)) (node (lf 1099008067021611172) (lf 1153019921635999776) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304224751841) (lf 1044923081459761166) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11342766245) (lf 11275206696) (lf 11342766245) (lf 11342766245)) (node (lf 184725470322766) (lf 9298167925027583557696) (lf 184725470322766) (lf 184725470322766)) (node (lf 13429788193594314408036) (lf 738665108095483912) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424565) (lf 129753378816036) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 127557308317776) (lf 1335435)) (node (lf 1342130966965370924) (lf 123157382692916) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14698569875) (lf 1035953272043389028) (lf 14698569875) (lf 14698569875)) (node (lf 110621361578709332567638062) (lf 130851011411976) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2080579607) (lf 3539315) (lf 8707854082677108604960) (lf 2080579607)) (node (lf 2023615) (lf 7896161310237346398232) (lf 2023615) (lf 2023615)) (node (lf 12839366271999406669852) (lf 1153057303420731400) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023639) (lf 936825693675831308) (lf 2023639) (lf 2023639))) (node (node (lf 121506840682637) (lf 1144000076588236828) (lf 8707863122861712195676) (lf 121506840682637)) (node (lf 106115557138589) (lf 9298167905236374257692) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010214945) (lf 11006271524) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711701987074490430) (lf 9445669791436188024844) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 319523) (lf 125357412712548) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 138551887888428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731273498665) (lf 999907980940656710) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178765) (lf 1071965570347876366) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764852231) (lf 3211601) (lf 130857722298476) (lf 4764852231)) (node (lf 7449468943) (lf 15034024032) (lf 7449468943) (lf 7449468943)) (node (lf 122609976631495) (lf 9150593983432754987092) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926084153425) (lf 8191075019440519381000) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 2214797321) (lf 3277185) (lf 8781496945983028166692) (lf 2214797321)) (node (lf 12416622745) (lf 6862900449926877265948) (lf 12416622745) (lf 12416622745)) (node (lf 9298154428528259072156) (lf 891789700019830796) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114833147) (lf 129751768203276) (lf 17114833147) (lf 17114833147))) (node (node (lf 52228882882575) (lf 125357412614188) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228243487) (lf 900822190659158046) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214430625952) (lf 15570108467) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70927023841393) (lf 10334978062) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 125906229469349) (lf 123155503644696) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925325) (lf 9371810779537410097204) (lf 1925325) (lf 1925325)) (node (lf 136904835899561) (lf 1062971569863491678) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277083) (lf 1153052355081388046) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110511187370117) (lf 3162463) (lf 8117504225823265783834) (lf 110511187370117)) (node (lf 417827) (lf 15301738596) (lf 417827) (lf 417827)) (node (lf 6510256153) (lf 1144037459111051360) (lf 6510256153) (lf 6510256153)) (node (lf 2056403) (lf 8191201120230085984264) (lf 2056403) (lf 2056403))) (node (node (lf 10404368998033204142098) (lf 1638539) (lf 8707863092075386617892) (lf 10404368998033204142098)) (node (lf 855787295844221082) (lf 109961632120860) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195735) (lf 1062947927746248716) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889492541) (lf 7674566187574735667212) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1318945) (lf 1008911878976176192) (lf 1318945) (lf 1318945)) (node (lf 11806208975238779568160) (lf 1026930677478359080) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 107598678076773038304280612) (lf 806234503990509600) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926084087873) (lf 990876586591076366) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 11745419399) (lf 136349911810076) (lf 11745419399) (lf 11745419399)) (node (lf 7449747535) (lf 1135009369001164858) (lf 7449747535) (lf 7449747535)) (node (lf 15906726115) (lf 6936606350433440595976) (lf 15906726115) (lf 15906726115)) (node (lf 3408169) (lf 120957017227296) (lf 3408169) (lf 3408169)))) (node (node (node (lf 85771370446980) (lf 3244397) (lf 8560027928508030550048) (lf 85771370446980)) (node (lf 466983) (lf 900806797093486616) (lf 466983) (lf 466983)) (node (lf 16846135515) (lf 630578722608611336) (lf 16846135515) (lf 16846135515)) (node (lf 16712114405) (lf 9445723832432693313544) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129505521691) (lf 878297595049787416) (lf 9445723866517553774662) (lf 51129505521691)) (node (lf 35738221977629) (lf 8265006121918684200988) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690051105) (lf 108863664209934) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224653501) (lf 7305757406889440149516) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 123705863954589) (lf 136352865214584) (lf 123705863954589) (lf 123705863954589)) (node (lf 1859779) (lf 864790088797028396) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118798886) (lf 891811143516471332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 1157564759124410560) (lf 846766893925957646) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 15637749927) (lf 12482723884) (lf 15637749927) (lf 15637749927)) (node (lf 123709085556937) (lf 1144019866925006912) (lf 123709085556937) (lf 123709085556937)) (node (lf 13429788193594314358828) (lf 990866690986328072) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3424567) (lf 114361826410556) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 141839281831942) (lf 3277117) (lf 130854501072956) (lf 141839281831942)) (node (lf 101716168319113) (lf 15301640236) (lf 101716168319113) (lf 101716168319113)) (node (lf 15034097864) (lf 1035944475950366804) (lf 15034097864) (lf 15034097864)) (node (lf 130307833233612) (lf 1152996279987585032) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1215997190170861574) (lf 3285391) (lf 8117414157129253093408) (lf 1215997190170861574)) (node (lf 93696104730989123072213014) (lf 109961363685400) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 12013600776) (lf 14698569883) (lf 14698569883)) (node (lf 16980549813) (lf 8707908112678497615880) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129505521677) (lf 711654512359882780) (lf 8560280156475442823248) (lf 51129505521677)) (node (lf 33538661785629) (lf 109961632677916) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332689952801) (lf 120958292295694) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104127525053) (lf 8117459182130410602508) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123705863938201) (lf 116561319690324) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630279) (lf 1135009369000722476) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1062939679999754276) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195139) (lf 1044925280483049486) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 127558113624156) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 123157785346106) (lf 7315234853) (lf 7315234853)) (node (lf 761941) (lf 136352864600176) (lf 761941) (lf 761941)) (node (lf 139654017630382) (lf 8117261021547782684680) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10268893319) (lf 3449251) (lf 8781650066171335786528) (lf 10268893319)) (node (lf 1515577) (lf 9298113859841822457880) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 16577036300) (lf 123709890977949) (lf 123709890977949)) (node (lf 136905641238713) (lf 1071933684510212108) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 990895282853224602) (lf 1008893187278503966) (lf 9445777921807710224476) (lf 990895282853224602)) (node (lf 1135012671898730676) (lf 9150620974244193681436) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 123710025113761) (lf 13288128563) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358756543) (lf 9445723834631716569100) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1351717) (lf 1135033563021803622) (lf 1351717) (lf 1351717)) (node (lf 127557309112518) (lf 139646433361964) (lf 127557309112518) (lf 127557309112518)) (node (lf 62129454227497) (lf 999913478498795600) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326221) (lf 999920069864292366) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3162451) (lf 8117288053041151606810) (lf 13355786375)) (node (lf 130854635823270) (lf 16913072252) (lf 130854635823270) (lf 130854635823270)) (node (lf 1108007568553951382) (lf 1135023662652325972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007715) (lf 6936714436824497684488) (lf 1007715) (lf 1007715))) (node (node (lf 101165808427158) (lf 10604339230) (lf 8781541981979301953572) (lf 101165808427158)) (node (lf 12416524441) (lf 9150296715071022415900) (lf 12416524441) (lf 12416524441)) (node (lf 53332690034719) (lf 990890333708189708) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114816731) (lf 6936669403027247153164) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606352326811) (lf 107214061568046) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575583) (lf 9371954882630858309662) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 15839158380) (lf 15369789603) (lf 15369789603)) (node (lf 70927023743073) (lf 13959299086) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1026913085091496068) (lf 139648178307096) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1794187) (lf 9298167918430513791028) (lf 1794187) (lf 1794187)) (node (lf 1117020816129196200) (lf 1071984266676387944) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3440927) (lf 114359544709146) (lf 3440927) (lf 3440927)))) (node (node (node (lf 900812293645844612) (lf 3342687) (lf 8560280126788628873242) (lf 900812293645844612)) (node (lf 1466515) (lf 16643981424) (lf 1466515) (lf 1466515)) (node (lf 1549304248956272664) (lf 9150621013826612281444) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 9224480056518695862450) (lf 8191246156226359771144) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120407194837147) (lf 15033983072) (lf 8191246184813662093372) (lf 120407194837147)) (node (lf 1548349) (lf 6862999529118679597084) (lf 1548349) (lf 1548349)) (node (lf 140202699612375) (lf 1153019920293822476) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672658419772) (lf 8781370831999322030092) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 53328528793625) (lf 1116998270033264704) (lf 53328528793625) (lf 53328528793625)) (node (lf 17248559295) (lf 8412679160297501147176) (lf 17248559295) (lf 17248559295)) (node (lf 130307766132901) (lf 990879885126164512) (lf 130307766132901) (lf 130307766132901)) (node (lf 116061638501487749844697152) (lf 1153006175592333326) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 22542605918217) (lf 125354929586206) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 1144024269400817728) (lf 7449862223) (lf 7449862223)) (node (lf 62129722712165) (lf 8559919828922833928200) (lf 62129722712165) (lf 62129722712165)) (node (lf 3244331) (lf 140748226822176) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 122059079008326) (lf 1335429)) (node (lf 15637881001) (lf 16912449580) (lf 15637881001) (lf 15637881001)) (node (lf 6107586579) (lf 1144030867007455316) (lf 6107586579) (lf 6107586579)) (node (lf 62129856929839) (lf 103363220307976) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9961593105864873598982) (lf 3457393) (lf 7674737335355692335136) (lf 9961593105864873598982)) (node (lf 1515671) (lf 8265006119719660945432) (lf 1515671) (lf 1515671)) (node (lf 53332555817045) (lf 720650715156185096) (lf 53332555817045) (lf 53332555817045)) (node (lf 991351) (lf 9445804897225986129928) (lf 991351) (lf 991351))) (node (node (lf 88521223397517) (lf 954848892238331932) (lf 8707863116264642429008) (lf 88521223397517)) (node (lf 95509714830349899919622172) (lf 8486457122796149047324) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510321697) (lf 130853897093134) (lf 6510321697) (lf 6510321697)) (node (lf 9445872513899808129212) (lf 8781541968785162420236) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1008894837821505688) (lf 117660831318102) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127008023060679) (lf 1135012667535654956) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394278) (lf 891816088298897468) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326211) (lf 891816085010481166) (lf 3326211) (lf 3326211)))) (node (node (node (lf 90169349832837) (lf 3162443) (lf 127558247841886) (lf 90169349832837)) (node (lf 33538124849165) (lf 123158187999296) (lf 33538124849165) (lf 33538124849165)) (node (lf 134155184283858) (lf 8265105231896812109908) (lf 134155184283858) (lf 134155184283858)) (node (lf 62129856946257) (lf 8781343808202534502408) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671546503) (lf 3219847) (lf 9445777888822361391136) (lf 10671546503)) (node (lf 4362543145) (lf 9150548914451132366872) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218701) (lf 738667308125552652) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153058410315284664) (lf 90169349013516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302559) (lf 878307491728326696) (lf 9445777922907221852254) (lf 1302559)) (node (lf 1564735) (lf 9298275991627431346204) (lf 1564735) (lf 1564735)) (node (lf 141302345474209) (lf 13960110160) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881521099734106334) (lf 9445732841830971326476) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894308389) (lf 139651063988336) (lf 55528894308389) (lf 55528894308389)) (node (lf 127557309112456) (lf 7084387492795500675124) (lf 127557309112456) (lf 127557309112456)) (node (lf 13282196226605860028456) (lf 999920075568562268) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3260687) (lf 1153042459476590606) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1122313) (lf 3440987) (lf 8117306067439661121562) (lf 1122313)) (node (lf 1425576) (lf 14227996756) (lf 1425576) (lf 1425576)) (node (lf 6510272597) (lf 9150593984532266614870) (lf 6510272597) (lf 6510272597)) (node (lf 2007267) (lf 8191093033839028895752) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 13087653934) (lf 8560226089090658467876) (lf 1269787)) (node (lf 4228358203) (lf 8412471988117571960860) (lf 4228358203) (lf 4228358203)) (node (lf 69825364451359) (lf 999876091076919308) (lf 69825364451359) (lf 69825364451359)) (node (lf 9372081034554964132026) (lf 8191048000041778364428) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122608365592731) (lf 1135014320561684532) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325179) (lf 9372080983420424912926) (lf 17114325179) (lf 17114325179)) (node (lf 7315693667) (lf 15973376110) (lf 7315693667) (lf 7315693667)) (node (lf 70926889590849) (lf 15838576654) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 3154452519) (lf 102265050841116) (lf 3154452519) (lf 3154452519)) (node (lf 15906513101) (lf 8265006138411358617658) (lf 15906513101) (lf 15906513101)) (node (lf 8255283307) (lf 1112519965682810988) (lf 8255283307) (lf 8255283307)) (node (lf 3277089) (lf 129752707727386) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155211) (lf 3359079) (lf 8781650062872800903194) (lf 1155211)) (node (lf 103916265447589) (lf 139654620758136) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255152219) (lf 1144040757645934694) (lf 8255152219) (lf 8255152219)) (node (lf 8121131061) (lf 8191291192222633558024) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043492070650799079562) (lf 1597552) (lf 8781695117560772362300) (lf 8043492070650799079562)) (node (lf 68723839311931) (lf 810733702350274588) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144037465621479582) (lf 974862) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139105067180253) (lf 7674584201973245181964) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 53330676293657) (lf 116561655914580) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197728417) (lf 1026913081534218280) (lf 141300197728417) (lf 141300197728417)) (node (lf 1062977070778040484) (lf 1044933530578911264) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304358969569) (lf 936836688792256526) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10920940888539839889416) (lf 116559507521576) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 62128917192783) (lf 9371900858127027437632) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722662957) (lf 9126920200) (lf 62129722662957) (lf 62129722662957)) (node (lf 3457327) (lf 120957285662756) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 140750776959046) (lf 1335431)) (node (lf 3959808045) (lf 102266661453876) (lf 3959808045) (lf 3959808045)) (node (lf 14295916691) (lf 123158725001312) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324271) (lf 122054918258696) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161240211) (lf 3424627) (lf 8707800039481580060704) (lf 14161240211)) (node (lf 1466519) (lf 954873082366558232) (lf 1466519) (lf 1466519)) (node (lf 53332555767837) (lf 1044933528968298504) (lf 53332555767837) (lf 53332555767837)) (node (lf 2040055) (lf 738667307118739468) (lf 2040055) (lf 2040055))) (node (node (lf 121506572230797) (lf 1116978478823964700) (lf 8781713142954398154832) (lf 121506572230797)) (node (lf 106115557187741) (lf 8265105201110486532124) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838161) (lf 10737836064) (lf 8657838161) (lf 8657838161)) (node (lf 70927023726687) (lf 8560226075896518934540) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1008911880453062808) (lf 1135030264486920288) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 963880284776317062) (lf 125357748158508) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 936857582130823238) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 990900775847247886) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 129757942218856) (lf 4764803079)) (node (lf 1433647) (lf 138551351017536) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 9298122900026426048596) (lf 1761367) (lf 1761367)) (node (lf 70926084186217) (lf 7305631303900850290696) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1253401) (lf 3383707) (lf 8117414159328276348964) (lf 1253401)) (node (lf 8120639513) (lf 9150611964845915668504) (lf 8120639513) (lf 8120639513)) (node (lf 8265136760400524181660) (lf 846775145632071692) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8523849851) (lf 120955675049996) (lf 8523849851) (lf 8523849851))) (node (node (lf 34636831121423) (lf 1116999921246863400) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523358271) (lf 1035914782559272990) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564941984) (lf 14765416540) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9408965512754617893054) (lf 8781713105571002810380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517145063587) (lf 86871619387416) (lf 99517145063587) (lf 99517145063587)) (node (lf 181426532859982) (lf 8265006135112823734324) (lf 181426532859982) (lf 181426532859982)) (node (lf 136904835915977) (lf 1153042462899437660) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162395) (lf 1062977062656868366) (lf 3162395) (lf 3162395)))) (node (node (node (lf 145138219417609) (lf 3244381) (lf 8117414153830718210074) (lf 145138219417609)) (node (lf 1466419) (lf 138553498501216) (lf 1466419) (lf 1466419)) (node (lf 6510272537) (lf 1035951067114553440) (lf 6510272537) (lf 6510272537)) (node (lf 2023651) (lf 9445471630853560107016) (lf 2023651) (lf 2023651))) (node (node (lf 50031738740763) (lf 13087752250) (lf 8707854084876131860516) (lf 50031738740763)) (node (lf 138001528627387) (lf 810733698323677212) (lf 138001528627387) (lf 138001528627387)) (node (lf 105785658228184424664121374) (lf 1044912087350706188) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68727732019261) (lf 6051252709085342334988) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 999903581619609754) (lf 1116994971498381370) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1581121) (lf 900825489865179176) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 990890334647713818) (lf 7047258149) (lf 7047258149)) (node (lf 70926621089889) (lf 846761396367736846) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 15503532199) (lf 117658213859356) (lf 15503532199) (lf 15503532199)) (node (lf 15906480269) (lf 1035937877941076026) (lf 15906480269) (lf 15906480269)) (node (lf 909419) (lf 5682227753418909384712) (lf 909419) (lf 909419)) (node (lf 3227941) (lf 103364830920736) (lf 3227941) (lf 3227941)))) (node (node (node (lf 17985536013) (lf 3309929) (lf 7674584212968361459744) (lf 17985536013)) (node (lf 1098981675520925874) (lf 8264843990133075312664) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 104576584825608357357961242) (lf 2023475) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7852564565) (lf 8191345235418162102280) (lf 7852564565) (lf 7852564565))) (node (node (lf 1286173) (lf 17047249022) (lf 9445669823322025230406) (lf 1286173)) (node (lf 33539064438813) (lf 8264979100320919928860) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338141) (lf 98417296834574) (lf 6510338141) (lf 6510338141)) (node (lf 141304224719069) (lf 8707601870102859120652) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10625756967207516209176) (lf 13422911600) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9445602264933595545760) (lf 1116985074618597416) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 1153009474127978528) (lf 1892455) (lf 1892455)) (node (lf 141304224751809) (lf 1062937480237678606) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 92919941079177) (lf 136350717116456) (lf 92919941079177) (lf 92919941079177)) (node (lf 1513271053890756686) (lf 9371954901322555981888) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13429734148749317144620) (lf 846751500762988552) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3473717) (lf 130852890460196) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597579) (lf 3293509) (lf 129756331606096) (lf 1597579)) (node (lf 1342130966965354530) (lf 126455917625396) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8043744303020015894674) (lf 125357748256868) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 140746616209416) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080563219) (lf 3252619) (lf 8781641058972081029152) (lf 2080563219)) (node (lf 1368215) (lf 8265096191712208519192) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861148) (lf 98415686041612) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2039929) (lf 990868890009583628) (lf 2039929) (lf 2039929))) (node (node (lf 121508719763613) (lf 86870747086878) (lf 8781650099156684619868) (lf 121508719763613)) (node (lf 139101174472885) (lf 9371954881531346681884) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025212113) (lf 12013830180) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358985967) (lf 8191345237617185357836) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11208532131) (lf 1117018065000661092) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035271) (lf 139651399532588) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642343) (lf 1112511167039520838) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195149) (lf 1153030364848504846) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764917767) (lf 3244369) (lf 140753327095916) (lf 4764917767)) (node (lf 61026049777679) (lf 15302459492) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609976631447) (lf 1026937270790029396) (lf 122609976631447) (lf 122609976631447)) (node (lf 13577380161132323209296) (lf 8560009900915381501960) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3825410057) (lf 3309953) (lf 7674737337554715590692) (lf 3825410057)) (node (lf 16711622837) (lf 7084261378811794538524) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976408625308) (lf 1112497969007476748) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980599019) (lf 130851279847436) (lf 16980599019) (lf 16980599019))) (node (node (lf 52231030431759) (lf 954870335063883822) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341871) (lf 9371783745845017919518) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 15570722920) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841345) (lf 10737680398) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125905424130181) (lf 125354526933016) (lf 125905424130181) (lf 125905424130181)) (node (lf 1679499) (lf 954873084245606452) (lf 1679499) (lf 1679499)) (node (lf 128108474212521) (lf 1071978769118249054) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293467) (lf 87971265249306) (lf 3293467) (lf 3293467)))) (node (node (node (lf 110512261111941) (lf 3211615) (lf 8191291202118238208026) (lf 110512261111941)) (node (lf 417811) (lf 136354743648356) (lf 417811) (lf 417811)) (node (lf 8120868889) (lf 9298276029010826690656) (lf 8120868889) (lf 8120868889)) (node (lf 2056371) (lf 8560136001704948105224) (lf 2056371) (lf 2056371))) (node (node (lf 10404369013426501156891) (lf 1638595) (lf 8781650068370359042084) (lf 10404369013426501156891)) (node (lf 1126004373065261234) (lf 1008892084880769052) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862875) (lf 1062926485860220940) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889361469) (lf 8117288045344570212364) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 18144022470681) (lf 1026927930309902400) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806492703664705601592) (lf 1035937876733116456) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307766132963) (lf 891811143248035872) (lf 130307766132963) (lf 130307766132963)) (node (lf 116061638510497148659695712) (lf 999883785980035086) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 15503581351) (lf 138548935098396) (lf 15503581351) (lf 15503581351)) (node (lf 5436465167) (lf 954873085050912832) (lf 5436465167) (lf 5436465167)) (node (lf 16846266603) (lf 7305541231908302716936) (lf 16846266603) (lf 16846266603)) (node (lf 3424553) (lf 122056528871456) (lf 3424553) (lf 3424553)))) (node (node (node (lf 918820095354028164) (lf 3260781) (lf 8707601881097975398432) (lf 918820095354028164)) (node (lf 974905) (lf 8264852997332330070040) (lf 974905) (lf 974905)) (node (lf 14832853147) (lf 1112466082901360648) (lf 14832853147) (lf 14832853147)) (node (lf 16712114389) (lf 8560289124092278980616) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537051025421) (lf 864774700667502616) (lf 8560289158177139441734) (lf 33537051025421)) (node (lf 68723839311925) (lf 864776897878818844) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338129) (lf 108859637678094) (lf 6510338129) (lf 6510338129)) (node (lf 141304224522429) (lf 8117414146134136815628) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 106113677910169) (lf 138551888470140) (lf 106113677910169) (lf 106113677910169)) (node (lf 21744091220) (lf 109963242799148) (lf 21744091220) (lf 21744091220)) (node (lf 131407277777123) (lf 936847139790258212) (lf 131407277777123) (lf 131407277777123)) (node (lf 1157564759124213952) (lf 891802890870751246) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 128104447402121) (lf 12885426220) (lf 128104447402121) (lf 128104447402121)) (node (lf 123159329734856) (lf 9298276011418640646208) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127639781) (lf 999873890375286792) (lf 139104127639781) (lf 139104127639781)) (node (lf 3522871) (lf 120958896275516) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p38553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21e2935c531080949a61e692678a5a1012932c3cd0809498e2928404900f221c403526190161e9a92fc3db201d1f3e44387ce90ab22bc42a44498d3a112292ed183093d496e23c84eea4af11e43919256a4b311e492bc52109dd495628883faa4a714741fd52518d0a1c2a927c109093d493628b83faa4971e9c405884507f5492608e807ea48f1a7434c84f2a48b0eec59bc69d0d3213aa59acb35071e2cda921c2950cc6163a920c3bd247f160c311523d823e065a91dc6a70ccd1ef644387bca4731c8c27746f98a163a7a376c6ed0df2199a91bc3bd0b06188291ac3b9077e48ce1338265004d453e8a785f8a463142c28c9098a45f142c78f522da45a444c27f850b2241444e916910b09ee444a916c5010a2e14348824085803600341eb8084a29345241cc522b80ce019416380c6a453074489b488190ca2202913c3c509d948960568446a39b1a641a791cc8e671a64399522384c20af413b42dd84c60b72910c0510f531ea44568794a43f0a3c145815aa43b148c25d521b806601dc3cf88af0f2e014241cc839076d48661f992178702485640c883ca2df01dc1f98ab58f4e202c42242dd869a0b72357c6970d5d257634b8ab4924f01dc3d080530f33227c3cc46b38d2e1aca491c8af10f5240e34b916e91ff0b2c8b748fb91f62574493890291f7248c47d88fe924705bc4915213814a031a169c25b05a54846147828b02a122d645b88b4a41f1a5c16486aca41b11d409d80dca4172084904c427070147f68fe8076a40f1eac40cc8af103148168ff8074956b170455a52038162104c224520180ee47fe1c091fd8f4e202c41051fb904e227c3d651ef90ba22b441d47f5914e1fd247dc16911f5249e0b2816f124d231e0de8324901f230c8f788c686bb075c2c842c1901e0d7213ac6830582098418f81bd04e947e607c8fd0a3ef157c33351cb8d2e0b248e549b38d2e16f435649a98d2e472a4c8c1b11a3d259e0ea824692c70d4c311475b92ce26444d4875b12c5259e4b389b30eae25724d9c7590eb626424b6c96d1365459e0f6828722ce1f6a8fac68704f147862b481c892db47844b651f38216400a4ccc34f133109b612c826ca3e31a6435e872ea3df058446c51e980e201bc8f491ef1d7203e47e551ef80e204e40998f3ca3db098418f82b90d0e09da8f5c5ab12ed47a60388f3f1fbe479e09d8fbe8fc322443f0499980e2098c36482e492db25b43ad8998a3cb2044452c8a71149478e341870c9247059c491427b84c209ea8f0c7430e8a25728efc6bd0e1547763f088911151476e13082b904ed4766037907304523b5a0abc7f31145054e0a9829b02ad475e0b891d58f3e22bc3e651d38cb61c228dec355237947467e181011ffd204e343870c8f231e4440951bd80e202c48de48938d2e1a0415f86ac8f271e4c4498648a39f15142c847f391661fca8e6c6c90e651fe63c987f9050d1f7e45387de90df22dc43751cb8cf61ab2447c891111d47260838fbea38f197c15251c58d1609e28e1c80d06b9470634c83530e661cd432f899584860a924b3c9670eba26528dfc10101f23f728dec4e902b546ee13186990d92199a8dcc26104e909e61308278a36f06b40f651b590de22dc3ed51b3845a17442fc51b18d7a1cc28d7c19f03c546b62098430a35711fc0774713828a050c079826305be1954152427384c209ca387c7130c9a1c3a8d4c2630d860b8a54ac6970cfa2aaa549c26305b92a465498a910bda2a52559c697156515d634d81db0a92163a2b7c56f0c9e15d2066c4271e910316066828f0189469e37d8783096a0b2433f86b0a34b0b1c065829f042931c6145829904292fe65fc8c710e7e31ca8d1c6890ad946863b983490e65467e161817f019521de1b9836705491e363c68876a33b01bc1eb802d0101466e8c4918d10fb21f440dc89f1035212616286b28fdb206445788488483090414387ed114e1ff21ccc3790731466634b8ab585921aca4d9c9b3132a1d2c4b34435956a0a6c39a442d885a194421a47ef8c9a1974215471d8d220cfc38e8241117622443f74ab58d32111c32e872e955f075c2c94aab85921ac2552caab154a2abc2278ab4a32f0b2c3594ab385961ac2555ca9d1556114454f4a9d88aa116c54e4aa995762acc2288aa8a32b077c2a2858ea32719f4355514d80de45328c8c8ad0fc5463e07b84bca31b154c1c1518b80ee1e2e3d0878b10360e0a8c4c5530bed461e15c8376a30b1e8c8c1c88710b146062ad8382a2ff07ac02947e98f1a1fa28bec5db079545ee1c181b522f3207c3ecc8650fb145de2408666a2eb176c30347e5915e1f928a8d1510fc945ce24283caa297452c03b5171806e014a8b7c67b0d5d45b600b800f22d708440334823915a208a8b4c2870fe2459e45b87f8a2cb0d141235163846e093a8b0c20300cd457e01e808aa2bb082c033515b879e100a8acc08b22af0ecc10d5155915a1ea28a9c0c105491ede45687b6a2a322bc3d5514f910221943d2514d87a202028a5c1b30f421f5e44f87d6a2931a6c0eb82a485c30d3c36482e0a28f06e40df8026a28b1a6430f8b7783be16525bacb7718da169c5ba4b778b3216745bb51438b32309a8a0c1d70b1d44fe2cc853f0ab944f6154825903620bec135513b8152111a0fec20f03fa0a9289cc2a905d20d7a89bc53f0af9) (ReplayFast.packedGroup 6 0x12728a9c0c322a502d622180b4a63711b498d534990424d1e9308074a68b4d0c1c0533d8aae4cf29a1c823102d4d062ab8382a67f06b41c1533d870615e440b882307194cee2b38606a673135499bc86310514cd63cf8074a667208c3ca53319036482291bc723246d4cbe016807ca65b082c031532b8e4613aa057c0ab015e009a994d15501114c9e0a280f3264b0b7c41a865d0c9a4c8e21884bca643023c8a8821aa63f066c10d531d8b060e5298dc4f709394c660238026a62f0f1491c53158f56022a989c5d10ff94c469748382a61f1e54411838aa61b4c2410d530ba5a2018a984c7eb10714c1e1ba9305840a09522b0c1a10ac14c0e1ba8194a603220c43852ff8b4e014a97ec65d08914bee1088252a5f308f410d52f7833e009a97ac37504a54bce1da849ea5e3162c8d752ef890a48e296ec0c1115922e614388b8a59311c43da52758af20e32921c38d0c3620ae444882aa41b00ac906522980660142906c20300c5469e1b292dca28710ec453513982920a9289bc03301112a7696e80628ac315842bf854a917f00cc04548bd8b0a078a45bc6c9069e0b7a459c13b241a22c60008088915f160c1cc48ad83f6083415248a7807a0e2a44fc0330f3a22768aa808a9137022c001821a91330f4c8d3471380e21c4a44bc3d9259122561ec83f491231a4c91444358d3210d238dc46115391a8e34991368afb1a4c2be468f8d1e1a8a348c6910e351c663488718910f166c8a1426b84b209aa434c331227120d613192749017229c41a4287914e0a1a3c7c80b0f1d1fae40587ea8f83202c3e047b390161eca3fec8af0ff9001e45780068fab22bc3ea447790d211da436c89110d9220e4598894812322cc048486b916622c2432c8b310d51f1645b87c490bb219445f480990ca2022428c88711792136443884c8f13227c3c4484b913e212a413c89f104d104645684108f6b22b43da4785915a1e12427c8ad1105211e456885c8c93227432448379136192241ac8970c9120ce44c864888ef214423b4831909e11da208c84708210ede41a83b6905f20cc1db47fd90620eda3fdc837076d1ed641783b6850f1ff414347878ff60a1a048c7b50121001e3c380068f1f1e3c00347898f12001a3c2c785000d48960388152a39f043c03f83bb01dd457e1f2915e91ff1a5c47f435d8d360d728d8c41b244926ce34c91b085930b244d951ab8d36473a8d0c6992341465e03891aaa32b1a5c8cb51938d2e464a424c69710912aae34b8aaaa27b1a6c8ca4aaf8d362aba078c07101e103b603880ec81e701c407940f580e203d21cec37907390e561bc83948e5f1a6439742e584c60b92171c26305c51cde34c87368e631a6439840ef80e203ba20fc37b083d020e037808280fb01bc03e46b18d2e1ac2356c6970d591aae34b86aa8e6b1a6439a409984ce026213bc26104ed164634d859096ef1a6c5bb45958d3616522c6c69b0b1919e633c913ca2831a6c8a0458f8d36163a2c9c69b0b250e6e1bc839a872f0de41cb454b86fa152a0d2c26503490206037808080ff01bc03f513b8d3a44ea222c69d0889113634e844c888f1a74223444b8d3a112a32cc65924852a562de8a94a5db108425b4863910e218a975c6a10b5d4ba640c8796a5cf160433352e5840a071a94ec71718e511f623e929ca5c71a8453352e188760edc1c58831115e2092444c86511114b7e38b861ca5bb0dc496852db84664b662ad918aa5af1e5c3d58051011202dc097818ea5a3010c96852d586ca091412952d38aee1712968c0450549492603783d524914b3e2e6861ca2cf014c02882b322cd4b3623c852309d946d68da81eca5970e0c43e85f6a4e301bc1ea811d24e11e6e405879aa59301d43d3c7a7101621141fa406d842201ae035800900d94b1e1e6852b08094b16372849ea58700dc82341cd84120a920e2c1cd001e071294ec47b0ccd084e10982a4a08b00441e54815902a041494e48159dba03fc82247bf8fd21efa3ffc287102a1ffa3dcc8af0f714b062e485c70a8a165282bc6a50f053b1e82b8ed91d8e03f477f5057a58203e40839056a583421c08090428f3f22bc3cf52bf818a2702957c3d1255d4af61bd83ca85c3098c170485990b2221c40e52bb88f212da95cd2b91e3e040c76752b981fe042c832520b80f61e9c405920aa56f1b1c399528d8dca17e23f1d28d0fc54ad60828eb8a5671e7c4578797208f02f40284ec39d86041407d81091d993b0e823810b02063b0a823cedf01fe411a517ca39145e1d0c51a52b18dba1b947d752af8a3e1012956c3d1080921ce4538872a5573ad40859018a5531dfc388867b0f014a9e29487230efd4a961618062912b225432452a381c2001410f52a18aee170a94fc017038d1f2643487c8a53b03ec765529b81f63f1a94cc55323154a5e287849ca52b02f402b5293893a4a4642a883c90f721ec457883ca497492c03b528f884e48128cfc0a5233d480e34e9202a51b22b440b52658a3e499216fc26305bd487623c921ca51721143e8c80b0fa14a261e592878bc6178433351df88f2495c8ef84eea50b109c941c50d09354a061e6852d080149fe1e8927d8a4e101291cc529247149ee39684eea4f300ac061820700d949de3918624a4eb1b0c16f527386fa199a938c02900fd20164578804a4df13ec24f526da322)) (q (ReplayFast.packedGroup 6 0xe6261ac37f240e457a552caa50e3630be617845708a630f2617cc3508ba313a38dc45f0e36116461754f18afe11f2a77d4ef29e2307c2d48c26a9e3169c2d58c20a9df2d845b185a516b953b62e683dd0f6953ae09784eca81350243d154e9884e126aa73c047072d539623683db0ff9538e23880fd252d12fe01e838c897312e41dd84bea9c30f4403f54df8a160fcaa6ec3d10805536e8c184a2a9b300a4a5b54d78242020aa6ac00d00fd453e8a7807aa9a70dac12854d18226465aa67c485028e13b2a66d15326c1532e42c84a0a9930e8420054c785a220e43f5821ca7d30f8421d93e8a98b0e0442c849ca9872ad41fb5327a64e03baa60c033297f22fc044805300a20cf404e81cf22cd52f62e8821ea97700dc1c554b98a16109c90c54b787ae0202305c7350e5e0a2c32686ae8c0b18141de860aa96b077c2c751a18d7a13848d054b3890a03c2a58c0272466076415246bf8d7e1b041e554af867e1c62a56c59b0d4552ae0048017039552a61d18047115d529e1ea811d096d52963c0877f0cf62aaaa51c6b70e315286a508b6316be166c5ae54a1a94216a42d18c1ca94330942ce8c20a93f47bc269549d87be0fd4a27808aa937176c30454998d7a1ccaa4bc3cf07fd49be236926ea84304ec23a942101114f5e3d0879f103646049eb8382a92b11e41e5549387ba18cc1fa54918e46189aa47c037291b49d4319948ba86e2252a44c107286a511aa43c5110c6a0fc2a42c41f271d520e2e586d10c11489e01680808e63489c27583550e6152060ce81d304354f5e01b8797104a0144029838d05664f5a9b2c5db26ca0f2a3eec1ed0fba1572a3fc48f070151f61e28606a27f044c23f84b690cb44fc3eec8650fb951ee2f78382a8f31a3c8f2835ea8ef14849955475a89e0fcaa39c51928da411aa38c10700e951be1ec8519258651b6a2183f2a8d704749d25469828e063a994d3290f29519e1db9465a306126aa31c6970b854e3e30586070d7e4e3a9c5c485271551863c487a0a8b7044ca2d545f8df614bc25d945d878a180aa2dc147032551663cf9459107a0fcaa2cc0370f3a1e84411879900a2115c1c5545786ea0952a2ac51328a704c4a28c3df28960fcaa27c7b3108951363da883aa89720ec8aa9136a89304c404454478a260fcaa22c83b07e1510e3cd8844a883001c0488786a84f509c1c6543f844a3fa28a5c1eb044a452aa1ec6fb096950ee41a80f4a8530f7ca145439833606caa18c3d9285e4e4ca185437904e20faa1acab500e950c601b8797104a50c2a19d291094550c61c685a122e150be44a942d956a01daa15c4710ff950a61ec8f8ea84f16748b8528986f24a22a12c8190701508e2ed8624a8431ecc41c541fa40e0e0aa0ec383103e20843ec879b0366000c029541b887613528bcd179036550662139297067321641c0424186720902a0bc1e5049d50562a28666a827156c1c254118ba21ed2a07c03d07ca0222a06c53513c9502e413882ea813460c94b48678a0604e41f4803d0876135443394078f664f129e6c0bd279950163918620a807174410d53bb81e64eec077540187aa045c03f534b90b24d2a9ffc2ad0d1d4ff611e915ea7f7175c11053f9897612dc34286bf0ccd4fde0979136a7eb0d5c12953f3847a4c829f8c43d0ccd4fbe227838aa7db04c489b53cd80664f3294bc427252d1fb60ed85490349084e1c087ed08c907fe0ff8212a7d70f9c3da53e981f211d409984d510be21843dc882701ba00041c5478b8f1601ea9f3c107251d4f9620d8448a69713f49a553e3a66a4b0a987d2c3006e0f8421d930ea7c311e425a5335a66a1e5a21fc43f083d4f7e21e841ea7bb06ec01353db826611d406e53d98bae086a93ac3e324e94f5e0e891b511214f5645b80f4a7a722dc27952b380664aca9e8c01703914f3e3fc87db03e145f61bc917ca79b04e428193c50f5f05c43e787aea7971e548aa93c4a79300ac03253c780960a929e2c3e9027202229e1c34d05bd4f0603883d30bb645cc9b2c37d26c94efe2e686130bed4ef62ed917380e245ca9ddc34d10694ee60f59170a76f08b494c53b5817a48a29d9c55327631e2c03a53af89f6126a8acc19b22b14eb6014807ea757160c2e253a987ae4e9e016807ea74b0f5c04153a38b0e0e6a9b8c68126e14cb6015932ca72f10ec9cb53a180ee286c0d589eca73f019c9cec01727114e6e1f4813b01194e6629784baa72f0f8c2bc8388a72b155c8c553938f3e01da9c8c5df271f1774333538d8c120f2c368846b09414e2e0a380eea713070c0e3856b04ed4e1e1c682370aee188a9c2c22525f14e0e4138856a7031e342d7537f88760e2a97cc5d703364be29bec47d0cce177c1e5537b8a9a0e0a9bcc7fd10bd4cf61f1933ca6ef46ac311537583ca014a9b9c5db247d4dc615f86aea6df00840e3536d857e09da9b5c38d23f6457a9b4c1eb26824ba40295367890e199a9b2c3d30c064af638086ef08fa4af433353638f3e01ea9b0c8ad00c54d7e37a8666a6bb1bec301489b8f4a1e743f4915511354d6e3ce807aa6b300dc311857707194d5e1a786c90e6d47de2b291f6a69f4d3c1c148338aba21b44195157a2ae22fa9aac7690e194d4e1f5823d117d4d462098446a69f1534303534d8d1a488a54ec02b0406093c96a82550486454c54e534b88da) (q (ReplayFast.packedGroup 6 0x62c12a561786a61cd2b0ac34b05c9584e1a58624aa5f1fbca975611803a002c9b891990391583e0a4814b26c1583645a8718ac1716dc31040e1a3221edc10e8219076a00140705609a42a0fdab03c4bd2c0b15342108384ac071bfc25d5601853e091a99ac033266a014aaffc2bb0d1606f413c55fd8a9a4ec2afdc5a7276157e61cf88aeabef1a04afb5225868e0dda8abc79d22aa1e943f4915691f7057491288faabef0afc35855f5857e1a048dc480787ca4e1a188c0ff05a201ec18888070f4557ce1e483bf0c1157c63998620abdf08dc12955ed8d1a476aaf5c6fd0c1157a6112916eabcf21ec2fc55e586962a4aaf1c7070c11578640d882eabbf239c4728026abbb1da448155db8d422952aecc67f1565575e8ca919900d557564ae919500c5506e236941aaba704849d355d18a160fda382c7050ccd572e23c95caab9f120427555cd825e542aae5c51f09dd57268aa951aaa6f0fa4a9b55c78cce4a1c1be9494ab8b144c1fb55a5806e569444a55c3857a09caae0c04700cd56fe168821eab7b10dc1ce55bb807a49d2adcc5d725914a46948849eab6f0f0c0134039807204d4044529f80124a7aadac8890c3956ce01e9275105a1ecc1f5808aab63186c445c7eb111556be1d095ad808e0e62ad5c5450b1956a63508a44ab4f0f7c01983f52b4b510c029514d80524532999c03722e24ccc93a523d86d648f2ad1c7e9043d56861ea81172759567e049814301dd567608d807cab3707dc0cf81c2ab33080c12a55978ad6158c333559589f25402ac9c23d2a3d51f61dd947ca84f20f441d883f1032208c3cc9427070556461ee862f07ed229e1f288a6ab1f146405e9548ab1b0f741fa45d58b9a1754419558b8bb60f4ca4a92b707955626a7e918cab0f159c1eb9174a70f00f48aa8823270e022a3fdc1c7038a068413886668f7b174411582d1076e1fec3de87e901c2561600294bcab07460440f87e91102156c0cd82270ba245eca5e85fb04d20b34368832aa80f450c01e9407105956061e89226aaff00dc21d9339071555f623880fd01b94b1608484fd08da4b12abdc51707e5229e4119155007a229c044956f886e53aaab1c033298206b40295481a9021a8a9b4c03326d14bb601b838c89a3558c810956f079a499c2684abb81ee4bb2268d563204255bc268901507c2499481944d19fca55ec70e80c5017a134475f8abb2072558c810956f079a489c7fb934103d620843cd8056957702f4ab1957d204113467f2957b1c3a02f406283792ac64084abe80bd2ac64084ab783cd20724edc81e8abb01f23f44038847f0796177c2684abb817a01d49d887a10f32015c2d389c089a340e4ab190212ade0f3407b8105200e1c1c30284bd09761a2421084f50a3e14ac355821320661cbc82084d10d422aeaabec39f137155eeab190212ade0f34abbc3a108054f8e08393e2aadf55bc80a83e51ea155ce1c08859093555beab7903307d23d42ab8c5670c0955be8159571207a10b4ab78ebf084e55caab7d56f2aee558c81085272af548ae02383a100ca0e5c054922aaaf73f94ab1902107a20ec403f957581ee5062ab7d03d2ac64084aba84f50a4e14947f290410db655ec75f8029005a38740628ff7017a109c2ad956f15420e7c2b7557b876255e60839347893e4d1c42d5575884e40f4abb957488030e7c2005577aac64ab481055759d7e55ce1169200aae3558c81083cf205610b4213957107420e7c81c8381103a213493e8e1d1fca031428780bd153e11a429286a1208155c6ab1915b204155be7f28e1d018a02f454b556d890a10f404b841e90af215cab5c81b06fd55a637e8604aacf0da4ab2c20104a950f623c852128790906120821eaac70f7c7a8556187ba40caaafc3d127594e8e02593a2a78f01249e3555d91661e72aadc0a509d9556631e83fa87f3145c1fc55578d42302aaaac84107e5554e1bc83caaaa300cc1ef9221a44244daaa7c0f900e955361618376aa9702a422449d793ba275422889d6aa9300cc1ef946da8da0142aa3c00927a129962d4859d14c955168c88218a78703cc9e180eeaa870f64aa0c51907e554fe28383f2aa7b4f440314a1985d62862a9dc3e5114d54e61ef83f2aa6f04ec89b5535845e01eaa99c7010dee40faa98c3d5023a020aa97c4ab2a5b1a14384552b89ca0d5439a4fb79f6e3e1c2a98f889f6f155c2ad8fb6aa530f54090807ea9ef0e642244b7b86020c1c17b8bae95b72dec1798ad705d22b6a179cb7b05da0bcc5be4b5fa9ee2d8c2cf8b5ea65300cc9948052972f2e645cb85a517352cf609d82d11679549e1ed8b8389fe0fca5bdcad916f60bf45c150578dee415aa92d525171e2e041748b86aa4b54945c182f516f9549617782ff16f5029e98880508147029c0518026aa4748541f9552187be022aa8fc3df00664884045551d823e1bfc25c551b90760fd2459c7b722aa0fa445955198f7a2102a8bc55f08f94d8e9cd93630f555456019803d1bbd544e0568026aa2316241ce550f8d1a09e277acef50ab63cc2a86c6f70d1212e2a85c033010d54261ef808caa0f0a243585505807a0f94047550389fe54061ed83f8a9ff0f7c1fa54fda42a0fd2a7dc5ed15c54ffe33793fea9f322944464b258b462c92a7bc5ab0b423092a7ac3c529e71a6c34c8620a40f00cc0294c4f8092) (ReplayFast.packedGroup 6 0x5c4627c851121515c3e2ab819b22f15c3634d839cae170e9c03353d983364f629bec3d326f95c261e98603078a12d2b83c3dd0c660fc2b82c3e329755c0e1ec9427806e509ab80c5db24ed5bfeb4c953eadfb089483e56fb844a3fb2b7cc4750f694fae23685d727d55bde01b9274adeb0804b6756f388e211b482f56f188ea04cc06f56efacaa127ab76c26104c60caab75c26704c603cab74c3dd09a14486283851d22415b9e2139200adcb081c031536789124d9ab71c3c5097554062839500adc30e04b6fd21507f55b761ed94b8adb70eeca2e56d9907a5652b6bc6a108d15b560ef89030b855b4e3438276ada3530c03a47a780ee0f743d356cf84de0712b66c68b23715b2e19396c982220b92b63c64d0cb615c2b62c39d07595b0e34e80b10549039619380e50659518e34d9462ad8316fc12a56bf8aae5a72b5ec3d30e0e047c90e484f909e20ea96fc3e725bd31be2bc86310e2e31bab5dc37104a95ae63418570ad6f1c5c53556b5ad322252b59c10b251d06d60da8ceaad630e0cabfd2152cc14cc699887e68c1f0ecc307431184520c42a10c3e92841410e8f890428dcf19c4373540787c255fa5bdc3e5280d0bce5bd82f2ad5f0f64a23545f87a6517aa43c3dd290d45ae1d2916a82af0ab40ab563187a249aab08d1932c21450e3a696308e370f948a140b5816e1c6a024c0490169024612f8090ad5b0e948b6417f868e05fab1bc5992c6d566e015959a897f0f9425f551d8a5e5472a6bc3d529ad5aae1e88082a5df051c97748918b3a2242ae9c3d52ba523fe3ba88feaa1f0af4a8745618bc215828d8c69d23610b2633e82c8ad53175c10f56a787be5a92538ca6f14721d3c53856a5ad320fd2af1c3d32bc55a8e1b58254ad4309dc0e24d13808e344ab4cd2150705568e3d285d72b455a361cf915aad170f4c108802b0ace07148ba81c7033e068430286fb2d1a005cb45568d874616549b885c2ad17095c034567b874a456a69ac5272ccd349e1d0915a9a3b11fc08984ba990b0604a68425791fe17220dad68d190a06d468e96a11a4e011c12b8d2d1a270e848b0425784ae345cb458d352d32344c9fdc83d1a471464a9c4d1387a61e7c40c80750702041407c84211a46344c63bc7072cf5095eb458d352d1a3214b508d27008e06d468e802b18ee095c12d825d2d0e34b41018a9d00ce35341d18d3d292620f43f2823d27f55a8612f825d007a1e243d687850f3a5a2c69a969907a601dc11493fd1a463534b4fc70729355a666a2822d04b6097403b87a528f31fa4a5e41b584ba09641129479036a5a642ab8d3cad330894b468c8504be097403b87a50f3a1fa43c29385007a5a646a6569d87064854a49568d84be097401987850f3a01dc3c487ad2d1634d4b46822d1a895a361e993531a9a526c38382291a455a2e12f825d2412205c3c28033190a482412f825d102e1e1401e8d2700622084930968b1a9a0fac03b968d297234b2b46c3a12d1a456c1198d44ad37050c0c65697841601aab49c8790bf5124e24985f4a813041c8f7d40928e1183e23684f90c1e185caca91ef09ad5a368b08d1cad175a2cb4696932d2d5a66a548d26ad2f349ca548d3cad27097c12e803d2d2d5a36642825f04ba00ccb4b568ba51e5a2cb469692ad2f1e14b4ac81724115a4e2cb825f04ba096469396930706205c3c28033190a0e84ad6915b147e286c2c4868b0ad95a4e2a685531a8a5a462ed968f879e181ab46c25f04ba00f41f287850f12001c40b87ad104a0e048af838d092a08dc2bb882f0b96188ab45d6831a59518612f825d28c201d24b1c9630c4158860159620ac330e9403682112c32101ab44c14506ca064ab43c3a125015a162a285b522815a0e1ef94b8ab1318e4ac456818c720fd255dc381157601d23c7c3df04be097401983f50f1e2112b3fc03700a159f61ec92ecacf711fc08c84bca5bb59ec03292dd00cd59ee02280432cf3454c456806aacef051c242811101dd59d6281843b07c21352b39c12f046e023a8b0c02b22c159c616586aeacdf0f7ca6f566d8bce1ed2b35c43729cd48ae014922a8faf1f5c3f3566987d208dc45f5667879e1012b32c4272635598e018937e894b12941e5566187b613e41f9553f87b654fab2fc69f2cb559760f2869f0b91596e21b8466acb300cc9e254fba9f62b82b2bc46d093d452e0cd8557229549ce1bd9272a79700cc9e59046acab0ec41f95653937a116452856518cfe1aaab27c8070f2959361ee862f07e9592e11b9416ac9311b41f087b489cb188c31383550bc613943995647806e4dfab22c49d07b655568c19554ac8707acad3544b87be512ca235179a2f20e0ab20c14701e158fe1ef9446ac7b0fa4044562d88da4faaaa6c639112905fe0bf954c82af58b40ab93feac770f5c03f52f786f2012c97b537f87c24dfab1cc56d07a610ca844c0a9018d410e39a91cd06920ca2763d04302764222761cec31d8d58de0e986130d451b9e18185f30dcd58d633585a9056a1a3ab19c0b102b551e63ec87a500ed19be15785ab0cde1d64a3c562780e201bcb1356318cd216ac347562f8cea09b2b16c66f04d558ae34391b8ac531ddc1628902ac4f3a5c0988ec4ac4b089c7725623803a002cb10c203038d587e33d86aaac3b1fd4136561b80e201bc6eb82d11bb9579603895e4ac33)))) (q (q (ReplayFast.packedGroup 6 0x5f0267fc22d013633ee06692009463109c7c84a1f8ad21a1c0e2409b845a026a506c033115e08dc12681e52b4e014c2f79310915f00cc1ef949d117e17bca0f47df8b0622bc2e38c4f00961aa415286bb848a1c9431344c58b92171c2a285728137026c1ba852f010f021c03b440b825e08dca8543ef825e064211fc09d067a08fc8b342cf88ba54e204dd20125b601dc3d0879906ea5e8c04d825503ca014c8b8805700623dfc45785c108be283204dd7a30c1a4804210951d2316153c2ac854d25b601dc3d087990f4a1fa43ce852f091a431c2cb8375040a4b541299463046e090c3ef86a9059e026c5218a3d0b8a179c1f7861f0b061ed49eb8a49081633ec67f8f8f0d76131407091b48fbf5f543c042cfa316153430692010842547496d80770f421e643d287e90a5e415c02785970e720ea42c185c30d52174410d821d000606740288053056607b43ed87df04ee21bc40886a3143e21a4518409b9ffa34046818d05054a174410d821d0136000c0ce82cf22cd5e8e86380770f3e20f47a3964d1ea1582ebe2881681c30b4407f80e126b5431e96390c6abdf1e7c40c8abaab9b00cc3cb87ab00a622fc96bc1e52bdd431ebf390c706ea14c4203926b077a582c391860d25b60e7c2cb879d0f4245543cc881b25ae605cbd18033040a014412980b7046e57340ca52d78f42206c9eb83e507c248247d350c78a62101c96d839f06ea094412a81e5040a17043c0878306a61af439b8405077660447bf90c72f4600cc99a83eb103203dc96b5811898245c43cb87950f3e229cc08807501ee064a043c79d0f4200cc8aa879900a601440f280b704a6065411b812f010d605e7cb8f992412109c27b846d103a21348c19665093603dc36881970f0602dc34f8468ac17582c3c05815819a0e02c09c3b9080960467c597bf1f0a3e0c0a384711ea9603e25a84bb084203dc8ff580d884e3f72c05c47f023212eac04c3cd0a560ffa9f0c3cd0a3e4f82c03c63b249953f631783dd29f95f6631787a6af535f648235705af525c12867d0cf295242fab2bc4fd2cad60161d78a42b007148c92d580187b613fc8b757ff8a320f648b757fd8b9a18ac8c4574382265d0abfdc19306330d0c18c8834aff34b6c7f657f7a316156c2a990ceafeb16a459057f388fe03d2261c6390c5e462c03b920122de15642a785e70f3a1ed4411840b08e6130c441838b071221c4020857cafe30f649eb45d5823e12e22e9c5d30ba95fbe15c82a4afdb155c8bc57eb90364d02bf4c81923015f9e1168076afcb18e48cd57e38a9a462abf0d6b50a9a071a8aec02b22b95f7e07c8fe2afbb00b4ace57db884e532c90457d98006500ab7cc3e72df15f5e90484712fad49ee291847924f55f5ebdf8816afab187c2e1575f8c5e5d7abc2c3dd2971511628597850c5e0f74a2257d388e23f2abe8c50b084e485c1f857cf846e5d8abe6c46d07b65b9698996e4af9750dc9bf41ffa2a607fc03157c987ba3a0ab72c83d2cc117ae213850b2a0620f42f594e4ac3b4c4c41e534d8eda26ca400d34d04ee1a1c25c46e18056030cb7246d58daa1b84169961d10015f1e1c1887d90fa17eabe2c8232c8d5f0e2e6962ca7b71ee49ed57c1a4124062bdfc5cd07c61ed2bdec0fd2f7711c4a0c57b986921cd2bdbc437297546d623b8836817722440e880bb23695d461159750af6b08dcbb055c78dd61bdcae354dba9b62072bd9c6cb05c55ec62c5839cade303ec16896f0af5f109c28596e0af5b20f440c8381107e1e6441d882307b25eaea5d97a988a659fabd3c81924115e961ec94b8af47482486057a1a7be199abbfc0bd2efd5e7e9049028a6031034980579d89f238f2bcdc58307395e662e685f8af2f109c70a45eb876a206442a837f0bd6126abcac7290d9d5e4e30f839caf23220c4388890af1f1c443be578d88ea1ef2bc5d7631fd95e260cf81c8af0f031c031578588e253b22fec81f110217f2bc1c55b22f15e062ad855320f95826b049180aeff109c109577d8e4614843c0575f8ab65d7abbdd1dd0d1d5de6130826503915dde1d38a42aeeb48549a05773853e0a340635771a9723c8abb7c20703ee0a92bb6d181103620fcaa1547b800651ec10d576b8a9e4c02bb4c43b09a95d9e05282a4aecb46041ec94fcaec7460440f87e92ec31744113931eaebf1734965575d907a2064badd1811d5d5d6623881030f795d5e90a9502aeab109c52557538042070aba8c6dd0bf11276238849cae9f156c475449d81fa12720fcc0a50126465a0e6c1f903995d3604980f4ae97045c23f84bca35f16148d75749910217ea26ac13308ea1352ba3c0fb0f795d1608b974388fe03c2ba0c10502e55cfe1ad8172a39304147ed51bfa37e47247e453dd83824f72b9ec1c523da09529b7c00d26dd5cee130826503955ce6b7580f3012e4e42b9bd01d14bf155c7f64a5b94b629742cf8a5eae6b461403d573388e2040424f5731820a5ca2b97c3790756237ab96c36b06595cae1dd83c50c115ca67ee810b1fad5c9e846810b213d5c9607f8e0887f30f7431a83f8a3ff47fc03d55a381fe0b44ad1807aae47089411490bcae4344ec3329152ae3f18cc31a9126ae3b13e42888e84ae370dac1ba9008ae330dc41078254ae2f109c69b57158e0e1812a16d42d07e95c4e2858fdcadc70f4c38396e32bc5) (q (ReplayFast.packedGroup 6 0xe7c5234db9a4124392699c5970dba21fc03b87612402291c1cf8b69884e403243fd1b51c2911ce934820525aa0e948ae8407080649e403580450086149c1de818b29e610b412991532382194cb8b86af181e30243a08c0a86270d5c18942a788f2229a070d4651f8d016610296a314620174043802b2f8a4ac402c820500565f14bda96a32f123ff436e80e1103e22049eb902081c35e247fe86dd07060e042a69021201634cc697862d0b9a0fac01e85f9229e21e443f8fc710462144a9d871b27de114480d87670a460d5c6dc4059af6a0814b5197891ffa00acbe292b101c2205c410882324c201ec07b80ff040a00acbe2900b1a6634bc7e3871b08fe567c80d80590a4651a2070d7b5040a5a8cbc48ffd0dba00acbe292b107060e042a682a70a46081421096a31ffa4b5423980e12b9a3f1a239c52308f23ff407b80ff09723f1c41a9640854f081401597c525aa0e0c2a6946320160e04211854f0ab25a8c7fe804f034e165c80d83e90e3610ec412879f00f603dc07f8d2d1a6234bc7e3931308fe567c239844b0f261f6c02c80632616005415380f303e620d45b440598056081496a92dd018601648a98995235d5ed68fe820500565f141c0902300ee0f7c3ce916f1046113ca9d9016a5634ac4bc48ffd236a4062bc4c63b1ca1519607f80e0a56340248da910b21fa4a1603b83df007a1e748b7920110464fba518c22d146128362938a0ca4970e7c680c527080d28c66809269249601749588a3106d65e24a3286db1e82156c8c097c7103a0ed48c19284af133e0c2ad9181103e1f643f4976125ae50e2a32c05d1ea528c67be90091f2228c42ad91810db61434be3881d076a5192958d2b12f125e662ad966caf1346d47c1524b845a492c68045fd8ab617f48c040e180f61e9440480e105a208dc9fa830eab9b044cb9e84b8a36752643124d01845a3404043821100ba00acbe291b32d463d0a10dc7e5043546ce7a98f471e8a1b7428b863b07b20fc441e8923236533fe1c0918119fd4bc628b863b07e1492e10296a325e201ec3d0881b24954f5e3169798a5e349a47a192d982163d22925c38124d20332043c22d00ba021c92597f91cf301dc1ef8e510f4245bc96d92010c761e6472b845d2451340602e84c71f02156c8c0881f0fb21fa47c08d011f025ed412744c7a18a4b647c6408780ba131c97885971cf2021c8118e1300ee290c805862d0ec14bc6263805d1e8e3d4c31d8a428ec30f949eb44c780ba0ea4263924b010f408c70982052d463ff436e808725e218b4810408780ee1e8440d97c12316153410296a31ffa1b742c185c30ba21a7c03b87a10f3248a43d2885d0f3e1e74900845d0ec2406c29180872c52295a3b0d15500660fa4ae680890f6a0d5c2678760a5e301dc3d288812365492e2638f46a29f1b7407f914ea18b18ec28b924a898f01742638e799ca218ec03b87a10f320f7c8b7920108ba48a470f4dbb903620fc1fc44c7898e47f41c080cd0a4660047a544c780ba3d4c31d851714a5026e1c78aa480bb131c04d8dbb305a08b41ba853130320e84c0b8e790aa60e0c40f881710421fa48aa926100f603dc68281970326030c02c806100ba04bc12992f1046e54147f592f9202939e6c0b9819074214c41ba8e7900c2094c11b80770f3a1e848aa881b2302457c86252f186ea094c2988e8924d648d44ca4e898d2e1a643c04e7986ea065c98180f7025e01ec3ce87a122aa206c8c0940f218939461ef942c9b93454c0cb4dbb813636ec6e4822d2fee0f7cac492db1fe537261168dbb1e8e179404d8fb70706207c3f487d9305e60947c34dbbb02e131a6dcc2030056044c0cb96890186454c4009788847f0fac019879d0f4245543cc8089011608fc0284d059a0a065a6dac24325e1131e04d84c7305a4edc6da440b881609326dac22d2dce36d24cad2d5132936d61ba901d0a62021c9638e789b634b6c7c04d05814a064a506c149080a06541dd80a909d9131e04d8375305a0f7cac48d05098e08cc5068e50898f60b404d84c707be562496d8db0898f4b6c2634d05b05a026c6828db5046a0f7cac48375141a3a2472f85cd0c5e53fc41e879f10321ff403a8381092a1084a8e8e789b6b026cc168d05034e0f7cac48db180ee1e843cc879d22aa0f7cbec8d4d1d123724a604d05845a069c263cdb100ee1e748c5879f107a34141ef83f30f421e648aa958928f608e411d8e1900660224028812f098e027492b8db91b76459a6d8c0770f3e20f43d087990f3a45541ef958907e648048c58d05091e39e46d88db5298160b6c16882124c25f9ac17c5d12fc960b604d918d1e995f3e1ba97ceb0571bfc3bf5829874a606204dc3750136084412a57cfaf9e4bea3efc5830fbe313c35d81fcb04f208c38d58258ba24c7ca1c823703ca4bd2c11c5cd0c5e17e2c10c5cd0c5e17da04dd3070136607e96d8e0cb03b0fac11e889b913601dac0dd36701e960662988406a42f485c1fa581786ea5662c08c28d048d5f161d195c0a8f70f7c03b918b285a1e943ce87a10bce1fa48aa881b28f6022abd1c7830da259b62e897c6a83f5f647a851ffa2a64c2a8dac427021647fa863c4c50d061722680c1e5287133fe2138f828137026c8638cff045a3402682c3df2cda53fa680c03300ee1e843cc80510f3e20f440d9201059e) (ReplayFast.packedGroup 6 0x3d326fac54d14165cf42f68a0e99ff17b4523476199fe0814043822d2316153402c87611bea171490080bd1eda031490d8583153603347a8862d30123d4a6fac761073e3db23b0c20500ee1e748c5854d00b21d842e285771046455479f9353097e3f942c18fd88ec301dc3d087990f3a208c9008059073e3cfc7ec8df50ec13db603b87a10f3202f4961921b1e8937d6b828fd899ff08b403b92db19fe37d47c34e79820e3fba6cbd2db1fa933fe043822d00ee462c2a68e790f421e649da80770f421e648c5854d25b6365c8238031006e3dfc1cb84370f324a54b2e8cfe9cf31e843cc879d22aa4b6c02c8f6926a600cc840876100a641d40f28db89beb4b6c02c92b320f936c613097ee99ff212c40d80bd19fe119c1e684f507fd365e1cf92c31efd364e410879b208d359623f8205038a4dbc079831504a9323e05e9220991b01647f04087810e08b4c214c83913e53fa640c3df2b1128be08c936f232d284e411879c8e3b0714126836d26e1131e16894bd000a036a261d7ad112904d61b6824c810f04d47098135010e3d1c116803300ee1e843cc941700a508d605e921a826b021c02c813525b608d41ef822d22de1c741028253098e14641ef916f2402462c72885e700ee498441c848f0f3a4554bc497d91c8639146468c8f1c6e38eca0784c3025e495c71e44c7a316153402c92db2fb20f7c8b7871d040a5e2428c8e43098e391238ec5191c6508d602c813525b6021c6f98df5040a08b4bec918b00ee38142a6879f107a094c11a953f1c0e37fc263871c826b04d41ef822d24364804457c45d22dd227e1ef883d107620fc3cf91550f3201d489b815f245104d696d808700b2165c11697d900ee1e7cbf8883d026a3dfc7b68f9d040a54fc11a8f991f3e1c7639183a913da284c52481cf0e39131e2c186270ee2170a09ac22d026a0676102824e826b01dc3cf883d2fb24b6c02c8f691f1654fc2c18f850c4e1c8c2634087846e021c44f81351bf6398c1f2803d01161eac09bc79f2fcd04d611b859700b222bc01992db045a01dc3ce87a122aa1e648af950b211e365c6c98135026e459c0ce9156915f08dc1168a2e913f08dc44f88af1bdd282628c916e913f021c11b8597113e08b4bec80772fe23d1211ac63b24a5021e5048e131412021c11b8597046a00cc116921b00ee1e943ce87a10fd245543cc88bf2a160ecc04e92db046e0164a01821d04ba067419d9167017a359211acdb1046a28be02c80770f421e643d287e92f523dba11ac235260a0db47fe4a09810e28245178237115d28be02c92db1be637d46418c81040a28bcbec918b00ee38142a6879f048a090c2c1883d0b861aa4a9f82a52f3237fa517c235260a0db46fb4a09a5b608dc2cb822d2fb2462c03b87a50f421fa43cc8a2f0b06500c001819d00a2249c15981ed0fb621bc3518a08945f227ca0f48af845a51ea44fc3df115e227c03b4087810e384c02c822d1e8e28bc90d4087846e39e4116947b010d39e673c8205046e43142c1822d231615342e193710389431611697d9240201dc3cf883d218a3ef4167951e9cf308b4263ce79098d28be05e8fda8e971c5451787450e9629523ebc55b2ec21f5ca1c5847840600acb85584586ea4beabc7c64b0caa1a64bc75843875e2802c20c10b01fe4172c1fc5cd0aa618ac965583da7d6042c9ad583ba7d65a523f1c7e327b160e61ba8250b06f0eb4201519b8c6e17448cd5835ae062252b05d60b241160ce2ad97c6b0630dac125582f8a0a0fc23f9d7ad2c990b063f982c0b04b160c98e8c4f0c42258c223865d0e6547d619491f5064953061f487b4a5331384310520b8d16488a1dbc3b72306128202ec20500565f1202cc22d25325304116805900ba49a481391f324150176116805900ba60947a654c1845a4a64a6058178c6e4622a60d4c106d60164c0b982f01ee5fdcacc8e18b05f53041b59599045a0dacc0b97b500b23862c16c36b2b31609680e97892075605e02c8f4cafef4cd4be0c1e52d455ed603b879d0f4245543cc840a993308fc03a4c979932325c1525799a78e110c1ce578b8b9a18b42fa56418a5a0f3425d55cd8b9a18ac2fa54c180b208b4a34d3ab23154f5e8a79008a3e747cc81353ab8ab64eaa205c0332452014c05b81e5081606329d5c5531fe548860199220a563011c03151fd8a225cca8f0c31b01e546d640c883b107e0e0c8aa87992ac528c63cb87ab2981021e6fd90c51c0d016611680591462021a8a7c10b205934ce1dd8402946349a496d91fd24123fba043c08700b2017496d8ff888e704bcba140879462016404382112f1211cc7fe836b04a608dcbc54473af121b74bcc8fec80b328c402e805908e634cc8a78e1f00ee1e7482091afa2aa4d4a699c2051a6618342cb8e1f00ee462c3b0854d202e36e61cf93aa9a67081496a83a522ba01ac2018045077a53cc6a8915288e70164518805d08e6453c10296a30bca49a43878d331c1e01dc3ce91551b724d4c8d74db98c5a36e2699c6dd1a6618b4534514f840a0e94b56802b1a264574203927900d601140c58253048e0a74960937123c21aba239c2052d46179430692690e1e11cc8a791af8b2e34cc70780770ec229a452186db073e43928a7c473040a5a8c2f292690e1e18346dcc5971a66383c03b876123161e842f6881b1b72))) (q (ReplayFast.packedGroup 6 0xf648c18f431e7a3d2c2ed92ef1e8a126c1b596771ea6160c3a980150c422fa4270839c9a8b35146a4c2291e8535163839571146308947a0469f810e28c4108984d1a8a35241d2840709ea01ac05b80770f3a1e84411881b10960e0c2a685c90b8a1a7c2bb84bf202659ac2334d498422093c12a8345074a01ac16185c7010e27b46a392d122c23fd40d681ab147e471450d4d45946261346a28d489b0708a47fe4d49810e3f8c80f83df173240a4691883d27260844043883d10761e7c40c915500ea0e0c08280f90a9a40147e782251a923fd481e8a2f295204bca0790129a93089411e8ff5309e02326a2ca31309a021c80f8d45250a404c1d18a009a8b021c10896a330a128c60438e1b28c261340438d831462486c64cc0bd1fc528c60438fe31462041cab19028946335246a293b1266a01d42a681ad03ca1e7c64c8a31207a0f946dc9012aac700cc04380f91f9e51ee23f9047079a1e5c3ca879f1032455455d93c50a3e40c26c1c0871b0622bc80f4d83810e3f8c6a2901f1a92360c1ef816d00ea069cb995461a8c261340438e1b010e49a4814979f251e205c41080f72f5245543cd836b08155186a30984d010e407c04388af1c355186c26808728f6386c80f8033010e0f7cab193b100ea4cd4a30879f035a35245185563810e558c1b597a9a00a042c814556381ee0fbc1c1838107be35146a490292f52125cab194432a7151eea3d9853810e61461149004a8f7021ca3d901e87df00cc40b8821103645543cd883f07dd51ee0438e1b07be0dac0438d451a9208945188ff5103208141c0824d084208dca8e88bf28f640fac27c12f145d61360438f4eb097446c38d90f8b0935c2437d83df00ee1e7c41e90c72af642bac15d55307592bae17f8aeab03f1814303917504aa093c2ee962916ee170a153c51f054d60761458246af570f94bd5571dae3a39dc2828e7c8e271c4c07755bf85a228241d883b325450a8615082469ecb0844b514b9d80ee1e943f4851914120ecc1ec8f6529522e74adf8f589ecb3e2c7b295bf833656fac0bc3dd14115cd6083810b1ed549be08597350dbe49ba7adc1331eb560260a682a4afff5c5416f88350bbe180ab2fc51f2ccd4a561cf80bd208e4a5401881e5072e597c2e4545987b25162bfcc3c509794b4e2a692d2adab175cc0e48afa402486c1ef88aeabfb4acc03a53fb87d2488295dd4f327f5439e07b95fc9cbb147c95d4e5984aa0dd41b2824f046e5c64bfc83cf191a34d4a7d96d50a9a0e0c40b91551046439c45f8e5d0e363962873c3e507d2439ab6ad1750c0a5b5412357f9810e42ee11290baafe315c48ba5485a8fa5212bf7c54d2dfd5b8eb8a854d0706206c41f953909ea5b8a6cbc0f91b2d5f9e1ef963f2a72023428e813120d5365e6cb8074afb30e8c1cb5215a42a54e2bd4c7ab22aa206441d8381092e54e2bc4c22520fd5b7eb6f8382a34f018c8d38254aed74ec403a93350f3e06b451857338f3e28c20b6c3df113e05b41f957058a3a54e26c1c3df010e227ca9c95c1070605b403a93350f3e06b46c1416d82c605b4910565d8a9a1e8c3cf8605230620f436896eeab971ba433355c1902e20848aa879b290153ee1128f7c87df48a41ef9539011202dc27a83eea903481cb2588bea1a300cc90383df2c96022a6c1d0d107be360a6c3c7a323065cca6c1cd871b0628c4729547ba2aa51a641d957aa00f0414803541f8272503aa0bd76b29010b2e16580c6a8074dc4357867d03914fee15288ff04a64e1e1a48624a5d71bac3bf52a1889e54ea8e4c3cd0805459e0828f429beb47247fe4b9d80ee1e7c41e916f2a720f647bf48ff84862e72043c22d010e23fc1018df52315455e2e89816a18f01dc6cbc79f27f533fe391836d305523fe1169469010e365c11685e5074a0844203806b11fe33fa2e3c69b0d2e171a67fd18b19fe290a6cbc22d28d25fe411680770f3e20f496d8d97010e5f646918f8b29525ffc7bf4d9780b2365a862c36d04a9423e1308265038535961b69304975b0e84ae048ff91fe431a5d5c81b107e348a5cec24505492e66b1f8ae5956a51c2043d3b7010d21fe31b92ea8ec304147074087810e1d8470c471da2be184c25f4087845a423c3b0808722ce2b948c58def00ee1e748aa882317561c7443f8e0e8e3b153410281c50e3a2b745cc83230bda2e7238ec205073e455c7088237097e1c749504bab820e3852572d08f040a021c3b08def231601dc2a687a50f3a1fa48aa87b7104617446b290c51c1e505ca018ae5047a2eac2e28577097e38442c18e1c9757462c2a680770f3a208c8aa87a50fd2518c1cf8e1d1c12158423f8bab1c220f94a0784bf270e04bc2bb85e301ea170c006802104ce025c0e486810ccd2eae16688b7297a189c31280030aee178c9e284bf05be399c1a695ca95cb01dc3ce915523160f348ab8ae507fe2eac25885ed1759500e1e682372806457c44d915707d20ffc28f8e66a18b021c3b0908f040a462c2a680770f3a4554b7a81c504e2431411b824d23da0c74a7d50c5a2ae43126b2c0f7020a03e47048d651c1d505e09884c6a8070f34646516780b21d847055157873e37bc8af8e10a18b602435785c8a11f607c3b0d3b70ec141f60f594389f3b0f34c1b4f8786d2094a646c39f08051d863b0822d191a01dc3d08799276a) (q (ReplayFast.packedGroup 6 0x407269cc229200522be1ef81b51c32350445791b52af60fcc322903a9a4338646a091b4973b011c1d083968d3f03847a6427f870615343024257823e0dac383832d2e2a57fcb51423f81c2021c81b40e18d3e08fcb3d823f0d3e09fc0708257173a4804b829201218e60325cecb9d20323f6c083970524092e761088b9d0ace55c40e2936f28fa47b412682371a4234e45cc93929a4355a4191831b01e646fc03a879d0f3e455441e95392fce5c4a5cecb9d173208947f74b9dad063f72322c4f508e71beca4042578d3e08fcb4580e104fe095c03b879d08e65b5481085db2952201c805447380ee1e8440d83830a9a1e7c41e9201084254e427a97090df60f7c03b879f107a431cabd8fe684af3db424a864481c309fc11f869f01c23d9412b92012e0a4a14b41900d29525b54815430f835e27ea12bd1611b06095c11796831ffd095eb418fee81c31a7c11f827f061e0f4cb458f65042201dc3d2879d0f421fa48aa881b070615345ce82571ffa4e1481085db29524b54301900b2ffe1b44a07847301c1095e03b87a110360e0c2a6879f107a4804210928507be54e427a97090df6095c1d1957b202d2e767f692852daa3faca548ff6861f0f4cb458f6504224a54b8c824f04aa1534139823706ea0e0c40b882110364554930883f22be0c3c7f68ff907be55ea187c22f27420e8c7fd427f847e1a7c13f830f1739322e1ec83f2973b3d1c79f8f490a26041ca38965d27610c3e7b28f471e923d0c21392d90a160e0440e882123064984251807b19f61b44ab8427f8d3e08fc13f854d070620849308d4500ed09feb4582112e2a09fc67d94631e8e3cfc7a180770f3e20f4a9f8f4b19da2824c0b8b9d27825ba213fd7152d1633ec108827e84af084412b806c850b00049bf427fae2a0f4c90084211e8e3d0cc008f4b08f2148cc0784b70da2044ca328f3c84f352c40ee82a4847f09e46c3869f04fe08fc900979700ee1e8440d83830a9a1e6490381e5079e3234c0f423f84f2361c34f827f047e38541428567287d0a1664583cf2436021ca3e860522ea181c3818e1d044a0fac11e8e0d050a08140e287ab2d460c8c18d808d1c165ce40988e08847f09e46c3869f04fe0f3c11f854d0ace0e0c9d888210f36481c0f2830f2d46089473c8fd4861f0c3cb9497311013041c7ff430f90421e6c90381e51cb23234ae0810b07ca403211fc69f079e18148ba8225047e3db41028a1f23c108fe1e7860722ea1814a3e81b50e060c3c11f8205038a518c19191ed06360934b9c8237237e01d43ce9155117e4d4c268423f9fde34847ea8ff7047e51c2187d6a31a6a07941028ff1240e3fbc7fb93eb0f2909e66c3869f04fe0f3c13c80770f4a1e843d1880910361f3c1c1854d2e2a36e46458c871c1e5b5470e85db24d2180c70586d10df6387c3b0851b06b60c3c0b982d1027238249e08e169b7301dc3d0881b070615343cc879d1046480401992072f560794b6a94fb24d236e48238fd8a9f7323480a42798d3e09fc1e792950ace09e4a1fc2251c1909e634f827f079e4a542a6838310421e6c40b91551b0e09e41e792950ace3db213cc033079e09e4383949b208e4d4c7f25295ae2a18148ba870123c23db6114943e9b0f1a7c13f8d872402033434f827f1b0e37bc1e780770f42206c1c1854d2e2a3d0c678884b0f321e943f4947d0c0a45d430387010df63d442e591e11ea63d040cd821f2b460b3479e973902263cfc28d92951ed9361e6a28d870ace28c26c3c6050da20f3c303947d19e23d2411482251e863d04ab48703040a07147a996a306460c6c79f973928e214546c38f3c99f708a4a7d427facd633ec13f80770f42206c1c1854d24021a7cb7d83d32e0b109c80c56fbadaa45d4810566b9e8e33ee13f869f19f622bcb3588af2dc75a0c70a566b80ee1e7c41e953909ea0f7c3d0881b0706153490084212e121becabd8e1e99f709fc34f966b19f55ace37d852f2e1159ae03b87a110360e0c2a6879f107a0f4c30291750df63d441fc8f52a3c308140e291ed191209da8b0c2050ace5cf4ab8427986d60f4c3839715023e55c4a4d85652e5a57fc13c8c89849a2fa6146981c84ff2fa434f916104fe3f6c6c1864527ce4062322c7072ae25bea13fc1b504fe478464483df0c8a2e6468d97292ed547861ef921b2b820e0c2a686050df6518469c889f2e0934e61148fd684ff125413f8c899c162e6470a427f892a0f7c0da80872b820e0c1c0854d0cee55a413f95390c8a2e642888fe68c8b0f7c69c8fdd02da5daa24ad71521ce5b8a142cc89036a1e7c40c807507060e0424a8677084a1ff42a082250bb220ca13fc83f236a1e64322827f050a08943ee9206a2c345848f0966b1ffa5acc80c566bad064e4e1148ffea3c345849c98e1320324824947882101ee04043cd8fc7240e0794b7d85672ae207149b7947d23c1558e1f78380a7270f7c1b581b52d06385469c91b52af640b4ab4854d07064ec407b83eea36b46d441e5161a2c2360c1ef93932a7255ec27a94810df65182a40c3d30c0a5cac87384baa8c308a48045393907620fc8aa87992902486e1148e0ea2c31c1c08f95712dc65bea5f4c69f1e8e35147a48be927ce3cfa5f4c69f1a8a2fa22e9c677084a174a5f4cf49085a0334904928f2972142cbd7881d25b204041d883db2dd2) (ReplayFast.packedGroup 6 0x2882bc5c3d5022e500423f800d264b03bc079834d26495b66a7296d8aed7177c1725739a9f63832400c2bd10015cdeab587a0ae6b20fc44a5733a8de3752863c3d3218d5166a2c8076ae631bec30257138a3a18d41fd570987c610ecb2387171052218c269487b844621eab7dc13309ad21ee168887aa66707ac999540b88da502cb2356f7a31a5ba69a196f6ad731b6cbc556a9800a0882b35c1152d55597637284a291734fac429965686b30d6445c45ad8d4216b2ae0c0ff2a6956c641e9492a5934b24429493d8bae56c49ec493b927606bc49e487b83365aa2430c53b18b9135643d9820850b089ca1c40dd887604cc26a847501f6217c43087b9104e0a1406e4885910a55f640c8382a0a7568482944c78456131aab1c7bf01b553f638b8ec09a97352c6a382a48faf089c3eb54fba9fa4602a61c37d07720f0c30496b90c0d52c6015908ea8f7088c77e54658a3a0fc2a1fc223196d4f0685d812d01dd4e8628984f91dc14e4e2138eb6a67b4d0475d533587ba0f6c79652d98c7a3cea94acf0101f63b8a8c7c6090c0a17742b840e5865a03940924dcf8e0e5c54af1972b0a9a17742b88689231d37366e68dcf05494a1631e982ea173089411490b8a4374fac41d521586ea14bc0cb51d1a3a203fc0858fc8a3c31c5c52c51c7903209fa8c7d18f276146d6b66962b0c091c1623c83d30a421c12572cae52d5d46be319863d21c5448607a80ef02220b7a3f1c7e3268143ee1a682e4a18f1c1cc0547058df6603a379c6f30e0942ee07a80ef062e095270fc513224136e608390188cab19548e34d87a98601da6a2c22d217534e629296668ec31d847054cff845238d24fad7351ee204147c849e196be309c61185a316c127464ed89d10e92278211fd7251c1d06d63d587ad22aa20643cc883b07064bfc1fa416d81c205b4c2681b5047e33fa06fc0db01be00141da821e847f34e403b87a110360e0c9a0879d104648040438d45047e080c689842721f612fc2cc859d13e935160438ff51a26351269cd201010e49a472c4cff81c205b4c2681b5010e33fc7f190c7203d33fe03b87a110364d041c18597010e3fd40158203203e39442d3859913da27cc1d383910dc24834060854d2ef2165c2d385990b4a27cc4fb869b2bee46540e483750aea23fc1294bad86b6146c0b941b5b09a06d40b691b5010e480472c808724d236e46c341b582da03848d7984d036a34e467f80871fc640a40838bac99ff33fc68980871a8b3f8c809803d00ee1e748aa82a71c3d33fe0438bad1fc633fc083902899ff021c7f1901f00ee2ad467f4d39a35e60b40dad84d036a46d41f680871c3634e46a251b582da03842cb9842836b46d4c26836b010e386c0da97f6a36b05b4c26836b010e047cbda8e1aa347468c3308430a35f05b40709395010e3fd2877c5172dad42ee11490ba9cf31434b6b4a2f807a4cf234fc527032505b6070808702da613434f8a2f30a22eb603a879f107a1e748aa92052762155c2a680871fc63fd401582032c4207140d08271175a39662139028975b021c6a38d4b08fa33fc80f8bad202600f455d8e1fa78a40c267fc08729fe54e4a49953f0c7a13d481e903119fe40fa517c087145e36e67f18105200928be04397df01ee3f8c7e78107205211fc1128ff50056080c517901f175a404c55d8b7b20612aee1e682a70a3e1e7440b8aba945f021c6a38d4b07be080c015847f1a46146441e9219103210841c1854d145e5884b7a936f033e03cc16c834d0ff65b0c20f469f82da1a7c043982d30a122c690581c28d3f021c1128ff482db0384043869f309a22c40b68d879c36351603a87a10f32021c01990471fc505b6070869f309a22c40438e1b02da34e601997df203e3f8c7e7810728f640a20b6c08701c21a7cc2688b11c3605b47f148b1810e386c45897f730a522c60438e1b1162614a690c63d201122c61b588b11a4206d607b8087036a5e7a690c08724d2407a458c0f7010e22c4b41902891630dac1f78381084254741c1854d07be00cc043903f0c7a569ca7f81e5107620fc8aa8799011248a409780b7145e06447e78523027640c2457c20103ea0a9234fc0e1010e3d3c70d93691fe9102e09888b12af908fe21390d682db320c0b693b10b4e4cd211ad215268106d640b882122aa1e6c20540e181c208d40da9201084e409a0dac69f046a08fc07090271a4206d480e88af1c32409c69c842d06d6109c1288381147608dc40b83a122aa457c80848afa04e22bc690d3e71fc122be81381b5203a34d481783e92b8248220dacd39204e2e647f081b5115e0dacacc82251fe522be8138b991fc235041ef8e191a425dac1f980f723e6125c1b59562892b209c3f34235846a1a7c11f80e1115e12546a280770f3a45547f0901d2cbe40bc09c915b281e0e848084d45915e35142a683832762205c8aa83d31fc24074082965f200640bc38383e90272526c046823d20713516b8a8d38892b038411f869f046a22bc1ef849500ee48048b787a1084213d440d83830a9a612224ac23f0d3e038424a8d389a8743bc31a9008915f0f4c6a18d3f04ae400c11480770f42206c1c1854d2daa40e42ed8a9d24d2180cb9b86fb07be45bc28b903a846b038411f869f115e38647f082351a720f4c38397152936153481c8383235e205a457c8af24d2))))) (q (q (q (ReplayFast.packedGroup 6 0x76e0ed85490b214226098940e8bf74bcc2fd4af787d210ec99c953a8587062c161908895e71a4c29f979095d303fc79e4adb965a2ca43a18b1885e72b6c1798af315ce0bac5744af385f60bc45794aed95ee2bb2901ccc709ee3332528d22d14a229542288a4aa4033c7c74f871b1e0d47f639d8a368e971d2c52c4af785e20c1c57b454b8bba152a873c22d2da9350e804863d1a8536de23c932b2406495a6c8cfe1204e041c75d4d8b80564f440344d8189be0f2a67cc3d30df6526a679c10100e9326e20d80ad0131325e019963c992b1f043f592a29927522cb3e4a75a2a24f6245fc11b27510fbe1ef88be861f351c1878a7507de5b9c1148d2487df351c18785bd1a8e29d46928cf31a8e0fbc1878229061e29d46498653051201dc3d08799192a36cc8a58d812d4207949038d06992b0c3c07080770f3e20f4a4983d33059324e14a829305120a5c6498c97192a08a41e980770f3e20f4a499175193533ce6a383ef14ea0c3c3e594b119f203842ab8d7b1b0233dc1148e51240218f421096b31b1529d61878d910f96356407b80750f3e20f43d1918304c609841b583270da229d48fe90e71b6e36cc31e94ff19e5439e03a879f107a1e8c8c196ef0a2235426c8c30f0b7b165c07043ef9a8e0fbc873830e87df1f2c6a38d590a9a0fbc1ba85bd0ace33e66a3830f070620849308077044a08a46bd45bd8a9a0c3c1c188211036498441f807704523644804863d29fe33e21f7c7cb1a8e35642a6830f04c609842de94b107064ec41798c9307de33e22decd470cc6194c2b885970a9a0c3c12a85bd0b7e098c13093b1140229145218a1b145a0bcc112875902ad0c3e187854d194a5fc41c18817104245543cd90d119d931ee08793a495fb1214131826715f927ae41184be861f5d3c3e58c7b13d632c4130830f04aa0daca1f49eb8f964e9408d8d1f04c20c3c1118d24861f27ac1878a0698f731ec98f83d7305b45d46a7531f98f6338c8ba8c9f07a65a0c6634c7bae9e4c7cbf88c7b19620844b5f8cd4afe35364643531f8c1a07943e5865f0ca60a541498605263e4e94a35811b0e1a0dd41238250a63f5d3c3e58cb12fe218d467383752ad250fc98f87e710361f2c1c084212d664824663531f8bae4c7c11b8250afe3569c64f574fa33a3292ae2c2050ace07122eac7070ba95156a2793fca897046c9d2528b8bb60f4ca4a4d5984c609846ac48d9821e4eb2468c8d511a20ba446c51fd84c60984a254dbd848e092a6d0c2251ca133ce3e5826304c20dac53a8327064a341c36886fd022234448fe8cf29ab30dac1924afd828e03d2547c5a71ca129d613182610e0e047c1954167a51605ca0b1c3b12989057e0b1816702be2bf20b1ca8f02c629d259dc2ff05de2eca4c8c6630ca60994130802d167615b40e547cb9a321f2c4c84d5380de51524c8c99119d92cee0169854932305b44c84b3384c6099cbf949918cc6194c4c88ca500de2cccae297f100524c64a588b3b006200f49198da11afa15ccba74b3b87be4554044812f278a52c46de8d59167620f440c91811aa536f6131826701ea11ac24287b50ba236f2bf8d5c507be5fc4c168033190d60b68aa826304ce02249e2812f30b55fc64c88d14ab8b2ccc41d963f1a6d355e14a829305120a5c6a54b3bac7e355a599cca5166626461ef89911676331c205c40b107658fa59dc293052e033c0a88b3aa8ab00a498c4b3b9a8e01bc09883df04ca099c59d80291192009c01880890f56455441d8d3713c721541ef89e2967734dc59d8c86996f20ec6914b3b87be04c489b915510761eac42a89e38a2603f423895c5093e17a43fe499185260a5c0678151052a0a246528d4b13220484ae995831a3d2646c21813113c51f2e68c8293052e098c13089911676033c0a897f1193e0f7c098982d07a632dc383832b064e03dc1ab836d19ce14740b987cb22aa515265bccb705a2278ac16c131019e331c07e81251391278e13189e2afe3365c676440ba2aa1edc2054b3b93222cec68c54558cc6194c0469137281e08f463d8cbb19c652c4a5497f0a8971bf4193532984525b5259dcb3b07a6098c1338ca519da34541ef8071305a11fc07b811901ea3494097822900f21e748aa940f011a34a411e917d1a9d2cee6768ca5173234da4c8cd1929b2321ca2589911a6e2ccec1e8d149323512ca2a8293052e033c0a8944b04ca098c1308ced1a6e0f7c09893ed2dda4ca43d58d2503ca206416881c307062ccc4c88b3aa8ab0a4c14b8263005a33b469b8d1f2dda3494111983d02a234540989858a897512c68a945519d9512e131826719da512c097813930b703d42428d3ab0b30b4459958578a3204c40b85855840a423ac29c45707e5613e9b480e0a963080ca58584d87a645f2c24c6e514ad610e1688d24a63309941338379263160f608b982d88fe5baab76c1210e0e5bb2c10c22930794e3e1e9938f0e021812c0ec56526f9605e3588aa480af07ac02b580b90ee1e02b2ec1092cb95fde1b486aea5d721dc29090570cce1c84975565b8aee168cb2d839ca6a34d4425e57e7ab123aeabefc7a32306143c25157b59102210cae857abab725a528c2d535230a128abd4d4b92139545e2b29516955f2abcad58575038d5e9e111931e90a31d9c4288840af3f5e9c4125797840a159cc0f4a21835e) (ReplayFast.packedGroup 6 0x5da499b885f00024f6ab9bc3790759151e2d39736834b151c0d24bc7978e0ba45fa57798cc2196c24545fb90aa248c2fd574faf025d3c855540b884e215c251525da30260cc40e83b524b92ae61f0940a95632ae45538451156141b6a52825298cb16845b84b73827204c48364b6d96da31945b7859b16e531962d485a318c92be657c868e96db16ac2cf85a516d95d3e2a9855720fd3b1e7638f6a9177184445d51b18c1a2dda1c9d1b1004e0e4c059844a91771c6431f888f11755cde0d78ff2ae231494956440b87be102a902c513252258fa5c0d2050f3e2e04b885721a81e513c6455711907a322ab84c0f724095bbe0a4814b2edd53e6312862103be16429ffc4ff28a14a8607c88b30f3a553a8ebc13301f2475caa751b7a86e53fa5f6c03717d92e3e4538233878a201a03dc23300f52e06950879c882f105c20a80f2967b2cf48044b7d90324d0217ec2fd16fa0c341838bba96fb0bf45c7830b16f90bf6180830505fa2e025dac87311192be6a7c863e95e3073c8db4ae7857658aa17bc2f705e20c241838af885ef0bdc573830d17690bde17c82f715e12ebe18482f9175d47961af91e527fd5ace175830305f62ed26a2d0051a8a089c7755679807a59d6a9f944f2789598e9e2944f2a0158f62ad8ff286c71c541b1539987a64e62617c5132e2102d605a8c2ea6c3148c9b04c278ac6309ab0cc11b1ab126468ce8990aadf0f5c979527b829649ea8a1c2b522854f9605693e49ac71f2c6b14dab861e36aa9b2c3d326c9226674488988ff75de43fd53f9878a4fe2a70c79910364bfc1c154a78d8a0f2aa45c10f29c151b61e88be6a88711c4a6252b3a56651c2a1fc3db27a720ec5c1536b827611d427f8af6a6c311e4a5352a190464a829a4c147021e12149e994b2a67f00f439192018c4a188411b857726d547f61ef943ea3eb0f8401b84ff2915140628084752e11474e1cf8406a34f14948005149a2be08dcc2251358f3a1e84411881b097e3bd62cc8382999733e48044c4d8aae5b7a624c55f303930d61c18859093d309e0d08c018b12152a5ffc6fb2e564e625fcc3f5288648a25f7c79910364cfc9034bed87b251b25f5c50d14ad2f9e1d2840297cb18844b192b6974b109c08397df28e126563188994973f1b6c3729008973703dcaaf41b7879e05b40db4b8d98162a5c22c8c0087fb0ff45c68bef0ea631325c6c73d0e922fb21fecc4717d61cfc62441b7836e0ff41e683d1085a4e4c51d4a079416283c2f68a069717042ca9a49958d423112161d1fb2a7506de0db83cf02d906de20383a5036e0f3c1e683d107760b0c4ca8f22966b11243308590932b08dc790855317163c1c74f882b1e4a332c6638b3506a2052445696bb13292cd62768437166a54ea5c5d201166b209440c939306fd20aeadd882b0ecd0b0e20383a5036e0f3c1e882c2950f0eeca82956f2a750b0e213823705863c2c7868e9b0aa60dfc40f888111122a1c787862b0b9a0facb5c95cd0c3a3c44368871506ea1dfa543ccbb197e08dc121824522a65d8c59a8eec8587109c11b8a8719463a8c7528c9f0aa60dfc40f88171112217441187671d4e090c12291532ec63a5c01582c31d2611c45c547678c5615e42e683e30c350b0e1618b8d2606065475483570db61a8428686370ecd2e3664f8ca30286051c9b096631d412e2e64f8ca3046e5efc7538243048a454cbb18e97166b00ac10191a6950f3af42138ebb046e154c61a4a71885a4e4c2b7883318091c2634191d30ae510d6006801500cd003e00b800f00cd0b0e1a28351032906de1d084072b5e077c34d83a1008e0e5c1e783cd0a62149c16181b703122a1a0dbd5af0742011c1cb85310a4e10d41e883cd079e1a6c0ef81b705860194015806b042215bcaeb8b3514e22e2c5c6842d0e112e3621685a5180a117c54c4b8b885a309c6108c0b0bde396259acb35185a309c3a48be4966b2cd43a2875918552cd65f3874117c529c67f98f35046644d2384cc0908be2a6a161c0c3030e0b0cb90913b06a60d2c328865d0d5e1c24194827705e640242c7ca7106c70d8c5fc858f23f90d8e3a087490e7a2ffa0dbc3a1008e0e5c1e783cd07720efc1b1915d005649e40328067246a03048a4834506a60d2c2038531030e149caeb91b12276009c328865d036e1c2419682f3173e40245c58b34950f060c5c6458f8eb21d143a78c7486c70d8c1e6842d0742163c03584070a620844aeb8a86886b187c21a4a8797362e4c22f8a868d3f0a5c33284468b1f0e840c3840686c756bc0ef869b0742011c1cb869f0b1e04bc1b18b8d1a025c825c6c06b049206321b1c3cd079e0a2c1a2835306960d8c1398193031a0bcc29885272276402438786510d5e2cd45cf8b8b8e821d245c64b3597162e9439f8ba68d3f0eec34f8351069603c234fc3bb2dd6567cad781df0d360e84b3c436385160d8c1a591f48b1f56bc2bb83a1008e0e5cb0c858f048a101c29396331669163e0ef82470b1e0a6c1a283510cc21a7c223483390663bd203dd73700f50e169a483849067154c2ab8ef68a831504419548baf960fca99bd37f266e59d2a1fc4ff07e650f6a1b871aa7331bec9cc5415ad8e180a9ecc11b01054f462408483078a1c8ca4d86070c421bd4a0a5339a4124c7e0198d92a5e71bf4a4d52a3822a4e9a2a4c3d32879)) (q (ReplayFast.packedGroup 6 0x1ac4215807b16fa0e840b6859119624d045b6881f03ca30c63ec828496fb5c5c602407b99aa36cc6b78ff3020e109c03d4afd8ca60a241d28211080e172429286ae94b745343dec56d24062bf402c8ca50052354cb0c92491a5e34a469b8d151a4a040c3de456d8ada296c5be8ca500b227ca5bed4d91b56197cb0c8653005249243888663296215cc6a986530cca10cc14b844d2e2e2d145be8d3a97371b94a054b7d887634a25a2cc31186e17b46194a5b94b634ec2b6869f173a49a4b8b8381102e20748c18b7d304e327c5a28d0696fb366c65d8b459736599252dc69f173a198c3298a5b074a52c42b88b7d1a1e368c6df871b1b122d146e34b7dad2205b252dc56d1a9e100c0db8cf48adb1f2c2b68a5b1b4e2df46ce4a5b8ada34a43e5856d14b62df46608d531b29296e655856d052e0a4c0ac87cb0cc6194c52d8dad1a06365409c94a91b5252c46bf85710aae279a52dccab0ada198c3298295051233341d083a501c21ac42c894b1310e35f42ab8a5a999b0a5c149815904c6099c69980f5199a343c9508d5a999b33d411b915b199a089411694b11b0933d620183bd080e198c32f82930c461894399877304a61a7c10894e706b9333620183cd22b6099c13182970526056469980f500e633d46898ccd30f20494c4f8cf699eb33f46aa8d9b02024d8a666c073052e0a4c0ac8665008e0e5c89d9879024a01acc4f81e50fae3432655c56d1ac6357c5bec04707421a7c1cb456d8ada358c6b58b7d229a32aa5beccf501c252c438d8d5d168b2df4412456d9a761f2cc508ced0272199414b8387089a0a4c0ac86630ca633342b68cc12962536421d85731afe2d146d54ccd8cc6194c14a829305120a5c67194b129b210ec2b98d891b9a2d162ad8b448adb04e42b694dd08060f34666456d8272199414b8387089a198c14a8289074a16442b694d90bb633343108623258e47022b6c6630ca615b4c518cdd313237142ab843b1689628e69f843b0aa62d12c50c297070e1f2c3318653052a0a24c508b7b1a06343c1d2816d0b2252c4b3385db079e1884311988723821dac30158a18f962dec681915b02d9627e09c89c8966733b469d8d37279a2ccc07c8d14b0b704c44e452038f9634ba666ccc7199a480cc2d47bd88e20f6418787bd1a494c563fe9314b13b0e9468055078ca6541ac48d3530f561eb440c879931220e0a8a8d38522a24d4ac4dc16d19b962666d595811b09625e11e949cb12b5d7c187589380b232926d7cdaf2c8e366ac48c59d240d251632982890d5d250e4a189452465623e8a8952093e70c3c69749f193ee27cc2cd89f095e300cc1ef85ef07ea52745fc95a71076073c159915515e202243ed988d867a02743fc40d981b252f2c45c03307be1e5c412883d2452614c1c5588989ce4ada58bcb0d162e114458d4acb96122b2c2d58b06b10f0e942b85885a31e15bac41c3a50add620659795e2b0ff0d243995879a37e61e475b587d8d8e45dac3dcf230ab63bc2c3ccead01fa3aaac3bc02900f95e261169788b0e3080cc384bf987be2fe2345c2bd0d1556de1e495b6878f0f1c1e08026b0eb1c5c59c5625ac4a3b5ac39c3bf078e12f2c38c02b253e019a345c68b06d6031a6dccdb91fb561be81681011d8161b6ae1945d09dd61ae22d88f296eb2c343368b1a8c2b1854a574887910e2dd2c34c3d70c0548c627f9230af633ff40818fc6ab870eec27752b9a57240026d8d009200214147fe41dd868a07746d849139226245a632c04b2f612cb60708f34963b2c743a6873b1659244e487845b12251a2e15e82770d16570c63280c69223243c48b845112215fe61ea9226acf34a540708ee31e2e3ca4b3c8f0aa52b038475150499da23c040818f20984b4744c348eb0966303fc0859066965f0ef4bfc4815902a3ff2595cb2b252a3b42595cb2b20b204148244b2b81fe03e48454b278ace172258ecb2b165e1d045984adb95b62c743a8873d163d2c76597875716392c968248ee321160b441148ad895a32c9c5928ad10b3e2b4a592c5ab16492c9e56a8b290b422c9a611c699069236c2443c887184a169461157f3825a5fcc0915869a3a23aac0818eb698cf067cb104c6586ca0af413b864b1b62067cb1080c89843453c7604b75984230742cf8c1e96db2db45ba8c6918ca319a92ec10904621b9492e58678c5e4492c32c1e3117a162cb855863871e1122c30c13b28a1617ebba9526b0bb04e427e985b88da2bdac2cc513020e058ac2ac4e70c41135626a964ca2f3155c0f59178a7ff04ec9ff54eba2aa1ed4044846b29d54fee09c93faa36f00f493a8633236d610e21b982d878a4caa55dc479157560760708f00a40300f41f29200afe31aac8c9867b0c055f7e2ed83d5022e11fc04293bb0c11278e1ef813101121eac8aa883b13c5132e1ef881710364554411883f281e54ec26583f2af970f6499f8807201220ec31e8894af7f15142b8466b8cd6169434746c58d8a1cba0b1c42702c652e2bc8c4270a1a5312b84c3d308f21bec2a484bb08425c2203dc55b00f55e06085878aa867144ca199446ab97572c9c886f50aca1812ae5c6070c1215942af95ca8f7f0b44b78819b0f7e52f29a1c71b26864602bb4d50527e7454410c53db8bae4fca06ec3e101b94c8611e813b264120ae11e882aa66f140c23a813307c2) (q (ReplayFast.packedGroup 6 0x2b5e17a8ad68cbf109cab941d583aa197a676c3df1b0d338e62c8c5b0e9e2fc2666c52f2c0532ee65d9398998f0dbc9534cbbaa2e517a658c69d0d360e52655c0592009329632e864d0d9a4c8a0acc28f0516056264fc5ff0c020f2a643c707310131b61c385792b5631b261acc350c11312e2e882270bed310637486f524e530de2d88620986b1bc43819272983f0ed42fa4c1d88da1b6c9d748038d7e49423e4c6090c0e1b442a68c348677155ca1c42d386760b4c0a087c910052f861a3815897932e545e082fb17c12eb623683e728cd2ea62ed83cf2fe12e3640e881b230620fcb2a849a96fb20843cd881722aa43425b8c8550ffa520c24f4b6f88da53025b3c03700a61684b3e4b6589f211b4b2248b1840661c400788b100d52d1626590010467205c1198aa896671c3c589cb9f18812c4664697968f634d4c3d888890f5a00cc2eb823d07d66244a70861a961f011c1d1806894eb08f4a90899114e92bf6a07944f2a992ac6bc496249553205c40d88a7107e13d46454aa7887a0e72551c48107951a7e1e785650d3e1822548c4192b2d29ee8e3883c94b71484b84499180662fbc3d69520872701bc014839293074c44903404b8096162c1cc4945a5260fc24a1c6e52412109ca6d40a38146031a4a0c5d104564a3249fc5db2bc523f63509381103d1f5e01b964f00a51f3628895588e23168444a470b8202510a34fc6f10ccd12be12c833522d209aa252c4af09491a063b494988ccb0b14356466386924ada32fc3512ecd09ae33a82ff04d5196619188128ca71a049b640b38166544a251c0a30d15116636291f10c111126014836384225f12149c121274908561da84f729d105561ef83dd1d4d032e1ba92a680f701ec14a829305120a5c6a5821502aa4ab410a80cb28d65c5c9d2927f0d3e194c332843107a20a2414b805b01925864ac0865f0a620624357870d04aa2e348c785bf0c0905561318ca48197098c6528363052e016c14480cb042a01ec14995811a32351c68f893f08925c5cc1e96ed2cbe345469281551a7604cc1118a7a88930d8c49f86530cca10c414b805b0512032c4dd436380b6321a131c44904c634649f38d3684c71234224821506c60f3c3298665086201cc131826708b2147c23c93e10a923974af7870701ee1f34bf98d251a3235440978bac88b3112402d8297052605646438b331a31112610a8363079e499cb8b8363042a0f3c329866508620a2403980e10702165c40e86b1080a460c27a853108921164a4d86d1094634da22cc597052a0a4c123865904a206245888b130b3e2c3a224c65f0ca603dc6ac870d184a5cacb75436380f6355a182c4ab0855085603d89f2831f1694522407b80b6321c02d829500f61f5cac08289031e08549d586630ca617942b98665086234fc32982890d62347c14b866529de2db4c3181eb16e22d942288b66831f016c643807b0fae0f44646829700b6198c32985e52b0215cc1448665019210c40c783052e2e24fc5508aa30bde2a22182c2970cca0f4464684490bca197c32982930512535c93292ad0a561abc399870b06ee24fc5588aa915220d8c6ba8dc31a22402418293cc831f0f44149829724fe586422c983d023a14b40ad818e88b30a5c33284490bca197c32997170e2223f41c08b45102e208c6d7926b0ca60a243578b9f08b2312a49fc0bd1a3123f62f2865f0ca65c5c3888aa1154617b455347d7810e32922b6c205038901ee03d8d2e898b08ac2b6407b80f6264468f87cb1322586426285d10ab6066c3eb92cb2ec65e0c31d823703ca5c6c12947d78f962644b0c84c50adb066c2ad85d1230260cc8bd881f05ea51e2262c227045635ea132c2312ebd01eec4987ca80b752c402d826500f615b410887d70bca131402c87cb21ce340a3ebc05b00f609941878d03198235fc3dec2252da915b602d807b04ca15b41878d03198235fc6d48595847a08943f1456d8bca05b4652805b80f6183414a86631aa6165413294d91b56194ca58857300520a4c1238081049e48d4108805b2756307c60e86131751131603d82651b56330431786630ca609842b98cb10ab662545e481ab16dd099603d860d04ca19643318653296215c42b681e50f7a541c4438d0b1fe623f411e87d7098923f668583eb1fe6175c66a889b847a089444d47bd8ada0794149807b0c1a0a5412382650cb256bca58805b00be1ef447e8941047a250c2bc893f197608946be494181c2335249fc5790fc635f247ecc9f19ee342c112970e8f7b0a5c332807b0c1a099432c95af089215b4030805f00b60a4c14a82470ca601bc91984310f7a08f467647bd928224fc22988fc8adb01ec30682650cb2198c32994b10ae20a243588b6d1a163fcc070823d19aa5d8c262d4d91b890996a5883a522b6194c1448297074a0844262840700d6251429880c680f701ec1878d2f00f609948ad840307a2626a132c56d24ca1994329842b00f6198c14a83a1074a1644a58857104ca1ef4a6c8d4684cb194c14483a50d62198c14a83a10b220994133816d01c20f3c5b6805f00b656dc30347bda4ca338c6638cd51962337421385572cce176c1e7898311d23604310407b8ada198c32986650f7a4994215807b313a5c5ca5885712756293203dd4b10ada1ef433186530bca15cc57e93ab14b6499414a82890cca) (ReplayFast.packedGroup 6 0x25ae3a488f692d326c44b5874d12d126c63ac8753136125f6479874d11e91b9ea4c92d50b72258a034cd9100d2367461a8ded1e6a25f479c8ce919ce0de46bf83c307720dec303860929861534acb86bd07fe1b9c79d4c3581c205b46bf807b119a327401b83c30772181c2a68383102e208c93a8d87186932764be8069193a3a3461acc3528c125f60438d9d004a00444be854d0aa6156c79a92e51df525f61c188210f3636746bf80691bda35ac9618ee880d30de40349016898f1ee43f284c68f9722dc92d40699b5a408c1ec8d6b1b5a369ca5c87cb0782007c1bc80e102da165c1d3806912fa36bc6bc90a11e7e00f46d1948d070642cc2a693649b5f0f64aa18519107a20ec90c8819104611441c1859b071136b66ce837d002200641bc916b165a237c6bd88ef11e616ac2cf88cb06ba23b2034c011003246548cc806891830dec1bc88f308c21154460954b11c536ae11e87e28e3b4554411871c926f167c2d089369b5323b430888f69b4f36747604da39ad60de484983c109962aa48544d9d877200440404d9b884213d4b70430b861645ea6c4c807107532de4038cb69b0f0f0c6c34d75ad063c9a5c0cb8100e935ae1dc8011010236446ba972f06f235ac6c88f351aea004400c970b04063bec6c493409ad736446ba801100320de4b978d6b2e1536267548d9b1b1130d61e183b9186936461dc80110102364269bc2b51a6d366e1bc8f110782132c5548f2e9b23165c0708ec09b1335d48114d87a9e637426c2c3790752237a6bfc379202d35f62e693ab259535ee00880192ba935d6934842d11c2109c8164d6f884e1c2a6b5c16d0406530a6b1d86b2bbd033e06782cd05c2036c09792589abf011cbec4d5d9076356e8aa8d59847a54226abd43d2a05355614b828901913546038847f3099353e216841e9a97044466ac14729652f2613393c281bb140c06e4b67879e49aa395c72b2845099e13380972b2d09b60a1974c84c7098c0df825484c7098c3bc860104d92d8e2b38eba84c71804131826d880a09b2348c46d0d21292623684fb2ae527b61ed982e90170f6c94245ffa04613ec80d4325a05a141481242638d0618041318325037e004400586bf0e1a5a8c29b426d84da00ac2b383ae864b09b40158011001600242b385ff0c0201ec52483cb075a13741ce426d837e0c94136880b0eea198a404cd4b101204140848eb6901717fc2b38325037e180452189ed0b565fc452243ff9a1e46ac310432584da13d413185670a9a0ffc1928b6322360e0c1ed9522864b17941ff830f04c600b400685670a9a0c921ffc26d04c600b4008800b0ace17fc30086d107fe2d9c5e48cd519b2202a5e4d01d09ea149c1e58d9108d64d1a5b3c2630ace409a1ffc26d04c606fc01685670da2409c75d84f5205e11b49a38d912d4647ca136c5670c0209b45b383ff20392d9e1368263005a00342b3854d0bca0c3c5b38325864a409c5e497851e652f2681393b11b2204048f996771f992d9e8138b63870655fc8174325864a17fc524862095232d9c44a46e7add20e0a348c4fb268d116e3bb866484db098c0e085670bfe1804216845b2fe258a437e826d07fe3ff4b828b93177e0bec5ef426d8bfe159c300845b2fe21bf4192962904c610b40e0802d0a9a0e0c410881b24c220fc1368fff1d6e2f2427f851900ea524c8128fdd184a4bbc815426d884e2e4c5df8c091806303c5ef84f9066e0bec136445b84c610b40df860113c215dc34d83ff08b61b9c3484a498d36004400585ff0c02202e1e586bf0feb1204acb46e7805617941878263001618042a68383102e206c411883f084e3854a49967d2a4e40ac80690250dce45f4360c4832b2d116e216845a8d231a445ac445b88b65c14348cc090b56302a331c9ed0d82290a131c1bf0d22198c40589e10d36158c341802d0c021fd41ff826308fa002c2ff9044914718f460b486b9032622a405c6630fea1a4437d83250ace40ec51e8a490e8629123fac011001617fc25246c18b562912131c5e504c51a4634186010bfe159c005802b00f600242b1982b0d2211f434d96c48cc71bec2b385ff0c025fc2192c07b0d7a1a640e0802d0022002c2b185ff0c021a0c2a695970d820f2c24387f50cc611f48e6870d064a03dc015802d0a9a4ec41c1881722aa37547488eb92a6e3aaa3fac6fd0df61db409582e105e630949d88eb084c70c3c1318cc08dcf002c0048397083245f2360c69930fa0f2a348c69d0d822a4222dcb6316b2116c5ad426d8e920aa41af8811101a1fd445a826d0c861a420f0c04703c21642323c24524ed0f8e9089224858f0f8c92141d5858e0752140c53f10e6202c14086a28be706b42f986710b5258d445488a310da21ac2ae86470dcd352eb948eac9a8f0a2c146828905220a3ca664d3f8d12468a69dc207005601ac00782bd0385202669d88091a1a3bfa69dd7291db134debbd81f28ff355ac4174335813a0cd43fc4d2f8ea60d7a694d37909ad055e2d281b102ad2ed63fa962e8c27184cb1b8bb50c7d34960e881f09a3f0b243024d1988f212ea68ad3c70739344634d81df0549343e31081df0c49305660b8b5b0b4230525eccbe318520bbc5ec4d0d82123ac2685c22f00ed341e0ed859106fa009a681c333039e0abc9e74cfd8bb6188267bc6e90c0533d62e882272fc9)))) (q (q (ReplayFast.packedGroup 6 0x1ce434786430cda1c64308830482af00640d5876b11ee234c0118337004a0ac400f873911de167c0f891e4804b00640d5877511e5007e00c81ab0eea23cc47781c9003e23b40128157004600640d5876b11ee234c46583370cde07c617d88cc82af009401187390b6a234c47588cd05f6055a012c01903561dac011869b0d0e0df41bd82610cce1b0c01286b50e720de40f888a1116a23dc30a87192362233a0f8c1ab0d361a1c1be837b04c2199c375802305621ce4347866d0fde238200fc01903561dac00f41c9803206ac3b58597003f007c476407f8d7a19ec9aa4019802206ac1be837b11b6072434b867b003201a43b4981311de23dc03d83370cce310437686b50d86235c03f88d3057e46e412a820504065cba03fc2e910d23ff4802880d0c5e5832012c3370662256200cc01911cd008e00888da8033004446d875d11dd00461dc8011086601fc22681ab07860f041be802506f6006401184b30eda1de41ba836d00f62384aef88f7118a23bc34281f10992199c34d94f3166e0a0a264c3c100461b0c37580f31d8512ce0d5807b09661a1415484c8860b0dec18244b3889a2382219c1ab089a0dec4708685096610ca00fc37d06f2007c2c6444d83560df4012801106f60064011844d00d2133434c86bd0a8e577c477807b0eae199c33d88f28a8f06ac26691a111c61af434c837d06f601ec333867b08a223ca266c44d099301a40d588f711de1d04b1488f2889b06ac01280110032008c3bc87771ac50a0e6d48dc083e307c4141435dae46088c77c41f1898213240f888e2856b208c9764283899a232200fc3c30022007c00c802306f2343c683862083e707cc4d581f31346166c4ce41f3933616642cf899e83e30dec1bc80b10899072601280110032008c46095de8357072447a81f1042236142cb81ab11de1ce41dc83ed080616fc2e085b911d623cc47685ed0c261904467888d0492229446d82b10cd507c61dc837903e260dcb9741f186f20df40e4835d11da23bc10181f10b3e1664479886d11d507c647a88ef07860ee400888cd010218242f880e11e61072646588f5039223cc47783b906f2450c2d588a1116a0a0c0f8804f1b0a100c0f983ac850706ac39c837d06f20a0c0e781d11202233c47688f716ee1834a5141f3a28622ac3c888a9111e16ac33482b503561ce41dc83ed3026100c57c86410a4a18342f688eb0b6636a43b9935711b622ec46b41c983561ce41dc81c90b2e23bc0f98d8507da604c201877b0ede16dc46d88f7112223b20f9c5971196004400c804f00ce16ec2db88eb11da19c42f681f3035a23320f9c86503dd0726008801906f207ccafb88d311960ee4012801100320de44778403075a018c559867d11d607242a3490186fa0de40e781d1119e451447648df814a2f820f8c2b503e247748a148bb855e0cc41778d2e91231adc19b88ba90df22dc3be486d86fa30d2398c3c50e6112be14b84ae8fef177c67b47f1823e33323c9c1071a191d561bd8aa28cff1a64c3e467586062eba339c3cd1cb9116e33d845a8b3b0d249a641ab8da206aa2aec3e5267d13961dd93d0895f0a3cbcc44ad877a4fe224cc5c7258110ae1e98bfe881314846db433587a65ffa199c6972f1d09ae11495a284b31a24b1c41b1a9622a720d5c06904d606ac034897d135506ae12c83c30772237c480895d0b764dc449d860302da367475781ab126624b40d8892a84b3269412c8333129219d44b2895b120225742dd85970b6e24bc4af8961055606bc0e885ed0a7e1f72199d371134909ae3a688ee84b301a412c8715135d09661ab806912d20964135897f0b762402135c25900d226844d6826b131a19dc4bf890112ba165c2db893926e2269c15781d1129e14fc0d781ed0fba21bc3ed426b86f6339a12cc06913260ccc24c8755066a10ac034875306fa0de44d78987133a22448a2867312f2263c4d1895d0d2a10242ce853f126a4dc44a68259035e09ac3f887f70f2621b4369855c885701a43a9867d2ce226bc4c389051122252a199c75500d20ccc21589af00d21d4ca958979120216dc272442b932601a2199c0690666264a19ac37b0cfe12b448c842a86671d54034875306fa0dec4d7894712522244199898f0d2a0284257899d059219f449a967123760abc0e7890512aa059412d82ef066a470a257c0690ea625e44ae893526e20abc0e7894d035e12ba256c37b095a246a3aac9b500d11266034835712d203dc0348753004a00444cb842d26e21d544b785bb0b8226740e48987129a24d40d784991fdd25be64e80688eab03dc4cb842d0eaa24066bd97368eab01a43aa897312de26048ca88911202114c4b8499787820ee41bd8ce70979264e4c989ad0eba265a4c9c7530eaa264a4d2c96900d122461bd8379134921be437862d1121246e33f842a923301a41e083b906f6246c25e874f1232339e33f84309297114c4c7493b804a00441629402863f0c7c8c3427d868a4e1a0f9d70b2e5d07be0f9827d03dd06ae49d81ab035a252a64ec75312f10c164c38685060926ce1aa89b2936b1d3c47949a589c211124cdc9a50b4a266a49bc937136a26aa2cec5990b3a24d2154c6990d7a49ca135c2a904d530d633e8570936b168c49a49b18d7a478a4b4c969135a26ac3a78964935f26bc3a48753136926be4d7873f1359) (q (ReplayFast.packedGroup 6 0x153e3098f3f0a9e17da2bec6b91fa9153e01494b70a9e17042be8081077a3f541018fd70dca08ac507870f04aa1db490045c1805252dc7f1454f805252dc6b48d67210e42742e09079244e0ef42a7863b100e4804850883b0e4648c464545c1a3021ae42e045f78c263cfc7ec8029296e17dc2fc9877022a3efc7f194451fc917e601494b71fc61b0c846822b301a10b450145f7a13e1b0c84e454f8d861744115803d07b22254a4e883d107608e44919313104617dc2fc9189097e54ec2a785590d461b5c98046c3a7fa513cb26400585a211d409d939b0f561ee43f2800501c51ae611991808d6b18bcc4b469b907659ba34bc50b252659ba347c8b3107519e62ed855c83e704ec0f94005800a0862337d7b5128119b636682e28c8711b427c849e8c27014470545b9884e142ca62444d8fa6464410f420f841e3e1a207c20504aa15b4af691ed174101467ec8051081e00dc1ec91810ab611322bec4c50af9022601b847924ae1484044932a8afb2d148c04089825e10dc04491fb297513364359180881f01440d38fd9099a16e42be85b9081e13340288fd90cda184c2ed95e30c8619bc03b8671900e1e72337c22f19f2422c804863d2c85190e7ba8f6b045e50c2309c64322a2184a336cee31d2a4ee499987951dce18462ed8806881f133402881a71fb216e4207857d9dca42ac5589430881f01447ec86110bb6103c2be81eb0fad15f630683d91ae235b484d857d07e6598428890a30aba42ba308c0511fb2184c308933322a23b8a308d0ad0c223b9a321d0ad0c230894a1845b9899a01447ec85b91dca51640d38ab08b7313347ec86110b2e16e45be937b0bb600dc302880724021e5402981e5049e0954b1497d48c23165c26680511fb216e43218b7d26f6167601b86050cda1c743ca805303ca093c12a82370b3a54843d688272cfa184450881ad14c119b6ad28a0b035a2972321c0e11dcd19062a6866c899b13347f1801107aa01bc7ec83d90c8245d42ed928b19f2153432183f30cd619b61c18807102d19ae7b985051ef5190e8ba854d2d3119060288fd9006e0f6479f97ad07ea3f9438e83f9102e4decb98971520121856111825e881f103c7ba46139eea4ccc7bc45f1a9be15f601b83d9107a20ec41f915510461e648af940f2cfa52ec02981d3067a02840f482870ffe1f1c43a857d0a861ff4a728471028113367ec83d9099a5ea4bd283d722ea15341c18f71046617062659098899b3f6402884cd2f4a3f62266d09f1ee200dc266825f17de1eb2266d09f27fa3dc224bc3490eda5262028c4cd00a23f641ec849702da3b94ac48ee2892f13340288fd90bca074424b86330b3703847714497892e0f4c2cd91750a9a0e0c40b88211036208c3cd883f16fa2a442dcc0e11d29166e1ec90ad1dce18f4a1390b30c8a0fca24bc0371fca166c24b80e10b4216642dad31100a5125e01b967d03e22094416879f10321e6c03a838307024bfc24b909a8b37176c1ec8edf1dc618f4a138ee907e64e842ae8e948aa31c8c1ff44cd80a23f642da84cd02da1fcc77244cd80a213342da8551040a3f641ec8fe3010e3b9c261863b1dd2166c1f98e950b720f6492b8233025e0e0422e92208b7313fc77045519fb20f642a880870a8d16d68b084cc8a8f52e476f44cd8b2e01440708ed680a30144bfc8fd480a33f6426684c307b201442da85470c6618bc85545b587b21544ac4863b213635c46b690af1eea09741f9966109ea16d485188250aba610ca5d4547a162562485640519fb2133426183d900a218bcbd440519fb2133426183d90a8e154431d94b900a116d640c947f2625166e02783ed107a20ec40c8823070659f41d492d280a3165c01b83d91ace35a47b890a104ba0fcc27a92310aba08cc1e28381114e11743ca80508aa30f64bd4454787b252e484f453fb05a1572266c3d7244e3f520e8c3d92d4a485c44a98351926569429f8677107e07443cc87dd056659fa264c5d1045617da259c47928ed113605388171036208c41f8433b0a652ea120c19b044e17441209760881f4d0497493b887870e0c38e8816878318ec92a409d80660f7cad38bf907ea52740f381e9107a20ec49187e522aa022404e833d0f0e066c11385d1297a17e42fb86b90ce215444418007081e4c4a1dcc6332c85097e11e988f25f1097601983df107620fc8aa8799297d075e12e825f0f0905a60eb85b52355058631e925282bf057c0b4816502c229da06cc5d10336460440f88170fd21ed406c878486fb43c427b90f286f718cc0704379a86a5c4a15dc2bb037a5b321afc01106a609e219bc9e1227a53ba198c011256e529c3994305a9de46ac4f042c188da4b8215fc711097d0aa61b7878285070f64453951a83e713e4b9041f187b2322ca1b838c839316ac69b41aba43659820abc72123ed01a6a2a966e804b03ec7e540239f9e40140819028803f09243124019858219e2008c01900d200440d588db11de007c3ac88f30cf60aa414495dc803f0064034801111b625ac4774019803200440d583c306fa0dec39c87750ed6008c00f85770c420094158815704c21a1c0f888ef11ee36a419b81c906be0b9c0f986670d86235c17588cc83e70a446e593052c5507c62bb837d0b2e24dc0f981bd0ae1072640688b5102222940118337004a0ac400f81ab0032) (ReplayFast.packedGroup 6 0x45543e8915f046e092c1ab8177016e483400b8043008a4a7c0e191ab184618a205dc8d300a221c446b860d034e0a8c1ec9447107a20ec41f881910461e6428980bb1c310a8e28982a3021208acb3786e5040a20f441d88050bf645542a6915f0ada08dc134831304990a8eb37892b107a20ec41f881910461e64289860d034e246c05d82a292575abc01e89e30c1a20f441d883f1032208c3cc8513034e02ec704491b877a3624b5748d791a60f6402888d71e9a210691383bd265e03dc1018513005a246412a94f306ae077490680b7108205da0eec017008607740e148d7ad5e069c3068513107a20ec41f881910461e6405d8dee91a701447a49227077a32da438c871233a40da438d58700a2235c43888d312352466105824e90e321c489183d7007a59d488d88a50cf2419c89381310a3a5c8247ac4830bc60f2a46bcf4d2b0e3d3a438d587205101a6003806900a221c47a688d70a2623d481c48d78d864492438c0510cee21c428988d711eb5154ac848d78cee21c446588d384165abc41d915522c6457a465d46f1c3921c633b86c3205519debd28f4880d3001c1ec80510cee01a47908f3311963a8a034d1611e6e3c8c0348ea48d47467481446778cee01448ce903d2d5e20ec8aa93fd1e9d19de028919d225223247d544238dca307c46942a3a546383a003c051117a001c46b409185460a740a89246800f550c41e88192eb6550c41d860d0cee3a44aa1883d10320e0421188f51076208c8aa83d9007a42248af8039097e074c35188710122066c00346779dee176c33b48d791ae22f40288d23107645549fe8ebe91db5c5430a8ddc91af3a4445ec8bd11ae01444768919125a5db4495492d807a59d47f8492b807a59d4a37903129b2385a494c7b90fca037a48cc3d511da014448c86b90a3251bcb908e0d02624eb408b8fc092330f5403788971232045c9d6891ba8de386a48cc5192e4204c47e7490180de225c48048ed91da0144bb68f4091db0144a3788ed1e9d24162ed935c91df131480048ed87aa01bc44b94d922ea5fbc6ff48d791ae014447686c329f63d02476d76d1fed235e45e88ef007a23b481e8ff529ae235a480c51928de5c84729813120a523b6477805107da23b447b94d907520314691883d10762064411871d070254ec2298a9a91ef536470e43c387865ad2477c8ef1e9d23d6b4c954291e71534b9848ef91da53646f748eda8de0142475c51d0a0e4382473c485118b455441188a722be12fc29e82370aee524245ec8c5117921063e7884085970b2c24c48e3a822214a420c841288d23362ad88cc91c30454c3b48bdaf4a22f481390291fde5d8c108916291b7075c12048d78c2a4012469c6e5249d1a4e349869507111576391855d078a4cac2778437025e52ec8fd940e919f53d459b48bd80a222f4b57883d103251bc70691811c3517662ec87fc817700dc5f6967d00a602ec1c148bd80a222f4aa1883d103251bc8c08e7a918b5e94462438d907e1e6401b937507192336b4c96ae91975154a2348c580a22314a6c8e9f007a230479288c9a8aa550a1c6c83d10762064411838325a60e32462c05128de3852460c5db1d3e201cb3a883b1e3e322c33c851d1e4d15fe35f88ba8a9715fc2a548bda8de393245dd4f322ee0f2a45ac1af178919de4038e968a830e0c1c08677084a1502455c10901fa3882028c0511fb10b1e01e82c691531bc4a4d42d39b1259ba04fc785013e0b4a008c011193d200e0088802894b004425240af802202ba13cc01104f1128e00884a28167004405940a38022028a1c9c0110725229600893bc914300446c0489780224a2a448c0111891223e00893dc910700449be48758022562a436c01124651afe00886be90d70044a4a486980224e32432c01122e520460089146879700441e540278022009a406c7230a691f7696888bc83e7091c14f868b2b3501460f9816d03e6014407087dd0bb63cfc2fb863d1fce1904ab447f3985e42823eec1f301c23f948db8f3e8faf2ad467947918e0e1bb68e3883d191613d4a404613812a565a028c61303e605b402886ed01c21e441e98cf922ea15341c196b5104218f49309009045201da3c8c5db01c21e443eb89f5226a01dc114803d210e5f2c80084f909963bd40f847d781c2165c1018b81276257ec7b5854d0b3208a4633962116a606842c84791912e17dc4fa4787aafa2092376c0510406038401586ed0c663f92376c597155e0fb4b5a854d038a194c1d394a080a301443c38cff0bb61bb41e98cf926763914a17863d1c7d1e1e0288e431be646dc07041f383e63ab2163c23d0bae0b1a3bdd47d27751dde1018567260a093c63391648ebb109c1bf461383e63ab43098fd501c21d740b6477384464be23aed341104249842ab8d0b2d7e5ad4846863d19951c4640394688c271c4430947218aae1c66117878a8e230384b5f855726824ec441089f52e4e498426582331a164002376c0511c6a38ec0858b811be5184e839907902162e047b445f9a6825fb440b85a113d517de2ed8d891129170697c926d304515f6a65837e81b3089c06c41f383e60144a6b83d5244e382ca6c8fe31fae13147ea454f8c7219ba0f9cfd90bee184c01494b71e7e153cc3b81151f7e3f747f181f308e20f7c98987ab107a3f7c8af83c10afa08dc7f382030269))) (q (ReplayFast.packedGroup 6 0x2ec1ec896b12de52e4748803d11ca3c8c7b28eff0c2a3c942ed86790e223c9a472c96f12d6084405d8523129625c44b9851711ca225c75f4973842225bc4b5894b12e202ec48086791d8125c61e9838707861534c0f496f929a47f405d8eb892d702ec1ec9765230253ec31d88171036455441f8c8b09ea13fc4b5897112de251a4b8c0bb2eca18ec8c0881722aa206c41f8c8b09fe25aca7d915f0d7208dcc228f3a92df11e4108807b1d4e3aa496a8375308a48e4bbe895b265525ae75091491e5d25a631a8a5292cb038445e49619f7618d47dc495f952a1e0a4adc2430d525b0a4acd1fd1bc92556a5c8f20929f52e478f494d81763a424a5c0bb1d79251ea5c8e9e927702ec76049338dd21df2496c513020e5b42480c0bb1d7d23de31d9464917b02ec75d47d581763aba2fdd31724ed108e6ea80bb8176108c01685fa88471f54211838700e624b447b800701760f549d6894e8fab108c1c38073125a23dc00380bb07aa4eb401e948d1c3a00f4a4693691fed108e496890101760f5421187d52d3e3d3a3eac42301760f54496838700e623dc00388bd12024eb4bef90051f121f54701442381760e1c039892d11ee001c45e847f00a224041ea93ad007a59d4499969f08464da49a08aa91d0124ce1c38073125a23dc0038051007a59d445e80bb07aa4eb448097df08464da470d492d8176045c45e490180e60f641c388f72b12001a47bc0bb117a234e924800d07aa535c465c47f264d17eea0088bc884702ec48090dc817717ec05d86a30845124e29c8a3c8547043c99740bb884600b403983d9070e124c027932f29b2020407b83bd017617ec087805100d2144ca2385971076208c49995bb054640f22fdc423265e01cc1ec83870176043cac480688927108c03983d9070e124c47b80510bf6144c1f980bb1076455441188d3284e0f5c499941f2b76385c45288ca91ef108c997810f0175124e2118073070e23dc24985fa91ef4cbc08788bc91af5d647e6485588da13e4948959481e322dc0784423af4a3d2445e8073070e24b402880690846215446b83d7128e24ec47b494780e60e1c49680690846014442a88d707ae00f445e88a52cea409242ac3d9288e20f440c803d291a4d0401e9675117a3fd41eb8854927740ac999891a91ef00f4b3a948d21aa229486c48cd91ee40f242acff71fea22947f8442380e60e1c496806900a218e449d84232eca3fba211c8bd119a553441e892310aa179470688e1084524ee0398387125a24ec0344493aa9a20f440c863907b2124a49dd7032a9924b649688bd021e4e94bd29028925b5e9449648bd917a5fe405d48bd8176535c49d88bd1f8213147e1493b927622f44a3894b006e52347e8494b917a3f3c1c3894b00a222f405d83d500de225c8ba854d2dfe3f2a4a3c387129601444a380ba929722f405d946b1f9d24ee49d94d9117a3f3a49dce09117b02ec49d894b2ff2057403983d9070e562445e494b870e0144a9880ba92931314706493b9296252449d80bb07aa253470d8029010125367a783d921121eac3d691550f721e64413883b277256ec0b08ff5207a40fcae98089200a5bc4818494ba9b2252449d80bb129625344a7cdef291e3d424a6c3d500de225c8ba97ef1e95252e1f689490b2e53641c383ab1276057405d83d500de42243d691550f32209c41d95bb02c2252c5488e1c9297225c2ed949b19f2578c0a991a9167a40d24a4c0bb1276251e1c3815d00e65fe400347d58446155c3ea493b870e014449d80bb1283535ca35900492770e1c02880bb127651ac7a7493b81760e1c02882e7023a49c41ea83ed05a20ea49b5893b243a46a4512493ba8d640c249cd46b1c350b1e2bc82c6926f0254bb7492f8a2601422cec68f2cc102ee03983870b3a014403480bb1f923d2484481310f5a455457e8799104e20ec548891a817724bc03983870b3a01a402883d9288e20f4a138819017624cc49ac6390927154c249837e926724cca6c8f4e9267467470d40bb87b2511c41d882322aa144c0168597070e102cadd80bb1c124cbc91380f7077a0a8a497c92f1e9224bc03983870b3a01a40288fc921121eac40c93411fdd24be03983870b3a01a402883d9288e20f440c93411f82102c7a0459daf4a3d244979227077a00b4ace97a50b3a1b0c7e48fff205608ac16889fd05c24802497d7a50b3a24b67f794fb230240ac7a484cb0d724092495d29f2e151a5e2ed8233269d167634b86a30b391a5e2ce919d1f9e5f748028e590d2d1676bd290292f4a24ac1eb8fef1e922df41c1854d22ea1674815492b870e246c21683ed125600a4a6c959d1cb2401434b96831ec51a5e23881030d2e3d3a495c3a9084e28ea48dd02929b2385206fc13105a203ec06f4919821e4e2a3eac0370faa45fa477c22320f91f563cb87d520f9235e01e948d2252435c9a084cb04664472211c5131fea3fa431c85530845124e491849291a70f64039838700d20144a2394271c35124e2e8849326251d762a9875c90e30eec396814b09e521064778f848627120c1e540bb9ea242247e840698bf60c4c003806901763aec748966f1d2220ec8aa915f046e2462402c355284517ee003805100d202ecb994313800e01a475b80bb87b2014401688d30a26235c05d932f108203dc91383bd288e0a8e101883b108a) (q (ReplayFast.packedGroup 6 0x506050894d03e210a2050c94d03e207bc0e880bf01760f64050889507e60a1c31d84f50aba59bc79340a183e202ec75c8eb7107602fc0f7803707b207444a688232a7610dc2e894eb09ea12fc2bb915522be08dca07812f05a61c541c380510586028419e81d31086217441e892303e2183405d942b02821f1c4398ec10c761b6c3af94ad0be908ce93d83751d1212cc92b977d02921aa447f96c30b0a52420f7c1d100f601e405f838700a202ec1ec81ef03e208cc01582031d2200f411c82b108f2148c141863b1d810ac679785d125e218ec41e949d124608dcc189751200108e605c852f25ea334496a824322a64c2c90a93030226487a119c0bb070e01440f781f11bca148c05d80bf03de07c40e88de51ba611e405c8233050507c68fe894c83df07c40e88079070e014405d83d9129a00f411c8203056207bc79385d125e218ec41e949d124608dcc1897511dfd07be1ec80bb00f20e1c02880bf03a2253401e8239040607c415882cf0bca59bc2858843107621748aa882322be503ca9d84bf046e04bc19e80a1086e1a542bb983105a61c3c38a88b703de18ec36d89f914561d7c3b1825b0d42340a0f7c1d100f2069c1ec90090dca153cbac89f903de05043e287da859f3c7c797863b293a19bc11b983120010ac605f838700a20f6497a823722be1eb48aa8827107654ec1f9843709ea14fc143c0bb2cde3c7a11cc94d03e2074405f838700a202ec1ec8c7d18f2378c16785d10a1659bc41e884310761ff4a15885d22aa208c161846b1bae457ca07953b1bda051c11c823b086e028431d86db09e6050438a87c70ebe1d8c1588286846718ec6f641f183a202ec1ec91fd1d3e11b4b7241d1817e0e1c02880bb07b215040e881f10d863cac23c85230172229c4aa41f18bb60f4c320917483a3108c05f860d0176074466d8cdf1e4607c4b308c8b1e56144434d8f3883a3108c2a080bf01760f642ed81d1129e08cc40383810f2a20ecb3f845d1915074603c80bf0bb6108c0d381d10a8200f41c380510176132c1c1854d0c0a201c90087951076481c97f96611916079479085051e4e0dd43b497d50499108e05d84231d791a6e2a080bf070e0144161869a884702fc1c3805100f2108c388c5db29e606c2361d1fd0a8302fc1c3805100f2069c05d85410bb6328c0d88dd303a21f541e98cf926763aa431e8ea283e30f64a1381f08a8302ec752448f9d5604ec75c444f87a62412214c38700a202ec41d91551046503ca9d812f086e4b3475c42cf817625620f8c03700f2069c1ec883d107e2064227848f0f320e041c181f100a610a42128af2817f02ec75f80bf12961b0c4a640bf920217941878079034e0f642a08567017e0f4c1679571040a5cc4380936f28c61c440e8871d102e4ff41c087ad0842209cbdb94848e2301e40d380bb1d5218d40e842cf80f2159c05d83d92d165cc46e98ded27fa18d4ae440bf80f215042f281a70e221f5405f967f03a21c7440b883b059e0e023eac0bb2f4a3a7a388c0790eee108a2ecc5171e4d150605d8541291e3a8c05f97ad2cfe622ca9c845d2849150603c80bb07da0e1c2a08b631bce00ac101892a8a8301e405d83ed070e15e41d38541236e374a2a0c02b155e2902247c819089e0e042a0848f0ff90c4e2ef831280f3001c03c87d488af106422244558c7a4932227c46f0bb1001e38880070b2e0f641f6838726820e9c40b881b104620fca9d83f308aa115c2278a451372576451d48db8a2e576a388c0bb00f23a42169c4f3078a18a2161c529171d02e692b84b3025e10dc161940e80f3239438885db11b60b4c05c83d911b623b447287110bb601e486a8679100e51a486d407991ca1c442ed88db0172001c1ec83d32bc6254433c88a52f96201c114879d107601e4abd80ff20a9254647680b91fe11c4646d8007236e1c42472c007017223947fa48eda3fa236a472c3d90c7208b4a1648db81723d02388c0b91fed1ae607f90008be3091415291532d351336a529456878708bc12f438d8a5e431a12fc5db19f2578c80440b9800e02261129394800f259438886b9009e0e1c070800702ba0f641f688e5011202e44a6825f0be20ea411985db071a0e044038c8b0f2a1174b3f425f81c20e1c00386b911ca02e446d894c817300dc4a683c3017e014c0d6825e811302ec1ec88ed011202e42669770811323b405d83d90a4625442668f3701122e3c4aad4691e71254601b80bb07b22544bd6957b1d51254675f92ef1d4a036474948ed817653ec75e45f181760f646708ce50be23c9246dc52308f202ec1ec88db1d8255ec453883a91b702ec1ec80891d7d02fe3ca87990e3a5cd205cc0bb006e0f646508ea51d3e142ca6f8bed107a20ec41f80bf01721f943cc805303ce236a0d5c1ab1e4d239635c80e1017647d475c471181c21f5235cc0bb0d72038475746b9870e038400380bb0e22239479480bb07b24a544aa80bb0d723cc41e996bd303a23b479985db112e2294900899911aa0b4476848ed807a185235cc0bb29f61ae479948e5817647f494a4711870e0384003871101760f64472896b1bd2374c47694b91bc523b605d83ed070e5af44768deb0bb6225c900961b13320ea44a848ed807a02ec1e1854d11d925ae47280bb29f637ac35c8dd291cb02ec6f291fd1ba51c461c380e1000e) (ReplayFast.packedGroup 6 0x1e4636c8ec48f0f3ac475784ff27260e0440e91831d6e3aec23695732cca155c0cd830a8c2319dcb5195692bfe18423b4c2252dcd1b4e02986ed00a6402c2ed86d32bc6014c75987651fe63dfc85a83df045245bca1684f50c7a11cc8644765844a1c769ca80e08da71b4c02986ed8b2e038475946d9820608e2369c0530da6402a2d2c36b0b491b4e75986d31efe5a0c86046d3844a01dc3d0881b26823e6cb4190f88d8718f4a16469ba356189a34bc05320151a563eb966e8d27080c01581dd308d19fe122872506ce41b233cc2670b3119c61b59569037a19c233bc24506ca0942338c5db2ad21bf41ff832d064e1c7cb64466f88e22512328c10b0ab919062ed84e5079518461b595690dfa5b1c2ffd6cb2e5917de08581011ead17c69688095004d169608885a48b8f171c2da8f408b8f2ba47a145b5844a15722d2c2430be116661e98113119515762ab878a88c30dbc29943878dfa331a169c0e11ba50a46302947d287509ee75b8eab047311c42dc4141842245b403692d50b8e0304061915311fe1f72029c141233a05041eb806f00d2176c11c805328d6578c43597df1ffa3d1c03482d284730a440a083d7293601bc8ba868300f6176c2af857f29b201a41c383a90472578cab7944b0a6a10b49169705180508e611c814107ae526c03791750d0601ec2ed855f0afe157429a80691ffa53641c383a904f610b406297051726300c5df8a9705f62f7cb148461181508e62ae8069007a0504a6c8239203205049d2810f01ee0f5ca4d806f22ea1a0c03d85db0abe15fc2a680690b6a16640f294568b33176cb7985ff0f9115760348ffd02820f5ca4d806f22ea1a0c03d85db0abe15fca3597df05a70b4c3d587b91fb6406cb788fc6886710cc07a41418aba0502169d40f099201a416990948abb176c2ae95e30b3103c624280f1284516662de80528b0b1424b9f455d80d2176c75a8d8300ee1e744038f468a9f454c036454182063b2a29fc8f523ee45d2265c3d304f61a3438084bc899304e48f344c381fe3f1a225c54d089d10a6059844a884716dc552440d91ea22ea19eccf328e23efa078c12d01e10b4e01e8069278a422482f4053881a03841698291070e0eac01e80691c26108c3088795102e014c1c181e50a9a0714afb94ee85a71034070840d052201a4214871105a61eac8af823729a6360c19e807685a701a440c82d2886722dca1144298bb601a46dc867100e910361488069081a4074034842300d2467475a44239fda4da4709440d80d2536475a433d8f42206c169d3411fd90b3eb6382c3aef2122c3288570857f1ca438f8536856b228419842b18ed65262148c0691e8d0a1e11b935885070ffcb6381370e650a065698acf0b4a2b5211cc0691c2505060348eb4826f0a648d58962814318e4c3340799c1e042c70a4069814201e41ec8141026e01a2050c07907b2050403480a10f3e01dcc28807900d220641c1854d04720f4ca3e95ef09ea5eb464541418f2e209441e84332cfd028603482390f2205b203cc06902da01a403c823902821bb41e986fb01c246dc70e806901c205048ba85f70d2e153431e80a11d0901e603c8069010e050470d4079847201a4070807900d21bb437d8141050250bc319863d1d1d0a0603481410f2208a46fb407980d21bb437d83d3028201e42ed917526761534b5a8e070c7a380211cc677047201a41ec84c301c2509c140917113061e542cc82b485030afc2d3878683ab064c0cb81d504a108e6bd281411c2907c633f84f0828301a40b6814103e201a43c880e10c6646dc6a4942e83e3050403480e1236e3d241ec86332fa10506034816d028201e4b458203005601a41f683870f221bb4380970b002e070c0f7d1db2b3105060a081ef00f2080c015806907da0e1c05f80510eee5c2c00b8079040600ac03497e101c218f4b51945727ad07be0f7807907a645d42a685db2bc65a2c03483ed070e07c4028810504be400c31e96b483df0e1c03c80690e2201440838f49007a0384b3a85f7204a18f433c902c828305040348b811ea105060a083d322ea15340f741f1840600ac0d8970b05224e720f7d3b100d105060a08b8100d105061c380790e2201447a48ae500d102fe083902a817708a450440a189960e0a034c069129a232405040b987a631da034c90112de05044a680690172252c05d863b127502ee03c8141129a01a405c894b007a11e426080bb01420f641fa949d050620f441d823709ea4554411940f211254ec25f812f086e15dc1698715117a081440385cb0ffa0f641fa883b10461a4c421885d107a206405d860d00d2123449d93f5081a1d8c3b286d90da620c4140845106fd02ee4a6803d014202ec05f96751d7102fe1f680bb0282165c4a68069017202fc1c3977683a7154c26441d18e7214ea0a0c94d0bb632dc05040698282253401e83870142057403480bb291a3afa0a0c94d007a0e1c050815d00d202ec1f681412cea07447918f1f2a9a2bf441d813111ce3b320e8c0a1129a00f405d96751d7202840ae894d07b2511c41d8823097e15dca9d843722aa457c11b803d081602ec0a083ed2922231429e848529d6174476941418282253401e80a1017623020a0c0a107b2511c41d8611129902fe31c863d1e71028605d80bf03a225340508141112a18ec4b780b91d81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e3407b8ea90fd21b4436f82211d320b341b4832880af07ac9b493410aae3a8440f882110361f643cd883f00ae1f34754820d070e3a641119438841b02f474a41e7809237520d4c04900a63acc0f3804900a63acc07081a9041a014c9b48f44841b014c71186951bf106a60d4805303ce014c07093410aae206c9d8883f020e1f34028820d26d23e649778f9e841b399c9778e6a8353014c0d481e79cca613c7cb41a98c22038209fc13b09f2514209ec03309f25984a28883d107e04f409f88190f320e041c19207084a07a40f381a928810126a6c82910b8e35441068049089624fc40a471d9e2e1a8478e444b88960a442e38d51041a52a47f68eb5127e3ff46c1871d0aba3e8a38ed5350f3a1edc3d287e90aba037c8304719826204e47e546c3ade25fac3dd4697aa8a1f4a2e3d4d9041a0a44a5485c721963c4c04491068b8f112c10682912952171c9f38f168b8f112c10685c70d2e4a3c77745c7841a171a34bc5572762083475a45c7820e3ad2225c20d00923f6a147c28f1ff90836a6c820c85c704c409c90508433135c11b8715284508361488049041a0864171893f2952354422585c71fe63d847c98b2b2a9e08bc3d2879d0fd21edcadf45c78b8e3d5434b8f568b8f03e4aa793b119f21e7c2ab883d02c23e32225cf691eea3efc9a0882124c2570449f8f6a85c73a4410cc291041a3544a5480490bb60f7c10c82e30896171caf183df217228222e3d6fd0e0a45bc28b90ae8897225c1ef8a5b127e08d42258d970176412a225c3df046a4764361908285c70864148820d1aa20b8c07085db2bc608d422580f9286a33e447595388897412c8288105286a54fa171c219052208346a894a900923efc1718ff3214624fc7df908b16561c62171c5db2bc608d483d907301fe557403a423599f207ea10cc291041a3544a5480490896225c10c8ebb127e0f7c11a8ec51dd6589c07d82d11a4620f441d87b922aa036c00094488433225c7df8ed71dc6155c9a0819b11d2207cb63893f0fd20b8c76c822305a208644a982370c7a5c04774444b852208346a894a90092054c38e85c71e522dcc28389e50a76112cb7f45c780920a44a54820d1aa21c7449f87691de63b142e38eea8ed30f7c2ab96ff2d4a18f467c8f2e8e3b3b5c7718ee12682206c41f880b19f23ba238cd55d2b81083614894a9041a1c6438e98591f0602247d4471d841a3a4238cc291041a52a40248f691d2a02247ba46d387b65222106c29129520834b4186d301c208d47f746d39de208d47904697820a1c82328cef326823ca2106c3df052252a40248651041a5a0c83c909b0aae4d04b52881b0c7a20fc85083f306da1bf439184f50efd19fe8628a950ef90836b4190792136421c1068ede8ca3012414894a92d0641e484d985f21311846abf934085230a4434b45f782b24892148d4d90521169628e850722010a462d2859700a60a440708eec8523014c02485db0522578c2fb8e9b0ed23e5a2fbc5f7044a5a0c78345f787be0144b4185f68523014c02485a50b2e0a440708e9a8bef282478345c781f622cca1f45a58092014c7f5900b29b2014c2d282251d65169602894d900a61c7474d8f0b046b146411a429180a601447f5829107be28247594291844a51ea024d4d90091050e883911524de4432024c143127e0122106c557045e462a024c0491ffa1b4c0a18d5129523ad42618d83203a15747f641438da6050c2e385db29a65a8c03d94f30cee090c10688ad22a616943c382908b8f52a4308428f845e19420a1c0491d6a03846c18ffd14be5e0480c4049828624fc02441a59d463a5c7508ea902b7155cb4c880a809301240d286d3028635442e380e080931b4ca5481a51d463a5c9a0881b107e050c6a885e5061e01240ad8ec110163a820d2c143127e1b4c2f2830f028601241ef8d512952056c0d280e103f63fc47b6980083f71f149ca41a59d5e3aec2ab81fb2d49012602385db112e49ec00d800b003a06940608149009106966a394f3115a4aec47f986482b7113c29786fb06ea056c3c1828f0cfa1ac20adc44f0a5e1bec1ba867f0f06056c33e8ab32605050e0a185e5061e0694369423988be292a0d2d4a90bb6534cb5194f30cee090c8a988ad0f0e5a8c1b58611233214cc0ca842d016229420a1c1a502861f1c07082391f063d747c885b58aae03fc38c42398bee03842da82391ea91f1eb4180e123a24ec42ab8fee82871b4c0d2814301c23d245188f410ca23d0a3d6c10b2da1050e0a1968301c21eb47f787c587be155c1178d212d491eb61ef916f0a2e40b20a1c5e5061e050a3c8d6831e4106962f2830f0da6176ca7981a529a65a8c33b8243041a22b48a985a50f0e19dcb5186d32952184414847878bb653cc25781490886162430f804909e6006c1dd972b0e061032148d4a923320dac2998195085a58cc55241a58da606941d883db07be3a8474c8e9f084e142cab986d10dbe09ee0658ea8834b06941488c2504f50a46a548eb925de3adcbe88ebb03f718f476041a5a9521e1c0d281fb0f5a088c3c88ef083f719dc1ba9457041a2a4c8da812b05e63ac20d2d4a90f0e179418781431d5e088c3d6414380e219dc2ed94f32952011ca2b81fb115a050c04982912d8e069416f9121004e5cac02f86f52b5a1624c0d47ad9e023bfc804863d2fa1) (ReplayFast.packedGroup 6 0x13e4843442f8bb653cc161824510090b0eb6180b5a78e0e5a02bc88f2da61812024ce1f0fe5001605a80532016015c0248004856b04fc1458343238a0cb209fc32b06520ae48e2404980f604fa002c05700de0f5c8be80490bb615fc2c18cfd12c60014ab791750586622415a85650a7e120498e842f1aaa16ec552457d884e15f2002c0b51ffa015c03783d722fa15fc2ed94f326e608dc2359175293601ec29f85650abe1b449d2936701ee0014bed90ca800b5f6c82e8fa1220a088c002457f809202d42bf8e128d9b2d445ab82fb16a916963d4808a8aff02d47f680b50afe4da480e457f9e8e02d6024857f00a6384405a80570afe014c2d2464388fe0f2a2d2c5db2bc601bc44b946b2fbe014467c85a50e1a3d1426494508aff015c2f2830f027e02d212dd53f2a325bc209fc06f07ae45f444b85db293653cc67c92bd0b122f9205ac053016a3fac05a805704b601bc1eb917d08d61794187944b293604fc2bf86d1001258ec07b86431fdd096e05a805304b63faa167c6cd05bd096e2f2830f00ae096c02b806f07ae45f42f2830f0bb60b3c2c182c329e633f48ba949b0fbe1db4b6042cf80ae02d403783d722fa11ac9d29175293603dc2a682cf0da2043c32190d52dfe41e2321cfd5240a3d0205ac76500ae179418780b50c8614fc1eb85db00de0124029944b22ea0ffc02883ab114240342898a3c8aff0f5c2ed806f0796526c381857f0b126154a8847658bca0c3c32180570eca14fe1eb85db00de0f2c24094f30a7d1d9602b83d70bb601bc32183cb11ea02d42f2830f0092526c38188bb0b12188427383af0729190e3218057016a014c1eb944b22ea01442a696ff201d190e02b813f01690b0e2ed858317c904fe03783d722fa55bc2ed917529362f9438185830b1215c205ac0b5027e014c0248e10827f17941878057027e096e1eb85db00de0f2c47a94f3058504fe02980b500ae0f5c8ba854d027e3e5c5be8382827f015c1eb949b00a602d409f86432352088c4fe825b1e8a403c695813c8e1b3e64a29905a8d2f00ccb3a464380ae0f5ca4d86d100a602d409f864318f60142321d25f0212144c80795552cad04fe8728f8f2002363c6c6813d827e04f2320c8b72c260b7a308c1091c1513c60a5872d09e10b0e32082c2889714d4c0b42c38c0e478cb95420d853e111c63240b580ae012405a85e5061e4e9407b806f0bb653cc1eb917d2e561afc30386830e1a1904106848b0832153423582c326e6160c11b839d00620e0c40b91552a4216e46fe420d81ee0f5c235810f0c0e15341068e772dfe38ea106c7c90353144cbce40b580ae4e9407b80570bca0c3c03785db29e60f5c8be972b0d7e181c341870d0c8215340d482c309164dcc2c187df083210541228cfd0b760e741588031016a029a0d4c3d70bb6181c2a68383102e455440f87d90bca0c3c03794f322fa5cac35f86830e1a1904243936723ee1514311823703520fbc7d488ef1f2106a61c1881d23061b44321902f26d23d2a069c3552931015e06980571fd9034e02b80532016015c2ed81a90b0633f44b1861119823a740698d510eca3b2c009801d13320e748de893f08963ff478a82d10419034e30880571e2601246f08e9d006606a49b982370336482440f88170fd245543c2869726723b74019950b01160ecc1f482211e2a0b340698d4b1d951a5e02b86111e26184402b81a91ffa088c0248de11d3a00cc9b982372412207c40b87e922aa456234ac031073918462de81a88b0b4d9c8be444d93f627f417489fe867716243104235a932508a0d9c19b06760b4422641a980ae3ad41c3804900ae0224738405780a606a47f581a91d5e16f40d480491c1a015c0d4893f1aa20f4c2ed949b22ea1c042a6857107064ec42a288170c46455411b83ef1eaa03fc7be41a98092014c0d481b31bbe16f411a43c3827204142c24235809206a402981b31bbe015c49f8e69046a37e2106c13b1241079e0718001011d06ce0d481e700ae35440d48049127e038411a93411be237dc41092612b8106a60d4805307863aca0d4c3c300ae06cc2c185e5061e33f42ed89630eca004c1ce8437003a1c549b982371aa224fc225861107b6083401981a8841b0f6c749847509fe0832308cea120023b3c019899103360b449f99520836706cc1e180571aa224fc3b48ed127fe3a8a0d9c3c300ae01242f2830f127e1e1c0f581b307be00cc903879522aa022c11b86951d7106ce6a88ea11d323a4c30886950336088c168854d046e1a5c0d94787927e35442f2830f1e523b4478088970d2a0b44af288d48ed307ac9a08557103e260c3ec8e9904460cea1e1c3c300ad1d962ed94f307a60f2c43a9517089d1a563088897002611e42ed94f307a6508c31187290b12171c3808689075e12d427083968c23225c00e80130bb653cc1e986030e021bbc60085c78cce10f42a5c3af072d112e2ed94f326e6160c1228cfd095e0e7439481fd11fe10f48fb85c30a9648ea1e1c0e103d64d042ab941d10360f0c41f845480af015c7f780572d063d02212c03323162a3c49340578eca015a1c3d14b01c10a461ef95e8841b527c1f941a9aa4245549e940579d6e06a42f2830f0bb653cc0f396dd00ae5a0c7508ea3247e160c4a382370486091467e84af07664824285842702c6066c39182a5103e)) (q (ReplayFast.packedGroup 6 0x647fe85db29e601ec302826d2956071441a812b115e0bcc1ba82492846191ca4c40f1825a03c2197d3b106fe3c4c78a934b1db903c6078800510161f143024277a6ce03ba0c8c2030ef503c640480190f763ff202bc1cb01e5006602b812b01e2001400c824506ca1f4ca1188b704ed006602b8c25000a00640788711032206f432987fd055b0ebc565419180ae00145498191184a00642b580f10e22176ca79807b04ee0dd41b88665278e1ea443942778322015c6128005003215ac07887110bb653cc03d82f3303a09dc10082ad0d5a0cba13bc0050e22176ca79807b049a08dc7a187d50fe60f7c27a83f50c7a402406584e526561ba421e95968323015c6128005003215ac07887110b3a06f48ed922304ee093490f8237032213d41d787f315ea2b741758afa8b3b03c402b8c250b5609141b29423116e16722d5c05701e2006461280050ad61c442ed94f300f62a4c2d5881506e219949e38873037206fc457824928465264af9883090e721cc447c60104c6478c35f8875803a070a439c87305ef0bdc5718ad715b121ce804981d0c7a2b441278b290c3e2c7240acc250b3b0bcc8008f431ffe16747e145ab80ae001454980f10e22176ca79807b184e0dd4179900110e6205410088af278e16aa439c0f106ea0064002871100ae176ca79807b2be6205410081b9037e22bc9e388318166152a40acc25049a08dc3f984f91ffd006602b812b000a181400c880b8d0e476cab296d28faf1c8c29487808033006402b80050c0a46a407887110bb653cc03d94ab038a080461282ad13520cbc1b287a9915e191e221854a865f0bcc80483af0fad0ab62ed86470a520dd468288ae8033015c0028605235203c40ae812b184a202c3d4832f048a0d94a1182f30e4a01fc80480190c7a607200ccae116522bbc5908aff055a0062405cc250256194cb698201050220160708eba8faf2c1c57d875916111ea602b8c250256001430291a901e21c442ed94f300f6309ca5581c5115e16aca4c862504920bcc4e890088b5701ec37a86e90b4f199c220854a8897040c76a42818502112c2d597f488972ca42d38b2281e3015c03d8005184e176c76181290afe2a4c078856b08961ea40158047040610b43eb938903864844329920b23b64f241268165081a223c1dd8c9b2f261e123ebc5db29e6008400e840d07761804bca97a08f53015c0948ec30e19112e07880570afe112c329920b24621ea20b2c8f9122e24544838909121616ac0b28b2488972a4c0948ec3246210b429a8b0d15be2bb42138ffe885f054c0948ec3000a1f1422540f18afe015c2ed94f300f60014a3e80f1085e1f5c10088af088612bc279861f0e460ddc12847d7800a5cf430247858c420e3c279467594e62b0422f8ac6885f0014302857f00f648440a896d3053e07142178203075d03c6002860502523b0c0a980f104025b4c225c9c90f76400476384c902663d5a078c1291d8607143298687244648c422540578bb653cc03d8005184e015c452848501e24bbc0a3826d0ad6180418481cb04ce194c8ed87290b1e188436784f3201203a41c78c210fad0c260a3848500e253cc077981b116e1904ae182db03120b1632a825484db176ca79872b0fa609b2078c057090a22942ed94f300f6001409683090ad618045e487290d9e03c40e580eb0ca6476cae1877d0a7903c6002807b025a0c243e2800500ae03c42ed94f3025a121403d830917921ca468780ef029a0a940388655114a1804404825510ee0b1433a477b80564ac233ac7bb13b6277c4ee874d20110c263bd87c70395053e3c295250cea2eec1788bd281e309140a780f080af01ec0028057061210ce3e984328ffb03845b147dda7621f723f9cf430faa54e23efcb2d15a2453c3eecf2f2d623c9a3ebcb0b15ba0c0c57d47d385161e1cb6981bd0c0910ce2ed94f30f8a09b6302947d23da09b412a430980ae176ca79807b000a309c0e5872b0ad64d9c219800500f6015c39581cb00e2176ca7983090cab08049e388108613176c0388005184e01eca7980570e5615ac9b380110396195438887d728ae09540c483af245a0c223e4c7d30f924ec478f430997822e541848c1a8faf4004a2b8255201219940c48505075e305c60d874d18311f5641e883b0f3e4554a90803300ea3772395c1cb0bb653cc302947d038a09b4219c245028a10ca136c8af106a09b20e5c5db29e600340108093012e070c0e59597040222bc47f872a8cab015c00285db29e601ec613877b0ad64d9c5e4959f01e622dc16d8d0f0caa22bcb5d47d38a0a13e43e6d3b11e4d1f26288903480af001409680570f8a1f1e302877b2da608049b747c58ad606f48ed82548ef71dec3024057825a202402b87bb939615fc4e6830905e2277c41a89ce8f0f09143c3478586ae5acca924769875e096229fca1d140a0c241788a57106a289a12cca0114360c241788a47106a289202bc071000a400429f87690f0a011c101812d04b2194c3d4920b057a4dbc02b47a9825a2024225c42d0a6a2c3458d845f14ed0966002802b040601c42ed94f300f6309cacd81c5038615ac01093672aa603cc0778bc902b20d3432e86552d860964052844a8f0f508c1a4824c8f0b37dc6ee8e351732396a3b4c04f0ecb2024096870d875e274a2bfc24528460d24128453f8a0e) (q (ReplayFast.packedGroup 6 0x46ea033c047086600ac033806304d206048a9878509c23192072c0130152001438880e50776080c0c84317888602546a74191808e00ac03180c701d3110caad40e5800a006400980a90e2200ac023860107ae15ac613820704de4a941968327085a039409295c32ada46ea054c01901d202a423085348153001400c8013058a03a41b6922d039615ac358802b008e48d41eb83bb077e10cc613842d0322237c05180c7004202a418b80ef30f22c5a0c8c0050322004a16cc0c10d16566c8a942c581d20da400c426798b2167462d40e9800a006400980470c020f5c1df81cb04aa06f44088327065a03a409241cb800a1c4400940f181e21cb427940b5889a02d43a9875914d902d651a874d146d02ae24086c0803f224c8cc81c48027007c00c8005184e176c03d94f30026001400f807b04ce02ac2ed94f30032309c0e595690c0a5bd438186f10cce10f429e8871075e02d20e5c3bf000a007c03d82670156006430082d903960db429e41cb80f6001412a82c5037a0cb40e5812485b301ec00283af05b2508c12781bd069d0b661b585db29e60954ab381bf03720e5a133c5db29e601bc1eb917d11ea1fd48ba40ab8032007c2ed94f300f6001461380ab002722a48ba95970ad610f420680130a9502ae0028019003e01ec2bf85db29e6309c05586052dea1c0c37893c70b8d02ae0028019003e01ec2bf83bf0bb653cc613856b01560da416c83910e52199c133843d0caa345430f824e872353cc68798092b850b66002801f003201ec16c9879024a1c32055c00500f615fc1dd83bf0bb653cc12a82c5037e06e445780ab016613b216cc3bb0bb653cc61382d90c0a5bd438186f10cce10f463284ed09e244e216cc5db29e6309c2b586010722352cb3b82d904cd0e461dd94f30722343cae184eb01e2559cb61439186d61cb4394834f05ca199c0de8329087a05ec27640adb0f2276200fc0ad000a006400f92f3184e176c8ba949b06d601eca79854d0ad60c8422d85390b0a4ea4c3c89db0be627743ab89d8815b006400f92f30a6600148ce80ac84c3098427d901a84c314746178505213102b60028c270bb653cc03d801f22ea15ac2c2801925e609841c886c90bb600149799175293603dc20e8c2729e601ec2b58585015a1d2a20ed499239a231c3c34391803e45d42a6801925e60e442f942c58bb653cc03d80050afe0b121c8c00500f6176ca79801f22ea0064454959704c21d6c8be841d25e62f94a4d83912036169c27dc4fb2031169e2d3874a872315343e4875b0e9652643c38811100a0e444514261800a007c8ba856b00324bcc355401f8032007c37e82610b4f15fca4c43259126483c0e242618bb6007c3128d0f29e6006430086f10e06001461396f5048a01ec9e385a7054902b688986c90a220c9200fc3bb077e001400c85db29e6181400f826104de06ec0e0872b062a09f49e380270e8a53cc13e93c706da61fc32e854b015a111a3a2c5db29e6343c367861305491cae00280190c0a007c0e081bb037a09bc13085db29e60efc395824a8e7f17cc364d86f1fa5012e62e8c5b0e7e2fc200fc005003218142ed94f307ae0efc03d804b0e8a15fc32a88af03960254092959706560cb4364801e8e8b00140258201003218140dc81bf00f6176ca7983bf069e1894395c3af072d0d3e1b58327069e1b242d54397848a23fc9e380b3072d17fe3ab874714dd16ae1b585fe80970ebc00280190b561e1c03d86050ad6176ca7983d7184e5a8c12a853506d20db4025922d062e09dcc3c8b04862f049418b981a803300148ce801886130c245f142e997122dfc1748b84809301248114713885a244a34ec783101a1df2323c047086601c498c85848be71f7481145ab801a5d4a2cec73b18b91616038858486230c442ce87590e9229ba2ceca670e8a29aa226ca6914ce1d3c51942ff8e9e17ca17acc2120110bce17f844c831f290c0c78a3e85870bcc5e88bb905ea2fea025c04b0585150645b9613152514fe671853f18be1d645fa453f8ea61d443a68bf289cb1cf43a88bf688972c2c5758afa85ef120cbca4057a012015c17b44338d3a5c321aac93326be1df217fc2ff05e2286217fca1705f6288a177c2ef178e2f6a177c2ef05fe0bd45e742ef97620bbc5db4311946628d43a08a3886130bec1758bb28287050c78b42f396762f2c1748bdc855b1e0c38f935e84db41245989059020243aa0a4c1491ff909a6078872d0f0903c61aa83510c49015e02b844b1e4d015e08580ff20d5006602b800501e201ec00c8433025508d61d789e0803300647fe92ab00ae194c00280f10e2208d40de82ad203908d632982691ffa18143e386d12da6309410082811e2e0c44830417b82f609520a4d8410a823c4a075c0e11e2d015e07880191ffa176ca79807b000a309c02b824506ca508c1aa88b705e604ac0e5872b0ad6606a02bc00501e200647fe85db29e601ec613826d0ad6015c095807103964d9c32a917d06120954a2b8189245a14fa02bc0051ffa01ec02b84e5106a16ac179824906ea26c4a1140578bb653cc02b88350b560bcc457824906ea052411a40578bb657ccb9580eb05ee015c61240eba9e622dc54980eb1a1e1954b5d871289cb5cac2ce84e5184916ae41a888f06ea0bca2ced72b05ee2a4c272c1cb01dd09b600280f10e22) (ReplayFast.packedGroup 6 0x14c009806700360394a4c81cd02d2092431341cd802617940298067003606c422d81cc836300148ce81b100a6004c0028239040658840e281db11262db40324239802600140d883ab00a601940ef85e500ce006c8e5818e83bf071444994ee8363014c009800503be080c1268243074e06c2103cd991b3e5bfc6b041b1840653640d841df800a077c00985e500a6019c00d91cb233a01941d5801302d207de5218a450b3e29020efc053002600148ce83ab03bd064617486cd061216845eb82f11785019e1878d948037004c2ed801b00ce1c8c1ff860480cf526c3028005077e006c00981650e5a1a640fb87292b2e019c0c885630056176c078862303b607840e184a3074e4f220fbd49b000a004c0c881f707ae212402981cc83ef176c12481f526ee18120c8c01b002600142ed81910e464a9c3bf877d07fe343c31085212bee61a4ab485910c9e0e9c5598aab1b161d920c8c60500260e9c0c841f18bb601bc1eb840c83bf093412181b1a3260c1403241918322004c02982c9016a405a0c8c6052326526c1eb801300a6019412682430609039614c8349068a1a6a057c3c7083d019e0158207037217c4bb7401b800a006c2ed94f3002602bc015820300ce03941b980f10c46076c9c440e5800a004c00d86052936059403388b70bb653cc05781b104060f5c2a68cf900a6093430f8019029e194c404812d15a24042033c0050036176ca7980af0362080c3028013293605941eb8cf900a604d430f80670ede59e41d38c1524620df2057c0050036176ca7986050026526c0b2871f2b2e04dc1eb83bf2e5633e402980e5032222dc05782550ee207361d5866300c902be00281bf037222bc057974d085d06462ed94f329360f5c1df86050a9a5cac0028cf90026014c1b68255037e06e445781bd01660254196841f01ee10840c840e5800a004c00d8605293605940e688b700a60f5c03283750756153467c80e5003257dc05441cd80a6004c2ed80050036526c1eb806506ea0eac3028165026e19c41a7824b048657dc18241cb805624aa0e4c02b053e0a340fb959b0d164c2a0c8c385065e3c245b28f0682cb176c1ff40e9a33a0012073c195032e039c09540e5864e053c00c401b8026001402985db293618141e994f30a9a158c2b583ff239a03940158203036214e4024801b01d203c431181db0b2207840e1829f074e1a2c9e440f1800a004c34940e98a7e43dc055d0fd2d62440200dc8930cca006c05540e58026176c30283ff026e1ccc32e949b07a60eac29991930fde48b42228c031832114460840ad84b20062055c327003102a60a78bd9037a2d7c12681df060901960708f0a8037224c332814e80333ff487296b12001004e00285e5002600644f9858319fa1af42ed896329e6159c613801b095e1c8c0e685c326e219ecaa38aa70ccd006e2ed858312c633f4a79856726e6309ca4c82b10d021db4bea82ad041207342208d148033004cab880048027006402d801300ca225c00c800501561becb0887071aa246a43778701003611e40238433184e199c21e93df095613b4056921107c602a2056c5db00ca00640238433002602ac3778701000a309c333843d08f2225c00d93df095603c42768c650056454cb7780628157004c1e9949a81531d6cb6988d120110296370802b2711019600c80470866001401580131aa20f4c61385db29b224fc10194b10362526c032857f0a8233e40a992bd293214ecbf8801d12da097c9c4802b003a070c15e812311f605947df80ff1dd101961e985db127e45d4a79827d19f215ac1bb820100c9006600c801307a645d2032cc2705120ae423e984d001621d200cc0050ad6004c613801900ca01ec23e4065875e004c46e984c8033176ca794013800a0064009802b008e10cc03281cb014a02a410185db038a4dbc8f68315085a5b6c17b93df0ff502a600295690a7a00acb9d80470866309c054872d015602b4333843d2b9d02b61388703064e0d34c3640a9800a55a429e80a9040e00acb9d8c67008e10cc61382a50c0a1c0c378866709020c5a054c00500565cec0238c272d9e07141388063018e484c22181f101d1029600c80652ad2072c024853900260394052829b015a29540c880612ca6111c20980a88323006403295690396012424940ad814a0a2c14d81cb0026011c002802b2f0d029600280130406001400c80652ad2072c0248539002600acb9d8c67008e10cc61396cf038a4dbc152827129b2018c0528605064609dc05640e5800a00640329569003d02ae2ed86f105ae0bda054ca55047226f2032c013008e10cc002802b0032309c2b5806525e6191c0e580e5232614f410185db211e02acaa9801d00de070cc3c80a9063a1c4a072c0050026080c072404984c201220bec4c91eb63dba072c005003201949798013005648b42b580e50cca072c29c8c270c8e013c0d394d91152526cc3f8321085a61e45668b1916ea2c7c58d874103910396009825504060012054d2f30bb6423c0559553003a070c21686090eb60c8c364891280cb00142b58013008e00ac00c83bf0776180491a80a901ca019429e82c50d62019e1b6869c80cb15ac02384330056309c2ed806704fa0b640c1806500c61e14408976f0e52184a033c047086600ac03381bd10220c9c196818702fa01943c28269126e)))) (q (q (ReplayFast.packedGroup 6 0x45040d5414f80ae098c0a481bd0e0e00140a7845b03762cb41d781c12d0a07da0e0c37113c215d49c4414f80ae05240a78707037a402400280ab165a070415d82f283835664002824d075e09620dec057037a116c0e580b3038203ac1d7818e838302cc0e041cb80ae06f422d836502921c1c0028263037607047fe81cb04ea1da20e5c0eb075e198a0ddc365040606ec150824e838300140529804837b015c00291f101560c420d5c3af110d05fe1268be92d41053e38386ef2352053c41a4149837a05fc02b80050356070405981cd029102ce10180b3039507360d58371063200145968269037e092450a8a0b042e28a20dfc1c50d0e5a820ddc36506e206ea0d5c0052b3202ac0a48b2d04d207040d581c5039a06fa0d5c1e505ea0a04ac6883d0f3e01d40d58f2e838315340e041bd82fe0dacacc8057000a02ac0a48b2d037a09a413b81e50502563441d883f04ce1e649038f5285033ef4ad38e8e84ef51f437881c526de0c6c32c80f30d920a02134c6332081052688c911502923e920dec54d165a5a740de42679cfa4fac74241bda2665ac4895417f80ae06f4002845b23e205fa0dfc24d296a2db20dec057000a47c405480aba39632244d440a9a45a14cc3a540a58c7a18d40708f3280af55c402b80a5023a4ea2052c005015218142b5866501560e9cad580a482931ec473a40a583ee0292055c0a90c0a158c1b283712be6001405583af01670d94023920d08660b62055ccb1278e02cc14f40a980ae0f4c0de80052b32181422c86090ad602ac1d5814920121aac0df80a9165906fe2ef82df2f66053e14e86788293007c2c740ab80ae0f4c3048605000a1164b959599037a007c2c79009075e02ac1268259165902aeb4282bb072a313c0a7935102265eca02bd19d000a0524bdc8057037a18142b58665015506ee101826e8157001430295ab0a9a05fc80480ab21ee446488a8fa51e3a442c2bc810b14c644d403a40ab80d202aa0bfc53304d105268ce81be814b019403480ea80af46741338047037e21242198533040618142b5856300560014bdc81bd014a018c01081bb030a05fc16c82770686052402b4267855a0ebc658414995b6052495c826d0a0a18f413342ad8c0a158c0df8005055a57cc1b280b2855b18142b18005037e0dc41b293c7075e0a7e1cc94b5049d09c61678a9300e20f2a11ac7350e5e0a2c32686ac83830bd42f941bf8c0a15ac0de8005037e483c15d81c10b1e4d5c0a78db10a6614fa0e0c6050a9a402417e85f2837f5664302856b0ac600141269617296a06fc14586ad0b1e08d459641bf800a18142b1824d296a585c2b5854d037a0a7c2c79009037e1f7c81141bf81ee17ca0dec1c1000a06fc1e995e3023e2cbc22c965106d618141d380052b560cb42c781bd13c2440c897911523fa3eea0dfc1c10c0a0014ad588bf0ad615341b59599075609c439a82ad241e06f42c781bf06590ab639a836b055a163c4f08b2c855b0dac125829fb0221ab20e0c8bf038232c42198047075d070612b81c084df0b6498541c1853e177c302856b27220f242b1800506d609c405985ab0496070413794b5048e4f1c1ce841b25ed0a7e30483bf0c0a15ac2b1800506d6566413887350166092c35583af296a163c4f0903a84e30dac302854d05161ab4138824d2bfe0d3c193858f05aa1cfa138c28b05360dac1a591c10652163c0dfc1110e7d02ce0dc8201228222bc0df80b31a2909a613485ff14ce1d0c535426994b229543a08a5284c35ecc2a0425f821e234a12cc597066d08e611385c084130b9c1ae401fa326007a103c75309c900665d4801883bf12049ef41db8bc60bda0d8c3d924bd01fe240807e800f069c00341918abe1a7a0b4c3d3257905963068c6c82c7154c57840f1805622c2074c3eb27b50396285816280a7089c3df4013830e01aa002c0050032014c00995870dd902b60708efc80ff025421f4067a6e2240c10481c480370384788401981d200142f280530026019c00d80e50dea1bf400c876d06e601fca1182492d4101fe07280190bca014c009806700361db40b2401981ca176c00280190bca014c009806700361bd437e807f0e4618840ed9621075601940568aab031d01fe072800500321794029801300ce006c37e86fb0da205a4101962103b633f403f8b6d01e243a20b4c01900a6004c1d58065031e176c2f280530026019c00d80e50dfa1ba432086fb0eea28045128a2d147a0bac8008ffd09f24392056c1c50ca653ba00cc0e50026176c2a880050bca014c00980670036153407286fd0df61b440568203049a09141218835003203c41d391ab060a194c0c840f1a1ea43fc78590f908da13e40859346815b0394009825502d21aec00281bd0756179402980670036153437e86fb01590396002919d03621794029801300ce006c00285db04fa53cc072802b04061c44078831f0c46076c0e140e581ca1794029801300ce006c0d8845b000a0eac032818f0bb6158c2b58601081a25ec4bb91eb0b3e24c40b48974839b196c40940e583621794029801300ce006c00285db039a080c38880e5038a09f418f40e5800a080c01581b10bca014c0098067003615340729499063e070c0ed8627040e03c20e6c00503621794029801300ce006c2ed83ab00ca07340ef827d049246ca0e6c1b10bca) (q (ReplayFast.packedGroup 6 0x7060e081090dbe22e20e0c509000a442478d846d02121b7c9a3413d80961ce429c81bf0a120524002813d00ae1c5c05a40578e72015c62e835723e2585c29f8d1f049904f60df8509029207041eb80b50e2e0f9c9d280f7022a04f480c8b711f8e217cb7d41c1837e052400281c1016a18c428483e70bae072c7898e9d08da04e469441cb839607347d08f8127d6041c112935a839b0f9c09c823d0f7a023486587ab0f3e51c20e5c1cb1f423e8c08395710da222e20e5c3e7027208f404687ab0f3e51c480c41c18a121c5c39e91091e3611b4abc41bf809605247ed41a587a601d407b86052e56581a0a4c04b02921ce429d81a4835b2d342fb8bfc8293052402581ac837b001475f41ad800a18d47f281ad0c6a3d44a6c86350a0a04e4a288e1c835b001431a8ebe834b14145294149834a012c0a481ad0e2e0f4c2828739000a06f20ddc3f72da220f407b8819037506f622c8860835b0f6c2828005035a0fdcb68883d01ee206480381bbae2a581464341ad9ef233b41fb883d103209fc3838229211906ae29d90c6834b012c39c8539034a14144b441a5809600147f286d32055052631e80e0827b5bcc23a905c81d711645d340a9861a0c043b140a5afa23c92033d7d121b1015e62e97b917e1012e39c807b0036012ca2593a529b2043c02b8ffd1fda406c00290211e8e384c1f380331f8e066c2eb82232641015e02583d70e72001422c93a5289601ec00d805700ce400481986350446282a033c3d70e72001422c93a5021e51ac28280670c6a02a2033c5051ea21794466945102763f4202bcfe91fe214147fb86350e2e31745d3818917fa04f41818c748097019c75a8067000a012c05280eb1d72001439c8ebf0c6a1c5c02b821103562de4748863513da20f43f28819070606b497c40579d22015c0a1cdd51d6200cc30a40eb81d63cb40a78f2881d7056c75d40a580ce1ce403d801b1d5d019e2de80672036019c7a38067014a02d407583e70e2e069205ac00520410296002873900f6006c02583d3016a019c86990cd1fe61c5c31886a118e6212435991991911019e2de80050096015c39c807b003602940339001028605240a787bd1f61053e6dd934082933ecc0fd912c8287437c31a83dd045250b2033c1490a0a015c7f9863d00ce3e2cb918cec814b001439c807b0036012c1e980b500ae02940a19001029e08bc3d38e831f66590c896414f9c9e437c7c287b11fe505260ad80e082870f6c00281430e2e0ebc6154143ae4650b205ac6c50e5e47c4a0a40678e2e02d202bc7390e0e578c08f836b2e5a1b149b8858e80971ce403d801b000a012c0a480571dde3c4c74e8f1b1e2a11b40338f6501663ff2033c04b00ae05240028f151e361c5c78b86310169015e0a4804b0e7201ec00d8057220a43340338f651ffa48b436f810b084e4612033c1490e7201ec00d8057219a44148868067051d015e0a4873900f6006c0a7871707ce019c7fe81431f4216f4865873900ae069631885d7047a4e14445861c816b02d4535414f82921ce403d801b000a4424869814f00ce3ff20a4c04b000a05240d241abaf72585c97d413d974e095409e8bfc834b4cd405a894f034a3a9cb418f248293012c39c807b0036001403380b5029240040d5863507ba06ec86a87bd1f4d06ee28887ac8357447cb418fb2829305240d2c6352d6d0526b6e90ed21b208bcc0040b58e725ee439791f12c2e4bec32680b5241e094a033c04b00f61ce47b28066827b0bec5738bcc81670fac0cd85d7047a088c986404b816600140258de11e263a7478d8f1508da0fac01985d7047a4c52025c5bd009502ce02585970e7201ec00d8005016604f4070814882ff5a0c6f1413d9a9a04f20a7c22f24dd02ce059863507ba03847798ef1196632bcb6c92170ba65a920a4c3dd0c6a1ce400296a50a9a18148f8894f0c6a1ce428280a8827b03847538deb19ca3c9409e8f2c8167038477c40ab806608f4a9040a98e2e14cc62e404b8e7201ec00d800500ce012c1ab80a90e72001405280b301561ce47f983fb107a210c41f879f103221743cc8149034a3bac6ed8ef91de63bc4903969d0e2e1b7c2d4875e829301d41c1854d0c0a1b443b181490216435438b90d88293400438b90bc809701ec39c80670036001402580a99ffa015c0548e6d1cde39ccc108de08287042c36f869080af050c7f9822f1e2d012e39c80050096015c05a40ab81564cd41fb883d10324d040a48de681573134070404b800a1ce411a807b003602cc052804b0e72587a025c739009502a6054855703d64da4a0e82251d3902a686987b11f01019e03380ab06d600148f880a882933fcc07081a51e523c8466b8cd3027902ae1b58067000a02aa059d71d0a0a14447d390d526d2446a033c01b00cd012e299804a80cf00141b586052d8e1cbc8c9858e8037467400d4057a3e20c4200dc057000a02ccae2801b23da159c3838205143e05fa00dc05701660814ae2800523da09345f496d300ae02cc2b395c523da0524102936f28c6287ca3e85970de2053c00d80670b862c9c2c0838f1a9e199a0a7c0690b7a3c720a4c0b30ace001402b91f100ce02a2059c057000a05241e987070e0206f40a783250c0e17740d5837101662cb40df9141075e07da0d5c3d30c0e177438083250e0e0014acc8b2d02fe) (ReplayFast.packedGroup 6 0x165c03482131d36014465e8cb908b658fa109c5832d063a544a38513084e5ebc05e83b12ae6084c2f684370d2a029a13dc27b08c3118415494b888c30aa41f6841f000a33246628e9f1e46562419b845faa72116e41e97e904b909ee226841f07da001413d8451ad063a9213dc50b084e5a0c904827b171911361f6841f000a33246628e9f05aa3c8c1ef95891e42160c045823729223c9c31d9807013a0972223d0ad2682420221fd3eb1e51107e20f902b2d063d4220fc41f01c20f74319921705de033220fd785083d10be01987970f56481c96b9520883f3a7c20ec3dd047a022e019808b28ea00cca8f808b08371174a1287aa88275d8c77c440d87aa01bc43585e1023a4d84291921d095a200c21e84b287c7044c291814729665fec90e43c7878e348a1e4c22704563fa21e3c131098e20f206bc23d0c5e17341ef964d293a20f441d80030fca4554a76822101ae02321adc22b05a22a12193c66d2f66554a175c1310f5e4fb2067c3dd2c9a21143e8883d0f72146405e832702ee3cf47a1835b1ea614840678a8b05d62a321e1d58f1f590efeac7909c853b3a8c79486971dc5025e23f80712e8653441388097053a4a221cbcea3072e3b44c308f28877318cc64143b78a5e32ec1ba8e88875718d44e0439b80d23c321cbc4ff1e510e56bb08ef287270bbc891424183d209021c8d58f1fc90e16ac7909e86fb051cba14379ab1e3b9a1bbd58f00a10dce4b086330c7a3ef21b7d1af1fe50db61b6863325b10db61f680491e690d7611e912486b33eb43198fa886af3c943198f20869b4d5c82186fd06510d26a3192e70b890c361869124868710cc23e433f8992325a19bc4ff245d0cbe7c890ed216e0ee4875432d851e3fe2193c00128e50c9608481031f7d0c0e18283f4807304241818038862b455418a432380d23842190c4711c110c7e727900105f638a218ec3ed000a386a18dc6111c1d0c6672f87731fe50c5609c831516dd09e65f48278862f175c44d43158c1e542216fd4872e0e3cd2138c2df0d9609c2188c2ef21450c3601982ef0c2a3fca0a1c1431d5d0c2617c8e90860f31c44b34305a89e02aa181c6db0c76215213dc6d10db609ea17ec0051d790bee23885d7261221ea17cc0330d690bde1de82050b065c6492092d529e612bc47f42f587be5d62179c7e927090bc611b949085df4d4ca27949285d34eac2b789e685b31b942ad941305ae207c1da974885af532ca0942d580d23c1a0f3c4750276079a167c3db2ac10b2653d9492858b4b7c42789ec85873ac475c84ff05dd0b06035843519090aee034900c857314cc52542b5a32a4dc48cc91932a790ac60348eec855b01a47f542a987be0f6c75042a187be3a6a14fc6a10aaa31a214bc5532dbd0a561ec9608851f145c350885108a90a060348f4484ef0f94bac42758efe1e0c17095f7058509a621383b68223051c088819284cf11b4059425980d23c3a11ac069202908962978472834b1e7c40c81a4843750d4a494217905a1ecca82417388da531201dc553042d00e61f484fd08da4b1401c88530b9a530201cc13908da4b14084885310b6455442394c10fa24f1401c808d09ae173c0b9803b295e0cfc1ac42178ba21fe210ac3db2b110826372885481d703ac41e420780d23a6a0fbc20b161d013614b8295009a21b20e8c427268a1c6a0e6c0cd242d070627f9608837f0e8c6af95ad0fda0e4a0ddc4272826216409e41ad807a0b042f481ab807a0f8438d82c1270608520cbc419083603ca0bec0691ff5059e0348eb282b314bc08f836f02b25474aec819682b314bc37f82a8829310ec5568c5108be30ca09fcc95105904f623684f70dca126a075c003043502d6ab985e90ff1015e10497231e05012602b901b016a01241e98057000a04f40758117010503ae28e94d9027e40041ad802501d61474b8988450fa205cc0a48e29026237fa0a4cfcb28a63d2a075d4d901d504fe38395e32e2a574c090813f056a5daa05ac0572036012402b804b0e7202d409e81ab20024ad402b813d000a40cc1bc8eb8827b015c0258fde816b012402b804b000a02d428e813d20020d6c0a48159020a03ec7674159a0020d6c1bc8ecf1d42147409881672e250526796906f2a9e1e8c3e7974102623eca09ec00500ae012402580b5206618d41ee851d2e2606ec41d8ecf1d4245540988d58816b3b848538fbf07ba18d428b81bb0d725b42024c05700961ce400280490a7202d480d40eba0de3a0ca298fb2816b25a48194057827a06fc284814900961ce400280571ffa0d6c07590210e2e0f4c00284591ffa02d423f8117274e0214265919702b248945808b91060e2ef205acffd000a4a6c0be8153039a02d2075c005029206fc09e804b00ae3ff4810871706b61ce40e086311ffa0f4c002845901d606b409c82291d3907060e881c0839b0f4c22c8b39159212c43048b4f2f660be459f41cb886e15dc1cd40b582fa054c05a97b91681070600280571ffa408438b835b07a6142439c845917ee03840e58e9c816b05f40a98b4680af1ce40028509016a1c5c29d83d30e721164383972b2e2a015c25a8c630d121d3410397f718c104f60df814900961ce429c81c10279072e09c85f7168d070639c800507ae116428491e1016904f60df8149027a3ff40e08f13020a3e8403a91d50785))) (q (ReplayFast.packedGroup 6 0x2a47bc953f107a1e7c03a91c7020a1c1c7ca40a982da03840da83ed000a0b3cb4e94930c66153441e8843285a1e7c42e80752e62471c383827b22ce3dec7b58717015109ee283866a836b0fb40028f731f66524c41e879f00ea471c0828707200106ce1e983ed000a00cc0da8b7d07061534b9881b32cea0cfc23f8fe507da524c41e853b2bdd06ce1f680050366429c899889f02c106ce2cb83b9062106761f6816d000a0b3c0708597044a06cc1b9942d07ea20f4421879f238e217403a8f4b02da1c1c36880e10b2e0fb4002822506e606747de8f9504830c04147419d87da05b400282250da203842cb837309fe06747a941b381c206cc1f6816d000a0b3c01981b5226e0fbc9b482250b2e0ebc120801b1fed09062cb83ed000a5a74a498633048220f441d95a70a5e471c2d491f12c3e30b42678617298106ce07081b302d909061e9969d2926153441e947d2bdd06ce2cb83ed000a0ebc81985972d3a524c319854d107a569cb9891c70b52587c5224097812e3a420cec6a10e2e1d7a0c7c6dd2bcd050e23a94c6812f027415483ed0066025c0c7829d2b12050c00282ef0339063e01983ed031e050c002841d033b3b9cb3a8f2c831f165c019818f2cea13fc6548cad08bd063eac78ee082873cacb3a8ee4812f027405083ed00f6025c0028ebf02860fb400282a9031e0db4181418f87a614bc37d8d1d05de0e5a0a1c3ed000a3afc1f680491d820edc37d811f2ae2050a04bc09d012e0aa4bf38ebc812f0274154818f02ce028403d8ebf012e160c04580a7046e04bc31391cd2e86123a04bc097025e029a04bc52f06ea415c04580a7046e490491f83c50fe2025c247418f85f23af204ec0a107da02740b680e1000a296c2cb818f06e6165c1f69804831f03840b68a5b07da00141ef8033036a06745be9353070615342cb83ed075e06cc00f818e8367563c223419d81c20f7c212859702da296c1e983ed000a11e429196bd2bde20f41fa82291a85027604e8e90819707ac11181b2813b027420e83ed05fa3afa053c3df28a2554420d9136813b021c04e80cb1d2a029c751851904f5029e043809d00d2032c74d82971d4e3a54050807b0b06146405e92bf0c763aa429092570e4606744de919f0f0100d62ad9181044e5d8c053881f283a073c01a87e90481032e04e808707be5624065958f1dc5032e04e837700f602840438297013a0de42c180cb0c760bc429092570e4612cca48819d119e02c4121980a85e3563c774419da4ae12cca4886bb12b5032e04e819d010e032c5be91808197563c76b409d813a021c748409d80d20a5c04380a100f60f7cac4809d034e0bc47998cd719a63364032825d07ea18ec5968723019612cc37b86eb087a199c943833a85e302740508297010e01ec0ce863b0a463afc1198ec0833b00cca4e8237033902761ef9589052e021c05082f11e66335c66993ab1fe602741c1863b102e2cb48aa93f724ad0bc6043807b05e218ec17b9181103210bc262971a85ef148c77c82331df50bc61ef958907ea5a943c7855b1966097214bc08706110a0611187e28427156cb7f40ab875e10b460240a187da028400283051e9e084c05080ab060a0a0414b932f01ee039214bc3ed000a3edc17b428185025f347a5428185e20a5c14042f185e218ecbd742f1885a142c2138a4b0a523d4a14bc58305e20c3414b97af01ca18ec07b8f7b246e4e9a186cf69052f144c90492e9052d0bc68c0882110361e6c41f83c105e2144c14bd77f052e411a178cf7b05e25d8a182d68301550bde2b783af147d02ae050821301563d2214bc0312b7902ae055958f1fb902ae1f68005015640a401983df2b120a5c7f797dd16fa0e0c813854d040a5c642b6824f2da608dc50385ef29390a5e01983ed0ab646044c18817103607948aa883f2a4254e411b92f5245902ae1f6800520520f7c034807b2b1202ac7f79227204e0bdc80640ab80660f7c2ad91812d4a205c31d9155226e548409782370bf640b2050c0a101565e147a842739e8253ec7a740abad0602867a482730066084c05080ab083e48c418283f28157427cb3a911e814302ac14b8033083e5624050835c815702ac3518033061a0f5c9d28b7d021e0e0c2a686070b960cbc1c9911f284241a2197d0d52842413a186d1290726435a139c21304e6107c186832f06b20732197c3852b1e0bbc84d430d80d209cc03d832f061a08141df8d091f2e3eac1eb95c50ace55c499d842d0d0e4dbc0ef9390877f08141df83d72b8a159cab8933b28c61a1c9b79391085a077c1bb430d883e0c347b8851907e620f440c9814861b0c34ac79078861b0c341c9c03314e90cbe139841f065e3eb431781cc865f0be41c2430d8786427a139c07b089a09cc14bc393233a512c19782971f5a3e0cb5f8fa8852f107c019830d26d206d414b4393a2520e4c7d5427380d2403481483d7233a512ca5b800d00125c642198273085a077cae58f4916fa0e0c8158fef08a218d481644519442569a226c41f2b1202ac7d480a100660d761ae949c883f0f7c1ee8fac815702aca7d918116fa3eb2055c0ab2c9a601c86c9307225502ae41d9155205602ac7a44297a1b202ac7c1421387da107c002816d042509ee31c8296842711841f6827b083e0014226821308a25ebcb4186391d45084e1f6800508a2) (q (ReplayFast.packedGroup 6 0x2dac5f88b1918ae04341578d250fc21f0a06bc15102da38246e98deb01ae37a20a8c11f0e0e5af421582cf07da0554072ca7b29260fcc74185051d1d024601a83ed012200140e783ed000a05b46eb8dd308e20f7c285825a812300d404840bb82da069c6e98c811bd1024670e8e0902fe524c41e879f1baa33cc70a407981ca02ec1ea8091022e4e9c03c803507da054400281631c6a37dc7239005031f2eac8c04163863a045c1ea93a71291054607280bb07aa024408b93a7006a05446fb8e611c8e037c11e90052ec218bc2ad9191033905461ea8117274e0a3c06fc3d5022e11fc0429324817702ec01a80db8472375205dc079006a02ec6ee8e0b1bee1d8406d40bb9c1602ec06d81051ba9036e691883d0f3e01d46ea40bb9ba602ec702409180f200d406d80911c1e382470580fb05660fb40028e031bfe0f6c23a97468123036c03d803500f2039406f8e0f00de0f5443585cb07da001403481511f7e388c6f88e2d01220f7c1158e3111ee18ec0c741519c1603ec03783d510d6172c1f680051bde0b441ef81510456386a0a8c13112521eaca2480030002558c10f409188f2024429084b324ae1c8c221843d02a2571c0b142b39a461a3c70b40db806a01e470480db1c6a37dc73081311aba348a06dce0b01f60b446f7813101b6387206fc3ed01be001403c803505660fb400282391bae37646f48dd301f60f1a06fc03500f2037c71a8e211bba37dc730954f0262356c3ce40df81be375c6ec8deb1ba603ec168813101b5037e162972500ea1e743db87a50fd238240d9822901be3812162cdf32652390a072c0351c2a00d403c831b01c906a60d48def1c2e0c5441d40bb87ba02ea159c16d1bb908e61f6800502d9036e2eb823d1ab21eac3dc87e52d52036a071c3df01c506a60d496612f920fca0f6c1ed1cb638ec07d8e2683db0c944558e3481c7109ca194079806a01ec03c823901c6097c0f6829d82da37520f6c47f02264e641f6801b03d90a5e2eb823d058908fe6f280591d0107b61f6847f02264e640aa800503da38340ad85572d3a3a3a0aac0e102a907b66f28dff1c9e07ec07040e3806a038c70741e785a2079a071c07901c60474997946b006a252401a8e1a81c708e401a83ed01c6388480081ed07b611d40028e610bae20e43d98df7047a4e6a071c23900f200d41f6807b047e375c6f282d107b611d46e9813b03ce37ac0028de90456174441c87c10fd6561407141e788ea0f6c2eb823d10721ecc3e081e6847f5c941f6816d047e08a43c5854d2e62006a11fc3ed02da038400287210366395211cc07908f2148c11c823f028e0df445b84ee847301e401a807b052e51ac4a083d5023a02746fb9227243a398472386d104710a5e03c852308f200d41f681ed1bba00141e98e6104e70384af795b0847f01e4a98823f006a01646ea423f80f200d449c8079006a08fc0b68de8847f08fc1f6852304e608a46ea42739baa11e41e9878b01c21c14c07854d0b2e587c1d78b96847f08fc6ea4079806a01e4707421b8ba25044b494079843601e401a827305460a3e4a48e1a836b1b740da4273806a01e470a82731bde0f7cbac8e0884f7511470442738db238b210dc079006a086c0e7425d88da13e437284270bd604f4a3385e710ad096e6f4961d07e5086e0b696831ba507b66558ddc839f378c02c8e7a836b08c42fe407980f2179401a891b274a043c07b83210b7101e601a83ed000a01e20aac0491bd901e603c8de302aa52e203cc0791c3a06ce10d80e0834f03846f3417f81c205fc169419d90f2312a0b1c3470efd033e05e89c08153471c3cf8707200e01d2053c79f103201d41c181050a9a5c5480440a1a15e5afc84140979dae3b9cb5f8ee28117524c2eb944c806b028404b80350116029c0548f4b2dfe1534b9883ed00923d4a054d46b1e7d029e0508097006a022c05380a9005a574ca008f4b1e86096c79e40a9814e3d3c7a582131e81029ea988f3e811700d404b80a10116563ca3580a7005a50047df83ed000a00cc7ef8fe50bae5082053d46b07da00147ea83931fc9022eac78035012e0284067953101523f941ef95892a6201447ef8d1b1fc2345c04580a709fe160c11b812f099254e43139745022e0974ac188b6819f0be4054d5311fc500d605080972a6202a401a8f3f07da00140628f5107ba02f4aa0883d10320e04210854907563d4a01ac0a1012e02a4067953107aa01bc0628f3f017a01a401a802d2ba650047a78f451e7a3d0c193835a806b02f47a78f4119de33ac01a40cfaa62031479f8273005a50041ea8273274e03dcae980cf1e9d02a61f680a1012e54c40548005083a0e42054c0a1012e02a4a9880a107be11e41ea839102c63264aa49229244213d43cb812f10320e0421084b7096a04848ef8fe30a3a54ca0b1c0a107aa01bc43580c5033a00b4ae994012f66563c0d383df2b1200cc7df81630f2e1eac41e9229240e44dca9083f50566073c097863b03da495c3ed8d731aee62320b1c1a710320e0c1c083df2b12345c68d8fd702c6097416883f308ba2a120ced58f07be067440b881b22aa20fc89b83f5025e18ec92b8fe6833b46047ea40a985f254c464c9592813b0f5408e921d26c2148c23c806f166e200c2068408812f02841f6807b013a025c0b680e1000a0b3c0ce81b3036a) (ReplayFast.packedGroup 6 0x359429e9754857700d402e892f00a24cbc07b82e70dca038c066940b04561534207426583a6099410fc035265e03dc15d8513058a0b24470821f1e9a3cf4066849d059f21643ae421f87be102cb1f821f1f990b268018f4317561d72162c5130dca038c7a6855328150aee01a932f01ee603415d8fd71fc23cfc47086390a160f7c3378fbe85771b947f085530a16502a0e9c1d3056700d402e82ba830f489c9978203005201bcace82a303de48340318187248907be1018017253e070c2b481ee83a700d499780f707da099415683a7008e483405b81d3006a3f7415988e11ffd0ace7a48d23108a1f44c2b8fc883a709947ee8f491a4620f449190270c72074a156c203005201bc69d806b001e028a12cc035035200a41598363000e096402882c5125e0ab492e9181103620fcb1f881d230600d4a7182c911c23d0a164d181103620fc01a802906c608447ab8f5907b223dc8628f66858b00d40148363058a460440d883f05910b1603490c084b300d40d4802905660d8cace82d304b250a4a5c425984b21b9411882c484b300d4014836304b200d4014959d059e3fa212cc029028e09649f291ce85a700d40d480292b3a0acc1b1800700d2439426290c0859f3d0417a8fc08567001c15982cf0ade4eac216842714990b3e7f79181103620fc7ee82c99a463d22159c56f275600d40d48029000e5674159842d0a16109c61c852916650b16c1983b3076a02d2159c035035200a4ace8007051a42dc67a90ea8543011c219805b2c1e06542768365088622b2031c3bb1a8e016c03180c1030e06140bc824b2b8613b464d835e851b13147f74265806a489c99782030052016c1f6959d01e20e9c0238433241a351c0c3818502f2067c8ff824b06a6570a12cc0292b3a4d220f1c42708c906a60348035000e078c0d4805d1d6506a601a8069272610b4bad8a3b10360e8c41f81a929be3c1a10ec1a92971064e01a8f072952064a0f1c00727263aec31c855306fe206c41f968107f60f7c37c41a987b20a820d1c64b0cae15cca3141939dfe3c941328ef0800f00d40408e91000e00d40b394a919023aea075c1170975001e01a800701d600a4a9440eb800e03ac01a802b0326059c0d481f71abe110c0d141a99d76320474841a7840600ac03181a3818e080c146828b06d236f2003c03501023afc003803501d6017475d85531d6208ac26a40eb832603ac7738ea7031e3be2075d4fb1d5d001e00397f904b201a474d8efd045608f431785cd2c9a03aca4e4007806a001c040c02907aa0202003c007056208c4baf8258832700d4291805b0352011c219821d24f60a4c0d3836b247a047c06080c322a6064c45688ff0b1631940f1843d09d2068c25686288527011c02d802b04061b846da91fe834f087401a81a92952148c938856f04b620cc0d38ba30a2e3b0210ec0350352011c219805b0a4608741d182112b5a161c2a783650296496c1a9824a843b00d414982032d4600d429192711d6208ac10e81470f960df210ecebb1d7e3a4475585cd2ffa0b4411e8879232208720cfc19f2c42482cacd4293806a49c41498eba84df080c015805b2b325c6413742af85365802149ccf505250a76291945a852700d49388eae851f17445b740079dd6001c77e427b8a16176212dc3750e4614a426641a980d206a2119c6fb0a5e12d20b0c1611d3506a601a92711d65069e1158d4482c3058477e419d8d423d9a0b0c7731dd905461ee8316824308f430d410d847a3a4a072c50b0a323b7a05dc38f09d502461c7932a80f302f47f24035833a00d403c80bb03520f7c0a895d302425624ac18ff2806b00d40348091033a01e405d816102da377cae9812101c90246048819d034e01ec03c80bb006a05442c1806f07aa54a4ae98121001a0024bcd843304660434b7f82398ab63832119c86b08f223d421e85e10cce1bcc25684bd09c6138434691970c4e58541954091833a024403c80bb006a0544ae981212b0638ca10fc83d103224d20d3c035034e38720d4c0351bdd069e03c8151033a069c08a932f006a5ce20d3c15100f2535c0ce803504f638520cec0351c36058601a80691c220fb400280351c3a05440b0829300f1058601a819d01220fb40a880050bca05840d4891a833b02440b0851907ba0fcc41e88190122054403c806f07ae0c4c2f2830f07da00141c1854d2ad214f4302860728fa1c0c2ee8731166e4fc20b0c0351c1505561f681bc82a3024403c803502a202ec6ea815502c237520bfc2c901c10586383816107da00148e3883d2a7e3a0c1ee971307e6191474241618e0e05820b1c8912e29058671e83db238e20f45c14151812201e401a80bb02a20a720aac0871c3505466ea870707da001407091c714b620f4a498e4302c23a3a05dc03501750436ac18e4e81cb560c7244091806a024419140db823e1c1cb96923d2a1e175206bc34d0dfa19fcab440b58a16109c2ad80b52fa1024603c80350122046cbee944b1c36560c706409180f200d404880db053a0fb405d8707071a5af40aa82cf01c902eeb718dee81230fb401a80790122035c002816d1bae374c1ef80bb047e11d427f825a81770fb401a80790122035c002816d01760fb403d803500f2024406b927b0a4600146f48c7f023e12341b5815d05ce165c2c18233095e37b40fe85170c76))))) (q (q (q (ReplayFast.packedGroup 6 0x12543b9400787be000c01a80ad00be02d400394d9012d001e056805f006a011c1d183990b02357c21e84430866000c2f2830f07a61fb4073806f0052220c01387010132001c6cd974a81cf0f7c0568035008e017c1d183990aee02d40018d5f087a10cc2f2830f07da001476b8ee7047a24f41118ed912ee058a05ac035008e0e8c1cc85870866000c2f2830f0422153c1b28254812f5f4476f405f815a017c01a800329b20fb40018005012d017e01a83df0006536405a805f06d64e4c1c0881b107e0fc427a827b2ad21bf44af90c480bf02d401a800329b20f7c21693930702206c41f83f109ea09ec1ba8c0928ae018402f80e705410356be88ef0816b00d400183ed29b2001475f803500065364b5e80b31d763ac411e8280816700d400194d91d5d02b602880ad016502961f68003000a0292059c035000653641ef97d11d6d02b601a800329b202d4759803d00060f4c01a80ad1eca53641f18eaf1d623aac0cd82230ee602cc11e82d12ed21f9c06a8788815b00d400194d9016a02b475940b587da00d400194d9037902b601a800329b20b1c75d400382da000c7a78035016a000c03480ad00ba404a056c135006a02b400181712052102c75e88e11f9d05c605681752c7e21143e8883f109620f440c8003200a0424289803502e2011c09a83df016a080c906842d016e39644f78a0302ee11a41bf82ff286505d60018135205105c605a80ad02ba00d41f6800307360e9c1564135816a000cbfc8ebc816b05b405680031e9e348c034883d103202d400180351d7a3fd4014934106c640da05ac003202502b60b68035000602b409a80eb1fc502b60568003016a05c4b418f76816b000c05a8fe2815b000c75283df297202b20b8c135016a000c8028171006a043cc3b41718db2000c7e740b5806a000c93880b4826b000c75e40eb80525672056c003015a3c8c0018035016b013c48d40ad80063f8c001803524e23af201cc7251159000e0b68002800f0f5423f80ea8007000c01c8007016a00e400180350052001c09a932e800f02b40038035000600e4014836302e205d4028817d1e8a00d428382111e820a5431d90c51ea505f60038039000602b40b8803500520d8c0d8817500a205f40c79181102e13147c8846d2821063e7c18fe908da238c962417d800e00e400180ad02e200d4014836302ea0144ad080691f1e3dfc0298f5882eb00d4014836324e256740348f8f1efe06ec7cb4171806a00a41b181b104223e148c0881b107e05c402888f71f6a43144204171806a00a4ace8840815b000c01c80ad02e202d691383d5016a0aca0b8c003006a02b49978039005204d6ace81ef03524cb205ad22707aa05f2056c035000600e40148363000e06c405680b500a2084c034803500520d8c7f540b5806a00a41b192712b3a01a405a82c5006a00a41b184c521c902d6860825d1fd102b601a802906c602b40288069031e430a056c03500520d8cace900100d2131486140038072001c05682c9016a3a44001803502ce52a475f4003800604e4283803504220aa431795912cc620ec0189155011a08dc09a95911076211c42188890c5e1734154803502ce0e8ca7e81ac8007064c0e58167027200d40158507295207dc78180b71a465bfcb3a883d108a17bc00187e50fa205d40b882ed2979072e0c981390a0e598ca808003107a21143f287d102ce00d401594a903ee3c0c05b817502e20bb418094bc832704e428381d2816b02b416480390a0e02d40c941ad8c32072c26c4193842600d415894a91df102d6bae9590815b3ab40038039006a3ae410882a9040e02d40568e9f2d46097474c40ad806a0174108859703263adc12e81ad2d4602b20c9c5eb1aae3c1a05ac007055202d474b82c51d3d02d60038039055200d410882650c5e02d41b58253046e104ca54821f0e364d0c4128ef10ba2539205ac19308da097405a8eea83273bc49a18192840f00d400380391d72085402e82070072085412c863b0c5e00d402e8eb3006a016c108936b194e3afc7608eab25aa61141ba852f0226090c6e44259806a01746ab8eb2842b00d401c80070552085474b84ff2c1218ecbe78ea8843f5d8c7764215807200d400382a904ca18bc7578ebf268652a47594209846e0e520e9cd5d2b2107061d1821102260b04ad696890b0e153a01cc00705a607041048215007200d47a6821f1fc2400c0e98507244e0f541f68139281900e610f922707aa00e210fd22707aa087c88d4215841207042b793ab042a0ba401a8fe11e9a400c09c825885d30704104821505d200e67f090271a7a3d346a0803885d30f6c01a802907aa54a4ad093ad01ee400cbc68fcc842b08247d882152d06446a10ac1c10412428c01a8fb12b42054c5b982e8841308542a986392d4e3d2a0e0c035005249c4ace82ef07b6070410482a32006235c8134209806a00a4ace9003098a3fca0e0c2ef006a00a4ace92710c72070499782a301ee08242f58ffe841318e41ed82092f1a3f220e0c2ef006a49c431c85eb0c720f6c0e08fee85df40bc01a80292b3a40042e8822b2fc90b4e0038eb9042a3aea164c0071d710b1623680b4857746041bf84271de1099627f975d07e109664f381d391c2054a0d4c1852b31001e00381a904b200d40e98265030e05f601a805d125e0fb421682bb02fa) (q (ReplayFast.packedGroup 6 0x212c87740658006467401a83ed000a1ddc101848d28ae09ec9c982df107a20fc40c884b06fe3aec760854d21de4a7c05b920c80bb019c01a8065008e000c00394d904060f7c1f680050eee483400f80b71d6e0f4c02e8ee900be3b8c22a88db0a2e1a84421883f0a7623c44fb8889109611e4b2d83cb0b96048202ec035008e001c906805d00970304219804a80cf00d40328047009101960018007006a5364101806907da014478394572d16007c7888065074e56a202ec003000e467401a8047009201741f6800506da3b0414b8eb8809700d49068003040600ac2f2830f0dc25af49c4819f004200748a983650296092c1af9802809300d4003920d0006080c1f68005049e09541b381f2800f02240038b9901120fb4001800707be019c02580490a32000c1f9883d238e1bec05340678112019c00383ed0006001486c8d232eea0382025c08900ce012c00383ed000600140708a5b0c7a146414890e2811300d400194d902aa019e025863301c20fb403380350006536402586350c66001c0ae83df01ca022404c8535012e253c3c88d7504220e8cb7f8b5b0a9a06bcab485c92bea2f0204cc035000e057400194d900ce0224023804b0c6a18cc2f2830f08661e4410883a31abe0e64221843d0b0235d42c3887701420a2c39383550b621a94ab48349272246e437484830d9e0b6c76181292d06112c77f406780ce00d400194d9009618d476080070a320f7c00183f3107a20644798382812f001c77981391aba54fa033c37b0097019c1ef8007125a012c1f68003000a025c6d090d8812f019c025800707be36841f68003000a1464b5296d10a9a0414b8a90bc80cf00d400194d902aa012e0338da100ce012c01a800329b2001c0ae83df01ca0fdc41e8843103222240448047267a0e8c2eb823d0c3615dc1cc4089843a0b52033c0070096019c1ef892d1fdd019e0258035000653641ef80d48097012c6d0804b000e0f7c033851919da5b44070800302fe1b4438380a480cf000c37d851907ee069441e404b800e0f7c03480b30a320fdc41e87e5006a000ca6c96a70a9a012c108971502c20e8c2e48b612bea22d2025c0b32d7e00d40258002800f001c2de800700ce025c04c83ed000600140568089215902b60038067012e054404c40a1806a08441d18047000617941878d5f0732110c21e858110ee0a9435485c902ae0d5204cc3ed000600141bd9080812f001c6d080070b7a019c00383df1ca2025cbe89078812f0fb4001800521023fcc0d9969d0a9a05fcb9897150da20284120907280cf001c03385bd07be025c04c837b07da0f7c00185e5061e001407093410c7a155c40d93b1107e03dc1f984f5015a5a0c89540ad86ea515c74481d481330fb400180051fe618cca5c90d8812f025c00180e1044a095c0fd409787da000c002822506dd019e00385bd07da001c1ef8003000a025ca7f883d10320264070934100cd026600194ff107a20643cf83df01320384b52807500ee4d042a680ad0c09025e00383df012e0384b5f97d11fdd025e04b809900063fccb4e9493036639442a6883d238e02b6b8a86d1014b3fa4180832c813308940014097ad7e038202bc00307a609ca003c035014a001c04c805700a206fc04b40a5800e015c7564099806a001c02b809707be000ca6c8051006a011c1d183990b0e16046af843d088610cc00185e5061e0fb40028ee70c6a3ba49758546812f001c02b8003006a536402fc3ed0006001477386331dc5015e01a800307da5364002805f012e015c75f803507da000c7b294d9009202cc0528f2f1e4e099c8044057806a000c1f694d9066e00141b6835706ea026477c8f2d1e66155c2368427033616e4ab980f701ae3c0c02b830a81330fb4001800506ae18cc7f9843f102e4cf204bc3ed0006017c024803529b2001404b80ad1e7600d41f680031eca012480494d919d23cbc1ef85e5061e02642eb823d04461dcc0a187e71daa209c0e0871b202d02b600183d307da00d40028375308a14bc37d90570efe0d4c39b865d0d8e10c41194099806a000c7b294d90bca0c3c65a80991df6044c65d409780060f4c02f803507da5364002836d06ea14bc0ac86fb1a3a1dfc3c182e10159017e01a800307da53640028ebf006a000ca6c805f0c6a02cc04b8f65014a3c9c80480b5a6621dca052c0350422515a04bc6350c660fb401a800329b20f7c0028357267a3cd42eb881f102e0dd429487e90f6a1dcc2388f0102223b4202fc03500060fb4a6c80051d7e18d40598003006a5af4a6c805f0702207c3f487731d61017e21085491d81012ea6c8eba800f001c025803500065364756404b8096017c01a800329b2025c1d1842d2726302204bc3df006a000ca6c804b014a0cdc1f8883d10762064328933d27d63bc2025c03500be011c00183ed29b217941878005012e0e8c036804b0182030c76086fb06ea6114297877f06a61cdc1238d110cba53dc9d14097806a000c1f694d9000a025c77c8f2d1e66056c05a8f3a81333bcc77581e71d89025e01a800329b20f7c0598097016a026438b89ed1086175c11e95b4816b000c01a83ed29b2001437d83750a5e1dfc3c1815926ae02b6afa82c2812f00d400194d9012e1bec1ba852f04aa5cac44c40999e6a5d5c9a040979e52053c797405f800600d4a6c8166804f) (ReplayFast.packedGroup 6 0x3ae210fd515043a0a9c759421d8f2a411c6ea41658272087200dc02b0c1a080c68981f70036597c12a824f155e4b1c42497b9046e016c0b28e9b1d4231bc754405b8406093c12a834500b6336402e416596da059478480491e2105961f5803d2b7620b43d9808f02723cbc31886a102c9006e0fb8d130406087c7518ea51d36006c8b18766843f07dc68982159d763acc163862b1d7903a601080e9042a3a4210ec1311d9d08566ea80d580660fac06a9046842737a46ef93431bc9081e98f918c83f746046f440e99d22001c07481f7874a4722074c00701d23abc5178eba81d30f34abb8eb280a308c42ad85cd07d600f49a191813066207c40b86e30dae22048aa88230f6a54ec25f84390af64efc41b808f026211da010c0271fba0084013805100be3d240fb927f2b0207eca2593a5021e38540198fef204a3ffc7e4819b044603a20fdd02924fe56040f98fef201a4d0c81241f7aabe0e941088013080d014675b802780420144756802700ae07ce1cf94dc80cb19cc68c8685235a0192013cead00ae3cfc93281f322b6009a0f7c029042207bc8b541f3a4ca0e94b5592c7022e3efc7ec8e0b1fbe14047f340279fb2535cac081f320fe429480280270e3507ce7ea93431fbd03d60e084c501e907be0358043808a010c1654051aa620142074c13b01d1019603284ec8007000cb8241e78006130a0eac0032de5074e001871c839b000cbd841cb800637d20e4c003219d071e0019116838b000c6d241c180063ff20dfc0031e3506f60018f18836b000c6f041b380063c720d8c003203906be001863e835b000c88741a98006425a0d2c003203d0686001910a833f000c78a4199800639ba0c9c0031a61063e001901a830b000c810417f8006408a0bec0031a5905e6001911082ef000c7394175800644220b8c00320c1059e0018fc682c7000c82641618006418a0adc0031c4905660018e7082af000c80541558006398a0a8c003217d053e0018f048297000c8784143800639b209ac0031c7104a600190cc8243000c72540f5800641da073c003219503960018fec81c7000c78b40db8006330a06bc0031e8d02a60018fa28133000c7d04035800637ea010c0211fba0084054803501323ada044c01f0c624b8a01ac0a9229a3adc010c0a901ae00840448eac80433ab491594d9006a008206bd269015103563ca80b3847a2272056c03d24ea20b43d993fc8153017c02b9531000d029e00192711c2502960018e1281331834b1880a10132409a050d581274a599c0c48255060e094204cd58120523fbc70a902d0c56154c8c681eb11f9025e1e8957681170e84689915b14e102261e694d72b020224b33808301be12c430485cb1fc23efc7058fd501963f5a044d2c72b02535c04490ab211642bc7f9862d03690226963958129ae3f8c7ea8fd71fce18ac0da406980220712033d6bd040648340c28179033e454c1258353300501964d984ea80bf000c80c405d8392091a02bc0031fb501469348006804300847ec4035806a56040108ff321563dd49a192652145012e1d68406806b535cac080211fc660fcb7b914d1c6608c471a4021a4e20eb4940401b8aa62212003ceb5000700842de801b07da000c00280071ea1006e1ee8007000600d4a6c801b252a18cc0e6401b8006006c01a94d9000e4a5431983dd0a3200840bf96d10e0e459a010c035000e000ca6c8e908037006c01a800329b2001c94a863307ba001c0e6401b800e3cfc00180350096080ca2b800700361c1c13f8dbb1ea5006e01a800329b2012c10180510056001c1f6801b074e011c6a39389004206642cc8f4304d63cf200dc0350056006c0014051800e3a42025c04b006a000ca6c8007252a18cc7a09341103620fcb8383f92a0613d47a98f4b01b633ec382404b806a000ca6c8007252a18cc74b9341103620fcb8383f92a0613d47548ea101b60dd437d8e99053a09d2024c6a10e2e29ba00dd279273d001e028804907da000c0028007173240ac0038d23107a014402483ed00060014054400780ae001c001804907be0fb400294b92055001e02483ed000600147f28003000e01442f2830f07da0894025801a80af0fb40018005009208d2028c003000e46740018155009301242de804901c2000c003803504060fb4002969d0a9a58840e285752bee2db2024c04900a2000c003856728fa55c4368803504064dbcb1194632b8a5a2ca6c815d0056179418783ed000a47b412682af17d209e41a8834b018e03d40fb987901c60b52028c003006a536475d80510a9a5a72028c049292620ec8aa883d0fca000c003803529b2080c1ef962126de06642eb823d01163564110846b025e04c416680f51d55012602480e100ae0f7c3199217301a001c01a8203000600ac024969d0a9a071c0d09493107a015c02880470bca0c3c1f683d300ba05fc38086fb0a760d0caf7405d80ae014401a8047086611e400183d3000e080c02485e5061e5a740bf82730a9a12ac9b781df271d015e02483df2972000c1f68035000e080ca2b85e5061e006c00183ed006a001c1019457000a1ddc01583df003e015cb8f80e12d4a15340e3857514ca27c202bc4790a46015a025c035008e012c9064049800e000c8ce805d07be0fb400280350eee0194028805f1dc6011c21395d1241a012441f80b71dd2))) (q (ReplayFast.packedGroup 6 0x9c039802107d6173490488170f6a11c40b3404b83b2091a013c15d004e03040ae804b00ce009a025c15d0096085cac08063afba00a40379227054603c40c3932f04060e9c023843300c5085e0ae804b24fe085a110d3ab1625085e0ae804b29b208d20f3c1a501ca08c416c41dd9932386a0e5c02b056906c61f0941a83430f145f24117822e22a20cec11729350646b4880048303525c002417f822e22920a7d6670009052e8ad8004821b15345b640e983225a3a034c00903b9019e07087b10149012e01385bd0186009c02580c1084e12343068203085a019c023920d016e03841c09457103a213473c817e80cf080c01580e1074e5c2c5ac804528ae164c15a8c070b46302a025c07b004e030c060802b0406012c023843301c205b4a2b82b500ce10b400189950341019e0158d47241a080c23c852307a65af40339389243a200400e80688097080c015860d01c20e9cb85816d24f2003c02294572712164c15a96bd16be0b1c0a540278186009c02580e92496006c1f581b5006602ce90480b3102d03a600d848d000e149c69a80e9028e12149c984ef0e2a0e0440f88891d763af41f5862b047a4b3a074cd350a4e006c1f5810d0036109c246842d01d1044e3da969481d317341f58381103e205c44087b508e23b442a9862b2b9a124461d404b8036012c00d83eb040a001c2938d3524fa5a8c06d811301d20436bd58ed281d3006c90497d71032043403640db8776051ca6781812b85012e06d85270095036e0a780e32f3e56ea013c0db004e001a06dc07b0186183406d80e9000d036e00d819d01b5044e0898f0c833b34d410a40db8056123430680db074e053c07192dd084e15e414c8593085a301a0c9d029201a20ac81341139dfa5d64764409f87d61734089408f847a175c0cd97a70442023c3da847108de027a061c01307d6030c18b8fd48187004c75640b9a6d238ea013c3a11a01004e05c8027002616f406141118c621a8438b8a670c1629aa061c11102da1ef42168ff316ce109c0618ff883171b6c14f85552c3e31aa088c7bd1fdd030e3188a4e818334d40b6406d8f56209454340138172006c009983b1a6a3ae2009c0270172006c0c980131d7603041cf91d33032340475e93930b9a482440b806d2c5a3cba060cebd085a4e4c75785cd0186062c08880c10c5a1b6c62387090ab630fa088c52702223b020c5c2131bda149c088c62d0a1a30ea061c5cd27260fac6ea811101863c242ad846d0ff104461ba853124fa0eec0888eb32fae3aaa088c1470222533c2778181a7ca4f52061cab91d7103067888ab91e5d01b631686db181254bc6144013a72610b40ce83a530520844c4e84071a6601b421a80130316060406080c325f603bc8e08c0916062f7c60787490d9106762b788331499064e7579393085a3af42cb856f0aaa05f63158c3e82af12849f7849e82275784a0940b9804e001c072805f084e044c1c040278172165c24680e1004d02e605c8157033a1234013817d023e4544705417da2a202920abc19d01ca3f5408fc52d2ccd044e179881e8173047c089819d07a61c1c05c97150d126212089c11f02ae1234013819d022603841e9817d2aee28bc7ec417d8382072c3904113822606c40e0822f1b55044e08983d308fe14b4b20913f2d121c040be411f82ae12340138193033a047c2ca8fe0823f1c1c1e9836b023e5cb41948ca521f6063406191c52e290676246816d004d064e0ab848d004e064c7df8057079a55dc07085b5145e42120c9c1930a5a599c0b641938362070411781e70ab9055e24680271faa055c23f811301ca14b41e69641227e5a24342816d02fb10c433084170ae20cd20abcff301ca5a1c0b68d3507d63f047f58ff10e3604ec23a843b1052209c10b882f10c6185c26d412f942656ea08bc3cf00090146010801b049a00d402880cb07d607cc93294d70496033a06ec08505c626da067ce091c1e384406e8e1681970fac12580a4815302f40524085817a3832028c03528da00d401494d9089254a40e081a502fa064c072805102ad00d6bfc8034810302f46f7403587aa01bc306803529b2020406b965f049a456cb5592c729ae0eb422c9667094e12c4aa986050b96464c7a08def1e9a02147af8f67033a18c494e408581963d0a040d4d902ba03141ea860d07d60204b2f824d2d564b1ca6b80f708b2599c27a84b10c0a464c04283eb015202f49fd89c7138a270c175873b20e102a670c8e0f1c121b0c70b40859c1a02f49fd82eb20a102061f594d9014a020408b8085232e04bc6474081991e04c40b34035819e3d340408f410ade3edc01a94d702ba031405480bd03d62a0c54c92c712ba2adc3508f528153380c6fb8231048100d60ae80a9006a0ebc0f580bd16ba469454c42418c5635f2067c08129ae057406280cf04810936a6b978a819f15bc1f580cf049a3a1c125c23d0465033e0678e1b017a092a067c62b019e095e2628e0e849b386405e963d137d092e2ab89be84830574062856f1c1a02f44df93ab1fe908d611e81a52ec6039210bc2172b7508ce01985a5208d03a6102802b1a265ab41d2916b2d2e101c02285250932500c353967080373adc0108007003603a2024cde51bce183422c801f009237b200dc01b1d21089628d96d68037006c932821d9baa00cc10e91552cb2) (q (ReplayFast.packedGroup 6 0x3abcbde84272826156c40f87d90fd21744113819b2ec60a14c1994bd22f608ec15586d480f301e475b80c500be560470a842d006602f482389bb0f2e3964bf48fee80f302b405984270a1e03142168079015214d454f4079a6725ef4704966b0636386c99c97bd1c1259acac0850f00f207cc08f8e0e80f34ce403c40b3a6720294260933907a21014bde8e1b2b02143c704966b0636017411c940a815b4ce46ea409f877a4a62047c7230a4a498cae1840707760ef4687932b074218840588b34810b18dc0c540799c22617470b406b9142188202ec6e50db6021202dc0131d7d01669598e2880a301e470e404b871620a44268466804f004c0c2401b96f63fea009c01b009601640b6965f003601440098027009605b41f5823d2652383c38391c70f56023409c8e1680b3004c06580508097009c00980591c29009e0d9801a8027013c013801b002618340b680458406093c12a804b055e0d8402281a680b3006c9f38050804f009c070801a804f0164013801b00b6349c3de8e0c80b7006c3de80e480b3016402d801b00a202b49f390c080b71ef400d40598036009c02c805b079e165c6e7405b80363db4b6a801a80b3006c02d87bd00a2006c073810700b1016e013801b0f7a016c0e0870702a2471c41295ba80b7006c02881050e42016600d8151025e01d2028c01b01c21ec400d80e1003601cc061801300b201446898e0a80a3004c7ec80131c16006c03980c30406093c11b95b2804f05b400dc01b01aa009a021c4870912565ca3e4027803600cc1f58021004e0164b5580f72412207c40b881d0fd245548c19665011e004c01380592b023f52013c0131d59007e2168a968037006c00f80432b02375200dc043003e344c101802b2b02006c213807b002618340138051155e095412783450096431402d81cb021a0dfc40b88232b7632fc02e404b868a2fa402540279a26080c015802680a3007c0218d132b020852021c0070086016405297bd00a20704033c8e102cd0146a6c850f084e0694024c3392cb9010e003801f2ff2017a00fc0130c1a019c0248043003e014403596ab1c1a02d470781152f7a3822035c60d0026007c705405180260124021860d00ce007c0288e148087019c0248dd52cf6006c21380c30a1e004c7578ebd04220e9421a806b1a66101c1f5860d0b9a156ca09809f0086207c40e846d1102460cb5c965d010a02cc85d921317d2083a059cecf0a4a3b52042d1a720110126003806700920164052850f084e0fac10894d901ca06942e6855b2826010c40f881d1102460cb5c965d03822384862816080cf01ec059814702e21234213842d229a019ca5b96ab001a0e0407b881f102e20743f48823230605f4bde8085063204547154085ad5603dc2138381103a460cbde931b109a207c3f480850ee6383c08a8e08810b021472782252e22395a0bec42726360f440378013192238cc71f8e3d0aae56ecb888e3710d239140ef86310d424e4461f867d1889019e00980c5091a10b4213856f00ce064c70c80c50aae2a840be81dc832715bc0428e5327562a82033c0131c8238cc0338e3e82e302cc0a380511c2a004c91594d90325051e0598dd5028e349c757933d102e208c75d95bb1d65051e75e801b091a109c75d88330ade10b40be40b38166029208fd3ab173502ce00394d90092109c02c80b311c2070408481e681670694287842707d61734021816302e2019e113824080b3004c02b404980a2017a021d2c90939009e1d2916b00865a5a00fc097074a07ba009c0b30c1a009c02c8067009205740398013091a10b40a3807d023e2d9c00f983b1cfe3a142138994828f009c033804902ba01cc009848d085a063c27b80a5084e123410194570571012602480b38066019c1f580b280930164013860d028e0f3c0cf9581023e01f45b38048833f019c02c8147004e05741f5860d01865364a2593a5021e061c0f9831f03a238420c3d4d90141051e033848d00b2009c0ae83eb0c1a109c0a38013033e06d427b82030eee515c0e981cb0a6610b461e4147a9b2512c0a3411f879e2c42033c05902ba00840c38067023e38540d9c7b101c1019e0ae802100ce061e306805902ba0084039807d00250116022824680fb080cacc96a3049e0dc41b2804b840600ac025938880b3057402c8073004260ec0c3815d00b201cc01085cd037a016403e9581036503be1e881f32c624f642b7848d01dd06ce013807d00b20574039802107a206cc0ecc10f010506ce2138ff12fa6027a02cc05902da3af202cc5cd02ba016401081bd00b2009c75c41ad82365aaa0c3c0272061056e1d2969680fb01f40ad802d02ba01cc0108427004e0a8c997959d03aa03dc0e08187035a13dca62415b82ba01f40398021004e056cc1d81ac82b705740398021004e17340ad81c1023606cc0ded62d2d2906ceac18128830f0fac2e686e504d1056e21385cd0dca038c09484f71759038e2ad9413046221f203ec15d0026009c0b6819f004206f423684f7084e1734a608bad102e1b6c372875d036607046b280e2804f009c93f815d004e01cc010807d07d6482440b95b918f6059a0a3c1c1233a4e94090810f05f6056a03ec02724fe01f2077c70f044101f60d2815d004e01cc01083eb0b9a482440b87b508d6061c0a3810f01de003403e418782ba) (ReplayFast.packedGroup 6 0x494065c005079e176c0a780cb11860f2a065c42d09ba275a033cd390009016600580170196019c06280590036054c005842d30f2049400b814f0eea00ba05fd67b0009016602c8017000a0f3c2ed860300ce052c062801b02a6002c2169879024a005c2ed85bb0b6601d433a8623076204c409c8237046638a203ac01b02a610b42dd8675026204e4a0c906480cf005c002967b00b3006c0a9800b085a61e40928017000a0f3c2ed80bf0da2016403383cb121e241c9c98131174a3f22033c6e9000a176cbbc848b08322e74a7c876b029d016600d815330f2049406280590cea29cc56087752c5211740334059826204e40b2805920c901361288255048a22ba017c7190ce900961ff81372931002e00b800524ca005c2ed80050036009449f8123011a002c00e83cf267600bc06a8701009a064400b86ef0036048c0a980750bb616fc2d987872be10136a7983cb009a53c40d040d5804a005c2ed800b000a0f3c99d802f003624fc091808d003a054c301856501aa61cc218865d00ea16cc407987f0c4103562ed800529e60f3c1e5804d2a2d00761cf98248017005c01280051f3a005c00d8025127e048c0468019018a02fc377870101aa002c00e8119020a064208cc017003624fc0918153101d04162ed987f23b6508c31082490b12070c2b840d5800a0f3c2ed83cb094a0684254809b8136060205fc19d002d023600283cf089e1bec295804880eb24348f48924809312ec25c950d082a10c2012c017000a176c00d967b1a4e578c963965f024600640a9807500920094c2d8fca80eb4004c0e900902721a844f4401b8036004c04680c7049a01d2046c01729b201d600d808d01aa041400980bf00e904160098f25267237aa06ac0130036023400b80d5020a147c863805b200e01d600980750f421e649da8e1c820b004c70e8013279640ca06ac017002606fc0bb9339276a57f40ba8797020a471c38381c0811b006c046801320564f9c75f408d802e006c0098027011a035480a8abb1d7d035628f83d32991023600990330026349c5bd90148037035400d80170bb600141e78071079611fc235817f01ba043404693391c2d0236084850f0bb600141e78071079611ac046410da9b2005a06ec0dd204a4f2c70a40dd802e0014915902510ce403206ac01b002e176c00283cf00e20f2c235817f01ba0424086811923de035208cc01702fe176c00283cf00e20f2c235801b01ba04248f78017021a042494b8853000a176c69388071e1104562a68190811b04e4046410d821204e4287808da52e023442940dd802e05fc2ed8005079e01c41e5846b08fe037400d408d87d24554423821901190376173880901ba40949e68e1481bb40941738809025a005c002842d1a4e219c5b489d481ab4ce46f2401b802e176c00283cf00e20f2c235801b01aa55d404140d58bb600141e78071079611fc7ff966b0009006e00d80170bb600141e78071079611fc0bf80d5200220249e68e0e81ab005c2ed8005079e01c41e5847f02fe031400b8005079e176c21695eb0a6e06840c894970b660eb400c809a8037005c2ed8005079e01c41e5847f02fe005c0028d27019e006c80040cf800a0f3c2ed95eb019714dc0a740c7a0564ce470e40c38a1e40aa05ac153016226da059c0b702de019a032c51f00c902c6098813920dd027e1e683bb0e46149499595c3255202c497e40918a4a101c391852524c618841dd809080d30e7c2c18c8d263a027c203406794fe2d040b58ac480932dec75992a11f89005e024801700ce004c932818480cf01a400b8049002602cc05a958129ae093402880c502a603740338e8b279644c2033c55b016a5604009918100ce20840f9879b0ade4ed454081311c5d02d60098177279605e2059c0132ff2061404b903d00f3004c80a903326863fda034c017009705b402d40178092005c02592652ff2535c0e081a500c31314072404b802e0124025958129ae09340a9914d018a018406e4067a30220843cd93b5019d01860308fcf026201e470d4061a30220843cd93b504ad014e26281288097012400b804b031e4f2c052404baff2535cad08053038100f635085530c6e2d2c8c98b48802f05b4003804902da0f3405992652aee005c75c8eb300ce3aaa00bc049016649940fb816d079a55dc75d840509ea100c963807108fe0f2c2f08061002e02dc75c8eb31d820fa401e843b0d42012a00bcebb00d200ac10181cb241a005c0f0842916da34fc75e8eb91d663b0431b814880d33abc75e84c51d610186024926503ee05b41e695771d760464034977303f246540308591018e2db4ab3988280d3329c75e8eb91d664d0c7578203241a093c0348254816701240b6821d079a147c10f84011baa3af41038eba80a70694072816700a6063a03cc0bd136d019e23a8866809305b4024807900ce3ada056c4c501cd019e027891b00be5604a368097204e40347f7805d8ba2154c113819b0bf24b2a024c16d00f20174024914d03490126bde914d084e143c0338049038101760b6805d00b502a67848c1d1e21024e1428efa80bb05b4003805d02da01e475c985d1d6652a4045405d82da3af4260842d084e143c049812d0f262c34292805d0e1e2c52049c16d2f7a3aac173816d00f601e424280a90406559c1278ca711fe024c0a693c08153)))) (q (q (ReplayFast.packedGroup 6 0x60a40474057873e01a46469819077a6092024c009000e49a40e78de70aa61d7440f881711022dbc04b823f1bda149c680927d0e460eb41dd83bd0035010e0218dd50012001c934842d272628ec1d2804880a30e940a040499d6e3ac475d85d104561b942a9887d0eb9010e004836b2b323752003c16d000d00be3ec9763044e50e4262823703ca60c40e040098012015a005c8232306055a004c04300920144005802f07a201bc2ed83cb29ba599c004807b032206742b2855f0b7e16cc0f882550ef20682005c043005e002c7f1806503365d8c113964b2f050196ac0800b1fa90146035802e809300bc021859700a20124004c3d100de176c1e5958129ba599ca5b83ad032206740048075073a18844b1876b31110146017914d00850126028802f0086165c0059581085a60342b7974f1499010e04685bd011a01942ed8049008600bc028800b0b3602c42138381102e208493080b500ee201c83a40b5884e0e044109261005e0f3c2ed800b26d22e2c71a95eb016a1b440ce4077879e176c03b833d045201c40bf8191033a41ccaa980752bd60682058c0b920f102360178065079e176c02480430016014476f8dd91dae48240cd8817011a45e4771968d100e3b6a046c5db0446067476c86d12bd602ea032c04300162ac4024808d00a20194043800b0026376476b85d10336156cbc19833098a45e48bd92cb03d21b6c0d78bb5111901960438ede8093010c0588049005e599c27a967b1a4e0f3c2ed80510016109c032870b1f7e01c40bf83cb019e11aca62810b210a07448004065884e13d401783cf0bb601440058ee31dae4cf476d881703a245544118ee1097e023c0bf857700323ba47df86230c42258c3508471046e0afc45082e5298a541406889568093002c0468049005e010c005859b001601440b68ed700ba022c76d4043801601ec017805100ca02c404685db079e06740c894f30da215340088fbf08e2010caf58ec30af9010e238800b01760404bed401180e2010c00840b5884e39142868a490e1602d471e40bb9dd2109c2868a492ae63b8423880b582fe3efa058c05100163f7204dc559282d025e36d86370be902360b68ee480cb002c2f2816d1d59016ebb182272c9650e2028c00b00263f940289265005d0146028809b00ce025c0278065018a023402d409b812e00bc019805100160934ac08fbf1fc63f547ef83e901b1025e032802f0016382c028806b801651b47f04065805e0194028800b2b023f5403580672d5501ae0f585971fc65d3c8c68c31103d0196032859700a20f54005824d2b02054c963840509ea382ca6c80970ade5d3c7ef800b1f7e132423a8af71692424431b909280cb01440058135000a06a401497f92a5203d202bc00b00263f92028c01300163f94005805700a1016e0058fe080af499402b405180a201262cb80e100910146028804900b60eb40a5816c80b7012407080510092002c02d816d1f7e24fc032806b200203fc08a93b080d70cfc3d58819022a0e0a032c07b127e176ca7981531c7a38d426497250e4238cc0ce8c2719fe247c0b4405b9aa205b202cc0710c85014601780512cf60144017965f0bb6349c963819d004a0642028c16d0093002c756402f8016015a00dc0bb0c41005e2ed80250339002e00d8013001600bc07b804900a2005c8158fd109a2387428782ea802f005c0058027255e006c00580490026014406280b48093043400bc017003600bc092800b004e597c005801b0026016c7e892a1206500be00580130092009caaf80c70026002c00b80490036009caaf8051018a00bc05a40498016005c0098027009200bc06180170016006c0138049005e004c02d902b1ade3f42017c3cf08f200bc03240498036002c0a980130162016c8fc89c8805f0f3c37d852b09760124a2e400b802e176c00283cf001601bc1e594f3003600bc23c8755085a01ac093956f032245340ce8683018a026c07482890d5e016431085b329b9026e0ce80050322176c1e7806f0796006402c86212b0201d634197be80b3137c02c402f802e176c00283cf001601bc1e5801b013600bc03381272ade064429b81a10b660602033c5db000a0f3c0378067079500be0058017000a026cb3d80c50bb60f3c03783cb011a10b40178537034200740c085b708ae2a92017c0170016026c002967b018a0234216801b02a6176c1e7806f079655bc05f802f0fee122c20c807514e62b0c2298ac080eb006c38c402f802e002c04d80052cf60314046956f017e176c1e7806f079611ac03a802f03021dbc61b40bf8016005c002809b2cf6176c1e7806f079611ac00d80be805f005c005809b000a59ec062808d085a006c0a9802e811b176c00283cf00de0f2c23d808d0342007422280cb094a12a421181808197176cc3480b38b66052a04dc0170bb600141e7800b00de0f2c00d80b3085a01ac093956f032245340ce85370032068401280c5013502fe0f6933901b902ce00b85db000a0f3c005806f0796019c035c01700165aac0024067894e053a02cc4e71549002e00d800b30f2049400b8005079e176c02c806701aa02fc06280cb020a240cb1492110166052c40785b700d502ce0af8a7301662afa082c005079e176c30185bb0295032e00b800b00360494c3c80cb00b1035600b801b00b2019c00c800b30f2) (q (ReplayFast.packedGroup 6 0xe0018015000e00240198003000e0024a6b802f2412207c3ec80e50ab6016a017c11b2b06039a00dc47102065f6a001c01b002a001c004807b005e013cbee81c100be1b94017842d05464cbc91383bb077a000c2b0820529e60984b8c817b04aa093ca2b818911fe1c3cae184ed00fe076c30f84430cce0ea42b485c4800710b41d7825b0e1e000c606402faba6027200dc009000e005400d802f006701ec04e81c1015a070437280e50ba2000c071402f81d6029200dc00900c6029200ac007002a006c0178029006500be004811b2fba560c072402980120474a6b932f00c2070200dc00904be0a8c00d81c1015a109c904881d230604f4029401b821e01ec1b5867704aa020c1dd83bd2b3e53cc0fe4015805e006c00a804f000e002401480338382017c0e686e503aa5f6a014d7dd005100be00d8015009e001c00482a3005315bc00193ab0155006e00a80070012097c1ea8009023a535c9d381c10ade4eac029804f075e070400d813b05a22d0c16e8bd4803713140b14015800e006c00a8029014a165c004821101d6070496a802f03aa109c01983bd29e609bc02986e5037606ac0e4403381d6070437293ad244e03dc16b80e4805f03ac0e081c504de02b2014c015003600cc003800901d600a4078802f074d00a6004800701d6070402f81d500520022017c0470866080c96a82928053109c37293ab00520dfc081881f005e058a014d3ab0af9005600d8007001200ec02183bb007200540cc814303a2055200ac10f042203ac01482a30346070400a8533245a1c3cc2480ac802b084496a959f2dd60dd4c22824311fe07fc354801501e64eec43740398012001c087801b00860eecacf96eb077a00ec1d3803301d600a4151856f007214cc91693ab182500e61ba833325ba091401c404383b2002201dc009000e043c00d803b0332050c01983e908da020c1519241024208dc2e8819b044e4c3201dc10f11b2354c014804707760ef42198d472b3e23fc01c85332d120a942c58c65041a18a48e6819680734bd401c8624806706640a1815907d2109c236803a8037001c0538008801731c496a400782da002c00380090092149c00d8043009e49a4203927d075a0ef40269209102e207440c88232306014401980551e1900ce1de83e5006501562138f1100ba3bb2028c375280a16dc3eb404d877a61ec783838307ca205c40c882300670a1c036400b800e0024024852700f6006c021803300aa3c341f29269009a3c8c93e900501b601449048ed31e72205c40e847102061b7c0054055800e0024024852700f6006c934804d24fa036c028870f00aa2e7c5f58f11201209dc76a405584c23bfc766822b05a23c9c36e8b8680a349f41ba809e8093006c021800700120144024926900aa109c904881d2306015c054960b1de63cbc02ec6db00d60ed4113983280af002493480552412205c411881f0fd249ac1de80771e120f9497685770412188a02acef11e0e4d0c78f40519e1a3cac934960b1e4501260248597006600240099269040a5a8c75b9209103e205c3f4882303ae0a3c7848ccf20020f94a9d92ed0ba2504411586e5087211bc04d97c68093013c1d6800924d26064045918d0aa6012440f881711021e34032401b9d7a015402180070012014402b856f10660e0c40f878d0a4e49a4203927d07760ef400d80910e52017421380851e6a143436d8c392a5a3152042c0850a1a18dc62940858706207c3ec8efb03d6024a02ecef11e423c9c0f5887e80a3001c004805700aa010c00388330ade0e0c410879b00ba0e0c40b8051051e3ca2028c383102e01441478ef3010a3cba028c0090a623ae4213838300a2205a02ec009006649a4778917f1e41015675e800700aa015c00440558086001c004807b00d20154293840724fa0eec1de801b01221ca40268641016246342a9805d103e22043c6808d0ba208ac04b900881633c8479a981d0a1a250c07b8cd504d901768c68553103e220402e8b9f2cd9013629388cf06d62834026405580d2002403d8033011646342a98049103e205c41088810f1a1e6c02a806580ca0236793822b0c6e1a8477f97c10b5d015633b853106ea515cc1c8e8903ca08040fa94a50c3e015468a80b72d860652045cf211e5201de1f4846d0ba2044a024d18d0aa6207c40b888100920174032c28f1e5e174404b405da2ae3c9a024d18d102e45542a98009006614c41ba804900ba3c7c2e897c70da21b943bf8783200257dc1a7405da31a205c2a98eb7084e014627b846d16de55cc2f48c52809300241ba80491e3e1744be386d10dca1e0c8008a952d450126004837507d25e8c004867d152a2acc12996730329010e0b6804300a2001c0048de91bb601246ef951504260f940fd8527102e208c1c58437299e03646eb4049800e002402b804300a237a42e8804880a305b402e8ef719ba0024003926900a23cc49a088171046022c786871b097e3cac2bb927d077a0192035c6db2505019693e81b70c450176004800700ba6274004800700ba01940358069106615bc15d8817104649f41de81b70c4615dc25f8eed1e163c1c0428f1080bb001c004806b00d201ec02888330576205c4118077051e3c24779805d1e5101de7788f0700ba612a035d68729520e84538404382da010a034d2690011010e0218ebc80cb) (ReplayFast.packedGroup 6 0x11d4099940714fa29fc01d852b073e015401e80348023004402d92af003900b602a805d2aad0096019801500a60384020811100a9005600e80250b2e006c019802d00b6001401f801500ad00b6008801b002d0046008801c804b007400d8033005a0024012402d805a015c0028024805b147c956802581c2016a00dc0250036021c02d4025806660ec0298023004a006c02d802700164f8c0264025804a00ecb46801c804b006c02d8027005a0e1c012402d803a006c02d803301c200b4904882124c251c40178b67011240d2012c02d0049006e00280330036008a025c2cf2cc901062958472805b001402d801380164f9c026400d80a2015423881012f21002e00e852700164ab402d400b81820072000c00124110016002802d07ae01bc2ed800b10d6005a005c00b00a500160058053001a001493f804d005a05fc00983d700de176c1e5846b2831004e07e8050801700b40058013005a176c26083d702ba005c03380592bc601440a9804b04c203ec09982d1157900b600680328027003401980130017002c0264013898213f4009848d00ba05ca009c10901fa012c2ed83d700de0f2ca79956f033a064403d805103421a0c2a29366800b00140c2400d803a5aac07b94d92b021834009802d1a6a043c0c381f3004e00e4025805100a600ec11185d705a20032016c013003a560430683d7005a037c93292c702a6116401c804d009601440298055044604ccc3a402d80260074a6c9581004e00e4026804b044610b406280bd00ba2a22009c01d2d5603dcb3594d7289601340098016802b1234039801480370074004c0092cd6006c2ad803f0b9a012c37282312f8d0026004803f2f7a014200dd5810071004ebdd8050801301341e8801b035a522c0168013007e00e4029804b0ab60f9c23686e50011006e01f8051009a0104372801a808306b4025403f802e56041269265007217348c0881700a25be4029400f874a082c0ad915d001e028c15e9546800310ec1f0842709ee11b440b881d1046211c426918326fe0e240d884d308c6078c24d8001007e01041a086b70cd20adcb2484110ffe150c32440038006020202ec0030199016e0018e9080af000c7d5405580063d4a029c0031e9501460018f3c809b000c79f404b80063d0a024c00319d5011e0018cee8087000c678403b80063d1201cc0031e8100d60018f4c8067000c7a8402f80063dca014c0031f3d009e0018dee804b000c7c2402380063d3a010d1c90006385404c860d00423a7c070816d1a4e3e5c2bc80231f064d042ab881f102e1e3441193971f4e34e47d786310b59008e03e80448043000c8a68098803b000c06b401780063d2200ac0350041004e08794d512310046b2f816c801b11d409f96468013089c10d4003803a000c00a920910421e6c90381e5102e4554947810b001a00440048d352d464004b34824e80070044004800d1a6a005400e80030026005c02783cf191a028475f401d8006004c00a8e1d001a00440048d351a4e005e0018013202a074481940158006004c8158069001900460018013207a005421680110006004c0c280092b02000c009902b084e03bc93f8078802b00240018013002a49a40e340158012004493480288023000c025400d8006009a003c3ff026e0cc2001c0030012001c005c19d000a512c934963100de0f3c35f91e30321001e0018005001234d4001800b000e052c00283cf0bb616dc2dd8cfd12c61a0430140078006052c00680150012000c00580070022053c0c48009000600340058015000a0f3c2ed96c10dce180a008c0050bb60074246842d079e004424b987f04fa1974198844500e224443648427131626143a68988802300141e78be70bb60044b608602802352640698010802b000c0c8800b000602cc67e400b8006003400580170321004614d828b0071002e001800d0012067400586bd0cee1cca005c0090006001c246800d033a176c3108191000a0f3c201838f0b1201ec00c842d0bb653cc341807504c6004400591e30256309448886be8017176ca7981170029001e0068003000e06440018005079e100c2ed85b319fa258ca4c819c800f000c0068007000a176c00480231a4e002c0ce94990c4201d40c840238bb60a0c0c8400d801200340014007800600141e785db2676001c0048003001a067400c80230bb60014a7983cf032201ec33b854d23c60044a4c86bf0256309448e8915122e1d043e640238006001c2168009001a067437885db0322009413194f30e06158c00ad6a300f6559c33b81b9115e199c9e38095088202ba006cb670009001e004800324d20012001c007002a002493f802f002a001c1e8800924d6000c00681ad241220748c19031091a008cb32400d891a10b472c800d207d00be00a8009000649a4814400d87a21014037948b021e59ac01d800d0e1e09c419883fd030603b200ac1a5000700bc001800707a200249358043002a49fc20284f5084e2e7c02380332ae608c42369000808f2e7c2138ff914923fc2021c0070086000a019c55b2f8e0ed4ab9402f8012001c0018015008649a41e8926b29ba49f4017839f006500be1e4802e80670a340198fe8805f0a34017404387a24f64004403b87a22364087829b05160d940a2803981920632019d00126864392017d009233643aa00ac0072b02))) (q (ReplayFast.packedGroup 4 0x31402680bd000600741cf805d003d000600e800f0002016c002801100a6008c23684f7001200cca3680272412582c410865f00761e6c36d95f9002e00c4823804c802f00741e8926b191a00a2008c01d0002016c002800f00a600d4011804b01ee5aaa000c00f0002006c029846d09ee197c368819d02d900060078053008e0124000803b002252a4019800300ba00741c088172f865a340114011803a003c02980470092000401d83a109ee11b4001842d00ba00d4a048c03009a14c4aeb802c801f000c00b4007aabe016a001c003003a49a402640038022014c00e8503005e016c003802700064c3c8eb803b00a205b46a88024800f00bc02d801100a6140c00e800f0046001c02893e91a4e00ea003c00f004600741e68007074a00842ed80588043013c246801d004200ca003c47f00e2003c011807b0086057401a80070a9a155c9b280450071001e01a847f00e2003c011802f00b60044029807b008600741e68383102e208c693804100764e5c01985db000e4d92007c02f00b6003c9db8034801f00f4028802f00b6057400e822d25b600e4bf1802b00e2003a01ec02f00b6007407c93b303ee00d2017c01100a6057400e802f2b42557c915805101ee4cdc01d402f800a008c00880530a06057400e8027018a000c126815300a2) (q (ReplayFast.packedGroup 3 0x10b4287805d000a023c2928d39006630ec3158022800b00740008011004e000c02e8015074200ec21680130012001c02a8005079e016c006817f10ca00cc2ee86310af2163462140158022009c00e800108060f3c2038525000d004e00480348023002401a80bd003a000400880550a4a013c00580c50a1e000c02e842d153d004600487390002013c00a800b0006031405e86a1138218dc011800502fe006402d8125237e29e2003c0090002002c01a804d004601542a986db0a2a502c00e80f7020e001a004c009004e004402d801300010046a36801c8013002401d80370002002c0268d9324110026000800b009e) (ReplayFast.packedGroup 0 0x7800100160134004801d0002000c00880270026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38553 : (runProg 6 (evenMask 217) (s38553,get4 s38553 0) p38553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h2 h8 h10 h21 h34 h36 h38 h44 h71 h72 h74 h85 h86 h88 h98 h103 h108 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s38553 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3593,(R (R Z7243 u10 10) u74 74),(R u1 Z9 1)⟩,⟨(R u88 Z1026 88),(R (R (R (R Z4803 u8 8) u36 36) u72 72) u86 86),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z2059 u72 72) u103 103),(R Z5753 u36 36),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨Z2796,(R Z6744 u71 71),Z2796,Z2796⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3816,Z7409,(R (R Z296 u72 72) u86 86)⟩,⟨(R u27 Z1368 27),Z4931,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2313 101),(R Z5958 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2976 121),Z6875,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z680,(R Z4084 u36 36),Z7790,Z680⟩,⟨Z1514,Z5147,Z1514,Z1514⟩,⟨(R u44 Z2441 44),(R Z6137 u71 71),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3201,Z6988,Z3201,Z3201⟩⟩,⟨⟨Z810,(R Z4588 u36 36),Z810,Z810⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R Z5441 u86 86),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2623,Z6378,Z2623,Z2623⟩,⟨(R Z3315 u120 120),(R Z7087 u71 71),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R (R Z7270 u10 10) u74 74),(R u65 Z31 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2117,(R Z5776 u36 36),Z2117,Z2117⟩,⟨(R (R Z2853 u103 103) u120 120),Z6768,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3858,Z7478,(R u27 Z531 27)⟩,⟨(R u91 Z1391 91),Z5023,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2354 u38 38),(R Z6031 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u44 Z3069 44),(R Z6896 u71 71),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z717,Z4206,Z7836,Z717⟩,⟨Z1542,(R Z5179 u120 120),Z1542,Z1542⟩,⟨Z2464,(R (R Z6179 u10 10) u74 74),Z2464,Z2464⟩,⟨Z3240,Z7023,Z3240,Z3240⟩⟩,⟨⟨(R u65 Z866 65),Z4688,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1851,(R Z5479 u86 86),Z1851,Z1851⟩,⟨Z2654,Z6590,Z2654,Z2654⟩,⟨Z3375,(R Z7146 u71 71),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3692,(R (R Z7292 u10 10) u74 74),(R u1 Z104 1)⟩,⟨(R Z1173 u24 24),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2211,Z5805,Z2211,Z2211⟩,⟨(R Z2885 u24 24),Z6790,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z596,(R (R Z3976 u8 8) u72 72),Z7533,Z596⟩,⟨(R u91 Z1425 91),Z5064,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,Z6070,Z2382,Z2382⟩,⟨(R u121 Z3137 121),(R (R Z6916 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z747,Z4392,Z747,Z747⟩,⟨(R u27 Z1572 27),Z5261,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2493 57),(R (R Z6219 u10 10) u74 74),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3269,(R (R (R Z7039 u10 10) u71 71) u74 74),Z3269,Z3269⟩⟩,⟨⟨Z929,(R (R (R Z4747 u8 8) u72 72) u120 120),Z929,Z929⟩,⟨(R u101 Z1898 101),(R Z5610 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2693,Z6684,Z2693,Z2693⟩,⟨Z3449,(R (R Z7174 u10 10) u74 74),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z187,Z3753,Z7373,Z187⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4893 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2242 44),Z5851,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2942 121),Z6837,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4016 u8 8) u72 72),Z7560,(R Z643 u5 5)⟩,⟨Z1496,(R (R Z5098 u86 86) u120 120),Z1496,Z1496⟩,⟨Z2414,Z6093,Z2414,Z2414⟩,⟨Z3175,Z6941,Z3175,Z3175⟩⟩,⟨⟨Z780,Z4536,Z780,Z780⟩,⟨(R u88 Z1634 88),(R (R Z5378 u36 36) u120 120),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2571,Z6316,Z2571,Z2571⟩,⟨Z3287,(R Z7064 u71 71),Z3287,Z3287⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z4767 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1969 37),(R Z5710 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2738 101),Z6723,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3512,(R (R Z7198 u10 10) u74 74),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3603,(R (R Z7247 u10 10) u74 74),(R u65 Z19 65)⟩,⟨Z1030,(R (R (R Z4808 u8 8) u72 72) u86 86),Z1030,Z1030⟩,⟨(R u57 Z2067 57),(R (R Z5757 u36 36) u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2803 u86 86) u120 120),(R (R Z6748 u10 10) u74 74),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3824,Z7439,(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1378 91),(R Z4957 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),(R (R Z5963 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2980 121),Z6879,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z687,Z4126,Z7806,Z687⟩,⟨Z1518,(R Z5154 u36 36),Z1518,Z1518⟩,⟨Z2445,(R Z6148 u71 71),Z2445,Z2445⟩,⟨Z3205,Z7004,Z3205,Z3205⟩⟩,⟨⟨Z819,Z4610,Z819,Z819⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z5454 u36 36) u86 86),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2632,Z6394,Z2632,Z2632⟩,⟨Z3321,(R Z7092 u71 71),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R (R Z7280 u10 10) u74 74),(R u65 Z62 65)⟩,⟨(R u21 Z1103 21),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u34 Z2134 34),(R (R Z5784 u36 36) u120 120),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R Z2858 u103 103),Z6774,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u91 Z548 91),Z3862,Z7482,(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),Z5028,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2361,Z6041,Z2361,Z2361⟩,⟨Z3096,(R Z6900 u71 71),Z3096,Z3096⟩⟩,⟨⟨Z721,(R Z4240 u120 120),Z7840,Z721⟩,⟨(R Z1550 u86 86),(R Z5187 u120 120),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2471,(R (R Z6198 u10 10) u74 74),Z2471,Z2471⟩,⟨Z3251,Z7027,Z3251,Z3251⟩⟩,⟨⟨Z887,(R Z4710 u120 120),Z887,Z887⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5545 u36 36),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2662,Z6614,Z2662,Z2662⟩,⟨Z3382,(R Z7159 u71 71),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3726,Z7303,(R u65 Z129 65)⟩,⟨(R u88 Z1232 88),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2220 u108 108),(R Z5813 u120 120),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2929 57),Z6797,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z3984 u8 8) u72 72),Z7538,(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1429 91),Z5072,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z6079,Z2388,Z2388⟩,⟨(R u121 Z3144 121),Z6923,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z757,Z4428,Z757,Z757⟩,⟨(R u91 Z1586 91),(R Z5299 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),(R (R Z6223 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3273,(R (R (R Z7047 u10 10) u71 71) u74 74),Z3273,Z3273⟩⟩,⟨⟨Z933,(R (R Z4751 u8 8) u72 72),Z933,Z933⟩,⟨(R u101 Z1903 101),(R Z5639 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2699 u120 120),Z6695,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3465,(R (R Z7182 u10 10) u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z191,Z3763,Z7386,Z191⟩,⟨Z1307,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1307,Z1307⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z5857 u120 120),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2947 57),Z6852,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z650,(R (R Z4026 u8 8) u72 72),Z7701,Z650⟩,⟨Z1501,Z5116,Z1501,Z1501⟩,⟨Z2427,Z6100,Z2427,Z2427⟩,⟨Z3186,Z6945,Z3186,Z3186⟩⟩,⟨⟨Z787,Z4544,Z787,Z787⟩,⟨(R u88 Z1643 88),Z5395,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2582,Z6327,Z2582,Z2582⟩,⟨Z3291,(R Z7068 u71 71),Z3291,Z3291⟩⟩,⟨⟨Z1003,(R (R Z4781 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u37 Z1973 37),Z5718,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2755,Z6728,Z2755,Z2755⟩,⟨Z3524,(R (R Z7204 u10 10) u74 74),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R (R Z7261 u10 10) u74 74),(R u65 Z23 65)⟩,⟨(R u88 Z1034 88),(R (R (R Z4812 u8 8) u72 72) u86 86),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z2086 u33 33),(R Z5761 u36 36),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z2811,(R (R Z6755 u10 10) u74 74),Z2811,Z2811⟩⟩,⟨⟨(R Z429 u10 10),Z3830,Z7458,(R Z429 u10 10)⟩,⟨(R u91 Z1382 91),Z5006,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2332,Z5972,Z2332,Z2332⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z6884 u10 10) u71 71) u74 74),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z700,Z4158,Z7810,Z700⟩,⟨Z1525,(R Z5161 u120 120),Z1525,Z1525⟩,⟨Z2449,(R Z6166 u71 71),Z2449,Z2449⟩,⟨Z3209,Z7008,Z3209,Z3209⟩⟩,⟨⟨Z826,(R Z4658 u120 120),Z826,Z826⟩,⟨Z1801,(R Z5463 u86 86),Z1801,Z1801⟩,⟨Z2644,Z6518,Z2644,Z2644⟩,⟨Z3339,(R Z7122 u71 71),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3663,(R (R Z7284 u10 10) u74 74),Z88⟩,⟨Z1113,(R (R Z4854 u8 8) u72 72),Z1113,Z1113⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z5790,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2864,Z6778,Z2864,Z2864⟩⟩,⟨⟨(R u91 Z557 91),Z3874,Z7486,(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),Z5034,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2371,Z6046,Z2371,Z2371⟩,⟨(R Z3102 u108 108),(R (R Z6906 u10 10) u74 74),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z726,(R Z4274 u36 36),Z7846,Z726⟩,⟨(R u27 Z1554 27),Z5192,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2481,(R (R Z6203 u10 10) u74 74),Z2481,Z2481⟩,⟨Z3259,Z7031,Z3259,Z3259⟩⟩,⟨⟨Z901,Z4724,Z901,Z901⟩,⟨(R u37 Z1879 37),Z5591,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2675,Z6657,Z2675,Z2675⟩,⟨Z3388,(R Z7163 u71 71),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3739,Z7315,(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R (R u88 (R (R Z1251 u72 72) u86 86) 88) u120 120),(R (R Z4876 u8 8) u72 72),(R (R u88 (R (R Z1251 u72 72) u86 86) 88) u120 120),(R (R u88 (R (R Z1251 u72 72) u86 86) 88) u120 120)⟩,⟨(R u44 Z2226 44),(R Z5832 u120 120),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2933 121),Z6802,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z621,(R (R Z3998 u8 8) u72 72),Z7543,Z621⟩,⟨(R u21 Z1455 21),Z5083,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2399,Z6084,Z2399,Z2399⟩,⟨Z3158,Z6928,Z3158,Z3158⟩⟩,⟨⟨(R Z771 u71 71),(R Z4474 u36 36),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1596 91),(R (R Z5317 u36 36) u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2548,(R (R Z6230 u10 10) u74 74),Z2548,Z2548⟩,⟨Z3278,(R (R (R Z7051 u10 10) u71 71) u74 74),Z3278,Z3278⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4757 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1935 101),(R Z5659 u120 120),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6712,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3475,(R (R Z7186 u10 10) u74 74),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3786,Z7391,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1351,(R (R Z4903 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u37 Z2285 37),(R Z5869 u120 120),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2951 57),Z6859,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z668,(R (R Z4038 u8 8) u72 72),Z7770,Z668⟩,⟨Z1505,Z5125,Z1505,Z1505⟩,⟨(R Z2433 u103 103),(R (R (R Z6104 u10 10) u71 71) u74 74),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3193,Z6953,Z3193,Z3193⟩⟩,⟨⟨(R Z799 u8 8),(R Z4560 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u88 Z1649 88),Z5405,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2591 u98 98),Z6335,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3297,(R Z7076 u71 71),Z3297,Z3297⟩⟩,⟨⟨(R Z1014 u24 24),(R (R Z4793 u8 8) u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z5734 u120 120),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2768,(R Z6732 u71 71),Z2768,Z2768⟩,⟨Z3563,(R (R Z7210 u10 10) u74 74),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R (R Z7266 u10 10) u74 74),(R u65 Z27 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4827 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u121 Z2102 121),(R Z5771 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2827,(R (R Z6760 u10 10) u74 74),Z2827,Z2827⟩⟩,⟨⟨(R Z455 u74 74),Z3839,Z7474,(R Z455 u74 74)⟩,⟨(R u91 Z1387 91),(R Z5015 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,Z6016,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6890 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z707,Z4180,Z7817,Z707⟩,⟨Z1530,(R Z5174 u120 120),Z1530,Z1530⟩,⟨(R u44 Z2453 44),(R (R Z6174 u10 10) u74 74),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3233,Z7013,Z3233,Z3233⟩⟩,⟨⟨Z830,Z4670,Z830,Z830⟩,⟨(R Z1814 u103 103),(R (R (R Z5469 u36 36) u86 86) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2648,Z6572,Z2648,Z2648⟩,⟨Z3353,(R Z7140 u71 71),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3670,(R (R Z7288 u10 10) u74 74),(R u1 Z99 1)⟩,⟨(R u21 Z1160 21),(R (R Z4858 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 Z2172 44),Z5796,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2871,Z6785,Z2871,Z2871⟩⟩,⟨⟨(R u44 Z574 44),Z3883,Z7518,(R u44 Z574 44)⟩,⟨(R u91 Z1421 91),Z5054,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2378,Z6065,Z2378,Z2378⟩,⟨(R u57 Z3112 57),(R (R Z6912 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z733,Z4308,Z733,Z733⟩,⟨(R u27 Z1564 27),(R Z5221 u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2485,(R (R Z6211 u10 10) u74 74),Z2485,Z2485⟩,⟨Z3264,Z7035,Z3264,Z3264⟩⟩,⟨⟨Z913,(R (R (R Z4741 u8 8) u36 36) u72 72),Z913,Z913⟩,⟨(R u101 Z1890 101),(R Z5604 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2683,Z6673,Z2683,Z2683⟩,⟨Z3443,(R Z7168 u71 71),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z176,Z3746,Z7349,Z176⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4888 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2233 44),(R Z5847 u120 120),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2938 121),Z6830,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z637,(R (R Z4006 u8 8) u72 72),Z7555,Z637⟩,⟨Z1483,(R Z5090 u86 86),Z1483,Z1483⟩,⟨Z2407,Z6088,Z2407,Z2407⟩,⟨Z3169,Z6935,Z3169,Z3169⟩⟩,⟨⟨(R Z775 u71 71),Z4512,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1618,(R Z5373 u36 36),Z1618,Z1618⟩,⟨(R u34 Z2558 34),Z6282,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3282,(R Z7059 u71 71),Z3282,Z3282⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4761 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1959 37),(R (R Z5668 u36 36) u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6716,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3495,(R (R Z7193 u10 10) u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3810,Z7405,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1357 u74 74),Z4918,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2304 101),Z5953,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2955 57),Z6870,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z673,Z4050,Z7783,Z673⟩,⟨Z1509,Z5136,Z1509,Z1509⟩,⟨Z2437,(R Z6126 u71 71),Z2437,Z2437⟩,⟨Z3197,Z6957,Z3197,Z3197⟩⟩,⟨⟨Z804,(R (R Z4576 u36 36) u120 120),Z804,Z804⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5414 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2600,Z6348,Z2600,Z2600⟩,⟨Z3306,(R Z7080 u71 71),Z3306,Z3306⟩⟩,⟨⟨Z1019,(R (R Z4797 u8 8) u72 72),Z1019,Z1019⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z5747 u120 120),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R Z2777 u38 38),(R Z6739 u71 71),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3572,(R (R Z7214 u10 10) u74 74),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3595,(R (R Z7244 u10 10) u74 74),(R u1 Z10 1)⟩,⟨(R u88 Z1027 88),(R (R (R Z4804 u8 8) u72 72) u86 86),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),(R Z5754 u36 36),(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R Z2800 u120 120),(R Z6745 u71 71),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3818,Z7410,(R (R Z297 u72 72) u86 86)⟩,⟨(R u27 Z1371 27),Z4946,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2316 101),(R Z5960 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2977 121),Z6876,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z681,Z4094,Z7793,Z681⟩,⟨Z1515,(R Z5148 u36 36),Z1515,Z1515⟩,⟨(R u44 Z2442 44),(R Z6138 u71 71),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3202,Z6990,Z3202,Z3202⟩⟩,⟨⟨Z813,Z4600,Z813,Z813⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R Z5443 u86 86),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2626,Z6389,Z2626,Z2626⟩,⟨(R Z3316 u120 120),(R Z7089 u71 71),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R (R Z7271 u10 10) u74 74),(R u65 Z32 65)⟩,⟨(R u21 Z1100 21),(R (R Z4838 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u44 (R u34 Z2119 34) 44),(R (R Z5779 u36 36) u120 120),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6770,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3859,Z7479,(R u91 Z541 91)⟩,⟨(R u91 Z1392 91),(R Z5025 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2355 u38 38),(R Z6032 u71 71),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3074,(R Z6897 u71 71),Z3074,Z3074⟩⟩,⟨⟨(R Z718 u74 74),Z4210,Z7837,(R Z718 u74 74)⟩,⟨Z1545,Z5180,Z1545,Z1545⟩,⟨Z2465,(R (R Z6189 u10 10) u74 74),Z2465,Z2465⟩,⟨Z3245,Z7024,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z872 65),(R Z4696 u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1854,(R Z5488 u86 86),Z1854,Z1854⟩,⟨Z2656,Z6594,Z2656,Z2656⟩,⟨Z3376,(R Z7148 u71 71),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3694,Z7296,(R u65 Z116 65)⟩,⟨(R u88 Z1181 88),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2214,(R Z5807 u120 120),Z2214,Z2214⟩,⟨(R u57 Z2915 57),Z6791,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z608,(R (R Z3978 u8 8) u72 72),Z7534,Z608⟩,⟨(R u91 Z1426 91),Z5065,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2383,Z6072,Z2383,Z2383⟩,⟨(R u121 Z3138 121),Z6917,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z751,Z4402,Z751,Z751⟩,⟨(R u91 Z1580 91),(R Z5271 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2499 57),(R (R Z6220 u10 10) u74 74),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3270,(R (R (R Z7042 u10 10) u71 71) u74 74),Z3270,Z3270⟩⟩,⟨⟨(R Z930 u86 86),(R (R Z4748 u8 8) u72 72),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 Z1899 101),(R Z5612 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2695 u120 120),Z6686,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3455,(R (R Z7177 u10 10) u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3754,Z7376,(R Z188 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5852,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2943 121),Z6848,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4020 u8 8) u72 72),Z7566,(R Z644 u5 5)⟩,⟨(R Z1498 u85 85),(R Z5100 u86 86),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2415,Z6094,Z2415,Z2415⟩,⟨Z3176,Z6942,Z3176,Z3176⟩⟩,⟨⟨Z781,(R Z4538 u120 120),Z781,Z781⟩,⟨Z1635,(R Z5379 u36 36),Z1635,Z1635⟩,⟨Z2574,Z6318,Z2574,Z2574⟩,⟨Z3288,(R Z7065 u71 71),Z3288,Z3288⟩⟩,⟨⟨Z985,(R (R Z4772 u8 8) u72 72),Z985,Z985⟩,⟨(R u37 Z1970 37),(R (R Z5713 u36 36) u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2740 101),Z6725,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3517,(R (R Z7199 u10 10) u74 74),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R (R Z7257 u10 10) u74 74),(R u65 Z20 65)⟩,⟨Z1031,(R (R (R (R Z4809 u8 8) u72 72) u86 86) u120 120),Z1031,Z1031⟩,⟨(R u57 Z2070 57),(R Z5758 u36 36),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z6749 u10 10) u74 74),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3825,Z7440,(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1379 91),(R Z4959 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2325,(R (R Z5964 u10 10) u74 74),Z2325,Z2325⟩,⟨(R u121 Z2981 121),Z6881,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z691,Z4146,Z7807,Z691⟩,⟨Z1519,(R Z5155 u36 36),Z1519,Z1519⟩,⟨(R u44 Z2446 44),(R Z6154 u71 71),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3206,Z7005,Z3206,Z3206⟩⟩,⟨⟨Z822,Z4614,Z822,Z822⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z5460 u86 86) u120 120),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2639,Z6398,Z2639,Z2639⟩,⟨Z3322,(R Z7093 u71 71),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R (R Z7281 u10 10) u74 74),(R u65 Z64 65)⟩,⟨(R u21 Z1104 21),(R (R Z4847 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z5785 u36 36) u120 120),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2860,Z6775,Z2860,Z2860⟩⟩,⟨⟨(R u91 Z550 91),Z3864,Z7483,(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),Z5029,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2367,Z6042,Z2367,Z2367⟩,⟨(R Z3099 u108 108),(R (R Z6901 u10 10) u74 74),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4256 u86 86),Z7842,(R Z722 u74 74)⟩,⟨(R Z1551 u86 86),(R Z5188 u120 120),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2475,(R (R Z6199 u10 10) u74 74),Z2475,Z2475⟩,⟨Z3252,Z7028,Z3252,Z3252⟩⟩,⟨⟨Z894,(R Z4712 u120 120),Z894,Z894⟩,⟨(R Z1867 u98 98),(R (R Z5547 u36 36) u120 120),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2665,Z6618,Z2665,Z2665⟩,⟨Z3384,(R Z7160 u71 71),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3727,Z7309,(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u86 86) 88),(R (R Z4869 u8 8) u72 72),(R u88 (R (R Z1248 u72 72) u86 86) 88),(R u88 (R (R Z1248 u72 72) u86 86) 88)⟩,⟨(R Z2221 u108 108),Z5814,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2930 121),Z6798,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z3988 u8 8) u72 72),Z7540,(R Z616 u108 108)⟩,⟨(R u91 Z1430 91),(R Z5078 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,Z6080,Z2389,Z2389⟩,⟨(R u121 Z3149 121),Z6924,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z760,Z4448,Z760,Z760⟩,⟨(R u91 Z1590 91),(R Z5307 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,(R (R Z6224 u10 10) u74 74),Z2537,Z2537⟩,⟨Z3274,(R (R (R Z7048 u10 10) u71 71) u74 74),Z3274,Z3274⟩⟩,⟨⟨(R Z934 u86 86),(R (R (R Z4753 u8 8) u72 72) u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5648 u120 120),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2700,Z6696,Z2700,Z2700⟩,⟨Z3469,(R (R Z7183 u10 10) u74 74),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3776,Z7387,(R Z192 u72 72)⟩,⟨Z1329,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1329,Z1329⟩,⟨Z2276,(R Z5858 u120 120),Z2276,Z2276⟩,⟨(R u57 Z2948 57),Z6855,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z656,(R (R Z4028 u8 8) u72 72),Z7719,Z656⟩,⟨Z1502,(R Z5117 u36 36),Z1502,Z1502⟩,⟨(R Z2429 u103 103),(R (R (R Z6101 u10 10) u71 71) u74 74),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3187,Z6948,Z3187,Z3187⟩⟩,⟨⟨Z789,Z4548,Z789,Z789⟩,⟨(R u88 Z1646 88),(R Z5399 u120 120),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2585,Z6330,Z2585,Z2585⟩,⟨Z3293,(R Z7071 u71 71),Z3293,Z3293⟩⟩,⟨⟨Z1005,(R (R (R Z4784 u8 8) u72 72) u86 86),Z1005,Z1005⟩,⟨(R u37 Z1974 37),(R Z5721 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2758,Z6729,Z2758,Z2758⟩,⟨Z3525,(R (R Z7206 u10 10) u74 74),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R (R Z7262 u10 10) u74 74),(R u65 Z24 65)⟩,⟨Z1035,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1035,Z1035⟩,⟨(R u121 Z2093 121),(R Z5768 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2813,(R (R Z6756 u10 10) u74 74),Z2813,Z2813⟩⟩,⟨⟨(R u65 Z443 65),Z3833,Z7460,(R u65 Z443 65)⟩,⟨(R u91 Z1383 91),(R Z5008 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2335,Z5986,Z2335,Z2335⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6885 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z701,Z4162,Z7811,Z701⟩,⟨Z1526,Z5162,Z1526,Z1526⟩,⟨Z2450,(R (R Z6169 u10 10) u74 74),Z2450,Z2450⟩,⟨Z3210,Z7010,Z3210,Z3210⟩⟩,⟨⟨(R Z827 u72 72),(R Z4660 u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1811,(R (R Z5464 u36 36) u86 86),Z1811,Z1811⟩,⟨Z2645,Z6569,Z2645,Z2645⟩,⟨Z3341,(R Z7124 u71 71),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,(R (R Z7285 u10 10) u74 74),(R u1 Z89 1)⟩,⟨Z1114,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1114,Z1114⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z5792 u120 120),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2865,Z6779,Z2865,Z2865⟩⟩,⟨⟨(R u91 Z558 91),Z3875,Z7488,(R u91 Z558 91)⟩,⟨(R u27 Z1402 27),Z5035,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2374,Z6047,Z2374,Z2374⟩,⟨(R Z3103 u108 108),(R (R Z6908 u10 10) u74 74),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z728,Z4292,Z7848,Z728⟩,⟨(R u27 Z1558 27),(R Z5210 u86 86),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2482 u108 108),(R (R Z6204 u10 10) u74 74),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3260,Z7032,Z3260,Z3260⟩⟩,⟨⟨(R Z906 u2 2),Z4726,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u37 Z1880 37),(R Z5594 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2676,Z6658,Z2676,Z2676⟩,⟨Z3390,(R Z7165 u71 71),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3742,Z7317,(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R (R Z4885 u8 8) u72 72) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨(R u44 Z2227 44),(R Z5839 u120 120),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2934 121),Z6803,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z630,(R (R Z4000 u8 8) u72 72),Z7544,Z630⟩,⟨Z1470,(R Z5084 u120 120),Z1470,Z1470⟩,⟨Z2403,Z6085,Z2403,Z2403⟩,⟨Z3160,Z6929,Z3160,Z3160⟩⟩,⟨⟨(R Z772 u71 71),(R Z4498 u120 120),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1597 91),(R Z5322 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u34 Z2553 34),Z6238,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3279,(R (R (R Z7052 u10 10) u71 71) u74 74),Z3279,Z3279⟩⟩,⟨⟨(R u27 Z954 27),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1939 101),Z5661,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2712 37),(R Z6713 u71 71),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3488,(R (R Z7187 u10 10) u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z247,Z3787,Z7400,Z247⟩,⟨(R Z1354 u74 74),Z4904,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2290 37),(R Z5870 u120 120),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2952 57),Z6861,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z669,(R (R Z4040 u8 8) u72 72),Z7771,Z669⟩,⟨Z1506,Z5127,Z1506,Z1506⟩,⟨(R Z2434 u103 103),(R Z6106 u71 71),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3194,Z6954,Z3194,Z3194⟩⟩,⟨⟨(R Z801 u8 8),(R Z4564 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u88 Z1650 88),(R Z5408 u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2592 u98 98),Z6345,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3300,(R Z7077 u71 71),Z3300,Z3300⟩⟩,⟨⟨(R Z1015 u24 24),(R (R Z4794 u8 8) u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5735,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2771,(R Z6733 u71 71),Z2771,Z2771⟩,⟨Z3564,(R (R Z7211 u10 10) u74 74),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R (R Z7267 u10 10) u74 74),(R u65 Z28 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2106 121),(R Z5772 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2829,(R (R Z6761 u10 10) u74 74),Z2829,Z2829⟩⟩,⟨⟨Z512,Z3840,Z7475,Z512⟩,⟨(R u91 Z1388 91),(R (R Z5017 u36 36) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2350 u38 38),Z6022,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6892 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z711,Z4184,Z7833,Z711⟩,⟨Z1533,Z5175,Z1533,Z1533⟩,⟨(R u44 Z2454 44),(R (R Z6175 u10 10) u74 74),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3234,Z7014,Z3234,Z3234⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4676,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1815,(R (R Z5470 u36 36) u86 86),Z1815,Z1815⟩,⟨Z2649,Z6578,Z2649,Z2649⟩,⟨Z3359,(R Z7141 u71 71),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3689,(R (R Z7289 u10 10) u74 74),(R u1 Z100 1)⟩,⟨(R u21 Z1162 21),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u44 Z2175 44),(R Z5798 u120 120),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2873,Z6787,Z2873,Z2873⟩⟩,⟨⟨Z582,Z3884,Z7519,Z582⟩,⟨(R u91 Z1422 91),Z5055,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2379,Z6066,Z2379,Z2379⟩,⟨(R u57 Z3117 57),(R (R Z6913 u10 10) u74 74),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z739,(R Z4320 u86 86),Z739,Z739⟩,⟨(R u27 Z1565 27),Z5235,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2486 u108 108),(R (R Z6214 u10 10) u74 74),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3265,Z7036,Z3265,Z3265⟩⟩,⟨⟨Z918,(R (R Z4742 u8 8) u72 72),Z918,Z918⟩,⟨(R u101 Z1891 101),Z5606,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2687,Z6675,Z2687,Z2687⟩,⟨Z3445,(R Z7169 u71 71),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z177,Z3749,Z7365,Z177⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4889 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2235 44),(R Z5848 u120 120),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2939 121),Z6833,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4008 u8 8) u72 72),Z7556,(R Z639 u5 5)⟩,⟨Z1489,(R Z5091 u86 86),Z1489,Z1489⟩,⟨Z2408,Z6089,Z2408,Z2408⟩,⟨Z3172,Z6937,Z3172,Z3172⟩⟩,⟨⟨(R Z776 u71 71),(R Z4516 u36 36),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1622,(R Z5375 u36 36),Z1622,Z1622⟩,⟨(R u34 Z2560 34),Z6286,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3283,(R Z7060 u71 71),Z3283,Z3283⟩⟩,⟨⟨(R u91 Z977 91),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1960 37),Z5691,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2729 101),Z6717,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3508,(R (R Z7194 u10 10) u74 74),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3811,Z7406,(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R Z1358 u74 74),(R Z4922 u86 86),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2307 101),Z5954,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2973 121),Z6871,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z674,Z4054,Z7784,Z674⟩,⟨Z1511,(R Z5138 u36 36),Z1511,Z1511⟩,⟨Z2438,(R Z6133 u71 71),Z2438,Z2438⟩,⟨Z3198,Z6958,Z3198,Z3198⟩⟩,⟨⟨Z806,(R Z4578 u36 36),Z806,Z806⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5431 u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2606,Z6358,Z2606,Z2606⟩,⟨Z3309,(R Z7081 u71 71),Z3309,Z3309⟩⟩,⟨⟨(R u88 Z1021 88),(R (R (R Z4800 u8 8) u72 72) u86 86),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z5748 u120 120),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R Z2778 u38 38),(R Z6740 u71 71),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3574,(R (R Z7239 u10 10) u74 74),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3599,(R (R Z7245 u10 10) u74 74),(R u1 Z15 1)⟩,⟨(R u88 Z1028 88),(R (R (R Z4806 u8 8) u72 72) u86 86),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),(R Z5755 u36 36),(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6746 u71 71),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R Z298 u86 86),Z3820,Z7435,(R Z298 u86 86)⟩,⟨(R u27 Z1375 27),(R Z4954 u86 86),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u101 Z2317 101),(R (R Z5961 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2978 121),Z6877,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z685,(R Z4108 u120 120),Z7803,Z685⟩,⟨Z1516,(R Z5150 u36 36),Z1516,Z1516⟩,⟨Z2443,(R Z6139 u71 71),Z2443,Z2443⟩,⟨Z3203,Z7001,Z3203,Z3203⟩⟩,⟨⟨Z815,(R Z4606 u120 120),Z815,Z815⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R Z5444 u36 36) u86 86),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨Z2627,Z6390,Z2627,Z2627⟩,⟨Z3317,(R Z7090 u71 71),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R (R Z7278 u10 10) u74 74),(R u65 Z33 65)⟩,⟨(R u21 Z1101 21),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u34 Z2122 34),(R Z5780 u36 36),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R (R Z2856 u103 103) u120 120),Z6771,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3860,Z7480,(R u91 Z544 91)⟩,⟨(R u91 Z1393 91),Z5026,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2358,(R (R Z6034 u10 10) u74 74),Z2358,Z2358⟩,⟨Z3089,(R Z6898 u71 71),Z3089,Z3089⟩⟩,⟨⟨(R Z719 u74 74),(R Z4214 u36 36),Z7838,(R Z719 u74 74)⟩,⟨(R Z1547 u86 86),(R Z5183 u120 120),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2469,(R (R Z6190 u10 10) u74 74),Z2469,Z2469⟩,⟨Z3246,Z7025,Z3246,Z3246⟩⟩,⟨⟨(R Z878 u85 85),Z4700,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1863,(R (R Z5504 u86 86) u120 120),Z1863,Z1863⟩,⟨Z2658,Z6608,Z2658,Z2658⟩,⟨Z3378,(R Z7151 u71 71),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3696,Z7299,(R u65 Z117 65)⟩,⟨(R u88 Z1183 88),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z2217 u108 108),(R Z5811 u120 120),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2920 57),Z6792,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z3980 u8 8) u72 72),Z7535,(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1427 91),Z5066,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2385,Z6077,Z2385,Z2385⟩,⟨(R u121 Z3142 121),Z6918,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z753,Z4404,Z753,Z753⟩,⟨(R u91 Z1584 91),Z5286,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2516 121),(R (R Z6221 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3271,(R (R (R Z7044 u10 10) u71 71) u74 74),Z3271,Z3271⟩⟩,⟨⟨(R Z931 u86 86),(R (R Z4749 u8 8) u72 72),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 Z1901 101),(R (R Z5613 u36 36) u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2696 u120 120),Z6690,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3460,(R (R Z7179 u10 10) u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3756,Z7383,(R Z189 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4895 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5853 u120 120),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2944 121),Z6850,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z647,(R (R Z4022 u8 8) u72 72),Z7699,Z647⟩,⟨(R Z1499 u85 85),(R Z5105 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2418,Z6095,Z2418,Z2418⟩,⟨Z3178,Z6943,Z3178,Z3178⟩⟩,⟨⟨Z783,(R Z4540 u120 120),Z783,Z783⟩,⟨(R u88 Z1640 88),Z5384,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2578,Z6319,Z2578,Z2578⟩,⟨Z3289,(R Z7066 u71 71),Z3289,Z3289⟩⟩,⟨⟨Z989,(R (R Z4777 u8 8) u72 72),Z989,Z989⟩,⟨(R u37 Z1971 37),(R Z5714 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2753,Z6726,Z2753,Z2753⟩,⟨Z3519,(R (R Z7200 u10 10) u74 74),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R (R Z7259 u10 10) u74 74),(R u65 Z21 65)⟩,⟨(R u88 Z1032 88),(R (R (R Z4810 u8 8) u72 72) u86 86),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u57 Z2076 57),(R Z5759 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2806,(R (R Z6750 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3828,Z7442,(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1380 91),Z4995,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2329,Z5969,Z2329,Z2329⟩,⟨(R u121 Z2982 121),Z6882,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4150 u36 36),Z7808,(R Z697 u10 10)⟩,⟨Z1520,Z5158,Z1520,Z1520⟩,⟨(R u44 Z2447 44),(R Z6158 u71 71),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3207,Z7006,Z3207,Z3207⟩⟩,⟨⟨(R Z824 u72 72),Z4616,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z5461 u86 86),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2641,Z6497,Z2641,Z2641⟩,⟨Z3326,(R Z7094 u71 71),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R (R Z7282 u10 10) u74 74),(R u65 Z67 65)⟩,⟨(R u21 Z1105 21),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5787 u36 36),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2861,Z6776,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z554 91),Z3866,Z7484,(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),(R Z5032 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2368,Z6043,Z2368,Z2368⟩,⟨Z3100,(R (R Z6902 u10 10) u74 74),Z3100,Z3100⟩⟩,⟨⟨(R Z723 u74 74),Z4264,Z7844,(R Z723 u74 74)⟩,⟨(R Z1552 u86 86),(R Z5189 u120 120),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2476,(R (R Z6201 u10 10) u74 74),Z2476,Z2476⟩,⟨Z3257,Z7029,Z3257,Z3257⟩⟩,⟨⟨Z896,(R Z4716 u120 120),Z896,Z896⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5549 u36 36),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2668 u36 36),Z6622,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3385,(R Z7161 u71 71),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3729,Z7312,(R Z139 u71 71)⟩,⟨(R (R u88 (R Z1249 u86 86) 88) u120 120),(R (R Z4870 u8 8) u72 72),(R (R u88 (R Z1249 u86 86) 88) u120 120),(R (R u88 (R Z1249 u86 86) 88) u120 120)⟩,⟨Z2222,Z5816,Z2222,Z2222⟩,⟨(R u121 Z2931 121),Z6800,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R (R Z3992 u8 8) u72 72) u86 86),Z7541,(R (R Z617 u74 74) u108 108)⟩,⟨Z1447,Z5081,Z1447,Z1447⟩,⟨Z2392,Z6082,Z2392,Z2392⟩,⟨(R u121 Z3150 121),Z6926,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z763,(R Z4456 u120 120),Z763,Z763⟩,⟨(R u91 Z1591 91),(R Z5309 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,(R (R Z6225 u10 10) u74 74),Z2541,Z2541⟩,⟨Z3275,(R (R (R Z7049 u10 10) u71 71) u74 74),Z3275,Z3275⟩⟩,⟨⟨(R Z935 u86 86),(R (R Z4755 u8 8) u72 72),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 Z1933 101),(R Z5649 u120 120),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u37 Z2703 37),Z6702,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3470,(R (R Z7184 u10 10) u74 74),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3780,Z7388,(R Z193 u72 72)⟩,⟨(R Z1330 u10 10),(R (R Z4901 u8 8) u72 72),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2278 37),(R Z5863 u120 120),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2949 57),Z6857,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z665,(R (R Z4032 u8 8) u72 72),Z7721,Z665⟩,⟨Z1503,Z5120,Z1503,Z1503⟩,⟨(R Z2430 u103 103),(R (R (R Z6102 u10 10) u71 71) u74 74),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3188,Z6950,Z3188,Z3188⟩⟩,⟨⟨Z790,Z4550,Z790,Z790⟩,⟨(R u88 Z1647 88),Z5403,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2588 u98 98),Z6333,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3294,(R Z7073 u71 71),Z3294,Z3294⟩⟩,⟨⟨(R Z1011 u24 24),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2011,Z5723,Z2011,Z2011⟩,⟨Z2764,Z6730,Z2764,Z2764⟩,⟨Z3539,(R (R Z7207 u10 10) u74 74),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R (R Z7263 u10 10) u74 74),(R u65 Z25 65)⟩,⟨Z1039,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1039,Z1039⟩,⟨(R u121 Z2096 121),(R Z5769 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2815,(R (R Z6758 u10 10) u74 74),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z447 65),Z3835,Z7463,(R u65 Z447 65)⟩,⟨(R u91 Z1384 91),Z5010,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2336,Z6006,Z2336,Z2336⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6886 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z705,(R Z4174 u120 120),Z7814,Z705⟩,⟨Z1527,Z5163,Z1527,Z1527⟩,⟨Z2451,(R (R Z6170 u10 10) u74 74),Z2451,Z2451⟩,⟨Z3211,Z7011,Z3211,Z3211⟩⟩,⟨⟨(R Z828 u72 72),Z4662,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1812 u103 103),(R (R Z5466 u36 36) u86 86),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2646,Z6570,Z2646,Z2646⟩,⟨Z3351,(R Z7126 u71 71),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3666,(R (R Z7286 u10 10) u74 74),(R u1 Z90 1)⟩,⟨Z1115,(R (R Z4856 u8 8) u72 72),Z1115,Z1115⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z5793,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2867,Z6782,Z2867,Z2867⟩⟩,⟨⟨Z560,Z3880,Z7513,Z560⟩,⟨(R u27 Z1403 27),Z5039,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2376,Z6048,Z2376,Z2376⟩,⟨Z3105,(R (R Z6909 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z729,(R Z4300 u120 120),Z7850,Z729⟩,⟨(R u27 Z1559 27),(R (R Z5212 u36 36) u86 86),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2483 u108 108),(R (R Z6209 u10 10) u74 74),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3262,Z7033,Z3262,Z3262⟩⟩,⟨⟨(R Z908 u2 2),Z4732,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u37 Z1885 37),Z5596,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2677,Z6659,Z2677,Z2677⟩,⟨Z3403,(R Z7166 u71 71),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3743,Z7319,(R (R Z165 u2 2) u36 36)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u86 86) 88) u120 120),(R (R Z4886 u8 8) u72 72),(R (R u88 (R (R Z1253 u72 72) u86 86) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u86 86) 88) u120 120)⟩,⟨(R u44 Z2229 44),Z5841,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2935 121),Z6804,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z631,(R (R Z4002 u8 8) u72 72),Z7552,Z631⟩,⟨Z1476,Z5085,Z1476,Z1476⟩,⟨Z2404,Z6086,Z2404,Z2404⟩,⟨Z3166,Z6931,Z3166,Z3166⟩⟩,⟨⟨Z773,(R Z4500 u120 120),Z773,Z773⟩,⟨(R u91 Z1598 91),(R Z5342 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2554,Z6258,Z2554,Z2554⟩,⟨Z3280,(R Z7054 u71 71),Z3280,Z3280⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4759 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1940 101),(R Z5666 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 Z2714 37),(R (R Z6714 u10 10) u74 74),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3489,(R (R Z7188 u10 10) u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3792,Z7402,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1355,Z4910,Z1355,Z1355⟩,⟨(R u37 Z2291 37),(R Z5871 u120 120),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2953 57),Z6862,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z670,(R (R Z4044 u8 8) u72 72),Z7772,Z670⟩,⟨Z1507,(R Z5128 u36 36),Z1507,Z1507⟩,⟨Z2435,(R Z6110 u71 71),Z2435,Z2435⟩,⟨Z3195,Z6955,Z3195,Z3195⟩⟩,⟨⟨(R Z802 u8 8),(R Z4570 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u88 Z1652 88),Z5409,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R Z2593 u98 98),Z6346,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3302,(R Z7078 u71 71),Z3302,Z3302⟩⟩,⟨⟨(R u88 Z1016 88),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z5736,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R Z2774 u38 38),(R Z6734 u71 71),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3566,(R (R Z7212 u10 10) u74 74),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,(R (R Z7268 u10 10) u74 74),(R u65 Z29 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4831 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2109 121),(R Z5774 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2830,(R (R Z6762 u10 10) u74 74),Z2830,Z2830⟩⟩,⟨⟨(R u27 Z518 27),Z3841,Z7476,(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),Z5021,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2351 u38 38),Z6028,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6893 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z712,Z4186,Z7834,Z712⟩,⟨Z1538,Z5176,Z1538,Z1538⟩,⟨Z2455,(R (R Z6177 u10 10) u74 74),Z2455,Z2455⟩,⟨Z3236,Z7015,Z3236,Z3236⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4680 u120 120),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1817 u103 103),(R (R Z5471 u36 36) u86 86),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2651,Z6582,Z2651,Z2651⟩,⟨Z3372,(R Z7143 u71 71),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3690,(R (R Z7290 u10 10) u74 74),(R u1 Z101 1)⟩,⟨(R u21 Z1164 21),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2207,Z5799,Z2207,Z2207⟩,⟨Z2876,Z6788,Z2876,Z2876⟩⟩,⟨⟨(R u44 Z583 44),Z3890,Z7520,(R u44 Z583 44)⟩,⟨(R u91 Z1423 91),Z5061,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2380,Z6067,Z2380,Z2380⟩,⟨(R u121 Z3132 121),(R (R Z6914 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z742,(R Z4348 u86 86),Z742,Z742⟩,⟨(R u27 Z1570 27),(R Z5248 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2487 u108 108),(R (R Z6217 u10 10) u74 74),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3266,(R (R (R Z7037 u10 10) u71 71) u74 74),Z3266,Z3266⟩⟩,⟨⟨Z924,(R (R Z4744 u8 8) u72 72),Z924,Z924⟩,⟨(R u101 Z1892 101),Z5607,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2688,Z6678,Z2688,Z2688⟩,⟨Z3446,(R Z7172 u71 71),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z182,Z3750,Z7371,Z182⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2236 44),(R Z5849 u120 120),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2940 121),Z6834,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z640 u5 5),(R (R (R Z4010 u8 8) u36 36) u72 72),Z7558,(R Z640 u5 5)⟩,⟨(R Z1494 u85 85),(R (R Z5092 u36 36) u86 86),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2409,Z6090,Z2409,Z2409⟩,⟨Z3173,Z6938,Z3173,Z3173⟩⟩,⟨⟨Z777,Z4526,Z777,Z777⟩,⟨(R Z1627 u24 24),(R Z5376 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2563,Z6294,Z2563,Z2563⟩,⟨Z3284,(R Z7062 u71 71),Z3284,Z3284⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4765 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1961 37),(R Z5703 u120 120),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2732 101),Z6720,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3509,(R (R Z7196 u10 10) u74 74),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),Z3813,Z7407,(R (R Z294 u72 72) u86 86)⟩,⟨(R u27 Z1364 27),(R Z4927 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2310 101),Z5955,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2974 121),Z6873,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z675,Z4068,Z7786,Z675⟩,⟨Z1512,Z5141,Z1512,Z1512⟩,⟨Z2439,(R Z6134 u71 71),Z2439,Z2439⟩,⟨Z3199,Z6983,Z3199,Z3199⟩⟩,⟨⟨Z807,(R Z4580 u36 36),Z807,Z807⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5432 u86 86),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2616,Z6366,Z2616,Z2616⟩,⟨(R Z3312 u120 120),(R Z7084 u71 71),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u88 Z1022 88),(R (R (R Z4801 u8 8) u72 72) u86 86),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2048,(R Z5749 u120 120),Z2048,Z2048⟩,⟨(R Z2779 u38 38),(R Z6742 u71 71),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3575,(R (R Z7240 u10 10) u74 74),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),Z3602,(R (R Z7246 u10 10) u74 74),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨Z1029,(R (R (R Z4807 u8 8) u72 72) u86 86),Z1029,Z1029⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R Z5756 u36 36),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R (R Z2802 u86 86) u120 120),(R Z6747 u71 71),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3823,Z7438,(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1377 27),(R (R Z4956 u36 36) u86 86),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),(R (R Z5962 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2979 121),Z6878,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z686,Z4122,Z7804,Z686⟩,⟨Z1517,(R (R Z5153 u36 36) u120 120),Z1517,Z1517⟩,⟨Z2444,(R Z6146 u71 71),Z2444,Z2444⟩,⟨Z3204,Z7003,Z3204,Z3204⟩⟩,⟨⟨Z816,(R Z4608 u120 120),Z816,Z816⟩,⟨Z1765,(R Z5452 u86 86),Z1765,Z1765⟩,⟨Z2630,Z6391,Z2630,Z2630⟩,⟨Z3319,(R Z7091 u71 71),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R (R Z7279 u10 10) u74 74),(R u65 Z34 65)⟩,⟨(R u21 Z1102 21),(R (R Z4842 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z5783 u36 36) u120 120),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R (R Z2857 u103 103) u120 120),Z6773,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3861,Z7481,(R u91 Z546 91)⟩,⟨Z1394,Z5027,Z1394,Z1394⟩,⟨Z2359,(R (R Z6036 u10 10) u74 74),Z2359,Z2359⟩,⟨Z3093,(R Z6899 u71 71),Z3093,Z3093⟩⟩,⟨⟨(R Z720 u74 74),Z4226,Z7839,(R Z720 u74 74)⟩,⟨(R Z1548 u86 86),Z5184,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2470,(R (R Z6197 u10 10) u74 74),Z2470,Z2470⟩,⟨Z3247,Z7026,Z3247,Z3247⟩⟩,⟨⟨Z883,Z4704,Z883,Z883⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5505 u86 86) u120 120),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2660,Z6610,Z2660,Z2660⟩,⟨Z3380,(R Z7158 u71 71),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,Z7301,(R u65 Z118 65)⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R Z2219 u108 108),(R Z5812 u120 120),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2923 57),Z6795,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z3982 u8 8) u72 72),Z7537,(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1428 91),Z5070,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2386,Z6078,Z2386,Z2386⟩,⟨(R u121 Z3143 121),Z6921,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z754,(R Z4408 u120 120),Z754,Z754⟩,⟨(R u91 Z1585 91),Z5297,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2523 121),(R (R Z6222 u10 10) u74 74),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3272,(R (R (R Z7045 u10 10) u71 71) u74 74),Z3272,Z3272⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4750 u8 8) u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 Z1902 101),Z5636,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2698 u120 120),Z6694,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3463,(R (R Z7180 u10 10) u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3757,Z7384,(R Z190 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5854,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2945 121),Z6851,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z648,(R (R Z4024 u8 8) u72 72),Z7700,Z648⟩,⟨Z1500,Z5115,Z1500,Z1500⟩,⟨Z2420,Z6098,Z2420,Z2420⟩,⟨Z3180,Z6944,Z3180,Z3180⟩⟩,⟨⟨Z784,Z4542,Z784,Z784⟩,⟨(R u88 Z1641 88),Z5391,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2580,Z6325,Z2580,Z2580⟩,⟨Z3290,(R Z7067 u71 71),Z3290,Z3290⟩⟩,⟨⟨Z992,(R (R Z4778 u8 8) u72 72),Z992,Z992⟩,⟨(R u37 Z1972 37),(R Z5716 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2754,Z6727,Z2754,Z2754⟩,⟨Z3521,(R (R Z7201 u10 10) u74 74),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R (R Z7260 u10 10) u74 74),(R u65 Z22 65)⟩,⟨(R u88 Z1033 88),(R (R (R Z4811 u8 8) u72 72) u86 86),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u57 Z2083 57),(R Z5760 u36 36),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2810,(R (R Z6753 u10 10) u74 74),Z2810,Z2810⟩⟩,⟨⟨(R Z326 u5 5),Z3829,Z7453,(R Z326 u5 5)⟩,⟨(R u91 Z1381 91),Z5005,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2330,Z5971,Z2330,Z2330⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6883,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z699,Z4154,Z7809,Z699⟩,⟨Z1524,Z5160,Z1524,Z1524⟩,⟨(R u44 Z2448 44),(R Z6162 u71 71),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3208,Z7007,Z3208,Z3208⟩⟩,⟨⟨(R Z825 u72 72),(R Z4636 u120 120),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1799,(R Z5462 u86 86),Z1799,Z1799⟩,⟨Z2642,Z6499,Z2642,Z2642⟩,⟨Z3327,(R Z7119 u71 71),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3661,(R (R Z7283 u10 10) u74 74),(R (R Z87 u74 74) u98 98)⟩,⟨Z1112,(R (R Z4852 u8 8) u72 72),Z1112,Z1112⟩,⟨(R (R Z2166 u74 74) u108 108),Z5789,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2862,Z6777,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z555 91),Z3868,Z7485,(R u91 Z555 91)⟩,⟨(R u27 Z1399 27),Z5033,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2369,Z6045,Z2369,Z2369⟩,⟨(R Z3101 u108 108),(R (R Z6903 u10 10) u74 74),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z724,Z4272,Z7845,Z724⟩,⟨Z1553,Z5190,Z1553,Z1553⟩,⟨Z2477,(R (R Z6202 u10 10) u74 74),Z2477,Z2477⟩,⟨Z3258,Z7030,Z3258,Z3258⟩⟩,⟨⟨Z898,(R Z4720 u120 120),Z898,Z898⟩,⟨(R (R Z1870 u98 98) u108 108),Z5587,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2673 u36 36),Z6654,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3386,(R Z7162 u71 71),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z141,Z3737,Z7314,Z141⟩,⟨(R (R u88 (R (R Z1250 u72 72) u86 86) 88) u120 120),(R (R (R Z4872 u8 8) u72 72) u120 120),(R (R u88 (R (R Z1250 u72 72) u86 86) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u86 86) 88) u120 120)⟩,⟨(R u44 Z2224 44),Z5820,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2932 121),Z6801,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,(R (R Z3996 u8 8) u72 72),Z7542,Z618⟩,⟨(R u21 Z1449 21),Z5082,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2398,Z6083,Z2398,Z2398⟩,⟨Z3155,Z6927,Z3155,Z3155⟩⟩,⟨⟨Z766,Z4464,Z766,Z766⟩,⟨(R u91 Z1592 91),Z5312,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u34 Z2547 34),(R (R Z6226 u10 10) u74 74),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3277,(R (R (R Z7050 u10 10) u71 71) u74 74),Z3277,Z3277⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4756 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1934 101),Z5656,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u37 Z2708 37),Z6704,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3472,(R (R Z7185 u10 10) u74 74),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3784,Z7390,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1344,(R (R Z4902 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u37 Z2284 37),(R Z5865 u120 120),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2950 57),Z6858,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z666,(R (R (R Z4036 u8 8) u72 72) u120 120),Z7728,Z666⟩,⟨Z1504,(R Z5123 u120 120),Z1504,Z1504⟩,⟨(R Z2432 u103 103),(R (R (R Z6103 u10 10) u71 71) u74 74),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3192,Z6951,Z3192,Z3192⟩⟩,⟨⟨Z796,(R Z4556 u36 36),Z796,Z796⟩,⟨Z1648,(R Z5404 u120 120),Z1648,Z1648⟩,⟨(R Z2590 u98 98),Z6334,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3296,(R Z7074 u71 71),Z3296,Z3296⟩⟩,⟨⟨(R Z1012 u24 24),(R (R Z4790 u8 8) u72 72),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z2019,Z5724,Z2019,Z2019⟩,⟨Z2766,(R (R (R Z6731 u10 10) u71 71) u74 74),Z2766,Z2766⟩,⟨Z3540,(R (R Z7209 u10 10) u74 74),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R (R Z7264 u10 10) u74 74),(R u65 Z26 65)⟩,⟨(R u21 Z1044 21),(R (R Z4826 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u121 Z2100 121),(R (R Z5770 u36 36) u120 120),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2821,(R (R Z6759 u10 10) u74 74),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z450 65),Z3837,Z7465,(R u65 Z450 65)⟩,⟨(R u91 Z1385 91),(R Z5012 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2342,Z6014,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6887 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z706,Z4178,Z7815,Z706⟩,⟨Z1529,Z5165,Z1529,Z1529⟩,⟨(R u44 Z2452 44),(R (R Z6173 u10 10) u74 74),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3219,Z7012,Z3219,Z3219⟩⟩,⟨⟨(R Z829 u72 72),Z4668,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1813 u103 103),(R (R Z5467 u36 36) u86 86),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2647,Z6571,Z2647,Z2647⟩,⟨Z3352,(R Z7139 u71 71),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R (R Z7287 u10 10) u74 74),(R u1 Z92 1)⟩,⟨Z1148,(R (R Z4857 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2170,Z5794,Z2170,Z2170⟩,⟨Z2870,Z6784,Z2870,Z2870⟩⟩,⟨⟨Z565,Z3881,Z7516,Z565⟩,⟨(R u27 Z1404 27),Z5044,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2377,Z6058,Z2377,Z2377⟩,⟨(R u57 Z3106 57),(R (R Z6911 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z732,Z4304,Z732,Z732⟩,⟨(R u27 Z1560 27),(R Z5217 u86 86),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2484 u108 108),(R (R Z6210 u10 10) u74 74),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3263,Z7034,Z3263,Z3263⟩⟩,⟨⟨Z911,(R (R Z4734 u8 8) u72 72),Z911,Z911⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5601,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2681,Z6670,Z2681,Z2681⟩,⟨Z3441,(R Z7167 u71 71),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3745,Z7347,(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1254,(R (R Z4887 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u44 Z2230 44),(R Z5843 u120 120),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2936 121),Z6805,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z634,(R (R Z4004 u8 8) u72 72),Z7554,Z634⟩,⟨Z1477,(R Z5089 u86 86),Z1477,Z1477⟩,⟨Z2406,Z6087,Z2406,Z2406⟩,⟨Z3167,Z6932,Z3167,Z3167⟩⟩,⟨⟨(R Z774 u71 71),Z4502,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1606,(R Z5363 u36 36),Z1606,Z1606⟩,⟨(R u34 Z2557 34),Z6270,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3281,(R Z7057 u71 71),Z3281,Z3281⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4760 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1941 101),(R Z5667 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6715,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3491,(R (R Z7191 u10 10) u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3799,Z7403,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R Z1356 u74 74),Z4914,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2299,(R (R Z5886 u10 10) u74 74),Z2299,Z2299⟩,⟨(R u57 Z2954 57),Z6869,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z671,(R (R Z4048 u8 8) u72 72),Z7775,Z671⟩,⟨Z1508,Z5131,Z1508,Z1508⟩,⟨(R u44 Z2436 44),(R Z6114 u71 71),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3196,Z6956,Z3196,Z3196⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4574 u36 36) u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1655,(R Z5412 u120 120),Z1655,Z1655⟩,⟨Z2594,Z6347,Z2594,Z2594⟩,⟨Z3303,(R Z7079 u71 71),Z3303,Z3303⟩⟩,⟨⟨Z1018,(R (R Z4796 u8 8) u72 72),Z1018,Z1018⟩,⟨(R (R Z2035 u8 8) u38 38),Z5737,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z2776 u38 38),(R Z6737 u71 71),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3568,(R (R Z7213 u10 10) u74 74),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3639,(R (R Z7269 u10 10) u74 74),(R u65 Z30 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4833 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2112,(R (R Z5775 u36 36) u120 120),Z2112,Z2112⟩,⟨Z2850,(R (R Z6763 u10 10) u74 74),Z2850,Z2850⟩⟩,⟨⟨(R u27 Z524 27),Z3854,Z7477,(R u27 Z524 27)⟩,⟨(R u91 Z1390 91),Z5022,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2353 u38 38),(R Z6030 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3052,(R Z6895 u71 71),Z3052,Z3052⟩⟩,⟨⟨Z713,(R Z4194 u86 86),Z7835,Z713⟩,⟨Z1539,Z5177,Z1539,Z1539⟩,⟨Z2463,(R (R Z6178 u10 10) u74 74),Z2463,Z2463⟩,⟨Z3239,Z7022,Z3239,Z3239⟩⟩,⟨⟨(R u65 Z859 65),Z4684,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1850,(R (R Z5472 u36 36) u86 86),Z1850,Z1850⟩,⟨Z2652,Z6584,Z2652,Z2652⟩,⟨Z3373,(R Z7144 u71 71),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,(R (R Z7291 u10 10) u74 74),(R u1 Z103 1)⟩,⟨Z1167,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1167,Z1167⟩,⟨Z2209,(R Z5803 u120 120),Z2209,Z2209⟩,⟨(R Z2884 u24 24),Z6789,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u44 Z585 44),Z3891,Z7531,(R u44 Z585 44)⟩,⟨(R u91 Z1424 91),Z5062,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2381,Z6068,Z2381,Z2381⟩,⟨(R u121 Z3136 121),(R (R Z6915 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z744,Z4388,Z744,Z744⟩,⟨(R u27 Z1571 27),Z5257,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),(R (R Z6218 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3268,(R (R (R Z7038 u10 10) u71 71) u74 74),Z3268,Z3268⟩⟩,⟨⟨Z925,(R (R Z4745 u8 8) u72 72),Z925,Z925⟩,⟨(R u101 Z1893 101),(R Z5608 u36 36),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2689,Z6682,Z2689,Z2689⟩,⟨Z3447,(R (R Z7173 u10 10) u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z183,Z3752,Z7372,Z183⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4891 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2239 44),Z5850,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2941 121),Z6835,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z642 u5 5),(R (R (R Z4012 u8 8) u36 36) u72 72),Z7559,(R Z642 u5 5)⟩,⟨(R Z1495 u85 85),(R Z5095 u86 86),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2411,Z6091,Z2411,Z2411⟩,⟨Z3174,Z6940,Z3174,Z3174⟩⟩,⟨⟨Z778,Z4532,Z778,Z778⟩,⟨(R Z1628 u24 24),(R Z5377 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2568,Z6314,Z2568,Z2568⟩,⟨Z3285,(R Z7063 u71 71),Z3285,Z3285⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4766 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1962 37),(R Z5708 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2734 101),Z6722,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3510,(R (R Z7197 u10 10) u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3814,Z7408,(R Z295 u72 72)⟩,⟨(R u27 Z1366 27),Z4930,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u101 Z2311 101),Z5956,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2975 121),Z6874,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z679,Z4078,Z7787,Z679⟩,⟨Z1513,(R Z5144 u120 120),Z1513,Z1513⟩,⟨(R u44 Z2440 44),(R Z6135 u71 71),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3200,Z6986,Z3200,Z3200⟩⟩,⟨⟨Z809,(R Z4584 u36 36),Z809,Z809⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R Z5433 u36 36) u86 86),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2621,Z6370,Z2621,Z2621⟩,⟨(R Z3314 u120 120),(R Z7086 u71 71),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z1025,(R (R (R Z4802 u8 8) u72 72) u86 86),Z1025,Z1025⟩,⟨(R (R Z2058 u103 103) u120 120),Z5750,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨Z2784,(R Z6743 u71 71),Z2784,Z2784⟩,⟨Z3579,(R (R Z7242 u10 10) u74 74),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38553 ok38553)
