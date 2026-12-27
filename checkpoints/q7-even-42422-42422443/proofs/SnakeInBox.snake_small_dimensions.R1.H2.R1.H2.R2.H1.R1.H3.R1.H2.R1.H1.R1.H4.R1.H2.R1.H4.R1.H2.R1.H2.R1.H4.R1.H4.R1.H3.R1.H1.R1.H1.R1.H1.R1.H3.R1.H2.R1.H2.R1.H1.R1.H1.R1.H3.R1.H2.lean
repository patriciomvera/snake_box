import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s19873 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1112503466297262088) (lf 57349) (lf 57349)) (lf 3154436111) (lf 1008928926708973726) (lf 3227907)) (node (node (lf 11678113926) (lf 999913478498795600) (lf 11678113926) (lf 11678113926)) (lf 1126004373065261234) (lf 108203214782563847118798886) (lf 3359035)) (node (node (lf 6241361933) (lf 140746884644876) (lf 6241361933) (lf 6241361933)) (lf 13960265864) (lf 2056437) (lf 3506547)) (node (node (lf 8412526040113556504708) (lf 114360215797796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 122609976533143) (lf 70926889607277) (lf 126458870415456))) (node (node (node (lf 2483101701) (lf 891811142040076302) (lf 2483101701) (lf 2483101701)) (lf 483379) (lf 794717) (lf 3162383)) (node (node (lf 1243039680132431876) (lf 84671522357256) (lf 1243039680132431876) (lf 1243039680132431876)) (lf 95509714830349899919622172) (lf 15638257893) (lf 3342667)) (node (node (lf 1302559) (lf 84671925010446) (lf 1302559) (lf 1302559)) (lf 14832738445) (lf 8389566517) (lf 3277185)) (node (node (lf 89464347826474012186542088) (lf 130854501072956) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6376087579) (lf 139104664527069) (lf 98966515908636))) (node (node (node (lf 13355786375) (lf 990890335318802468) (lf 13355786375) (lf 13355786375)) (lf 1564857) (lf 140752589668560) (lf 3326235)) (node (node (lf 1269787) (lf 130851011411976) (lf 1269787) (lf 1269787)) (lf 8523341871) (lf 16846282987) (lf 3277149)) (node (node (lf 999903581552427150) (lf 130851414065166) (lf 999903581552427150) (lf 999903581552427150)) (lf 184724396580942) (lf 2089207) (lf 117658348077086)) (node (node (lf 368677) (lf 140751448047696) (lf 368677) (lf 368677)) (lf 68725718605853) (lf 140203773386943) (lf 136350717116456))) (node (node (node (lf 147337511018500) (lf 14764925020) (lf 147337511018500) (lf 147337511018500)) (lf 3825639465) (lf 64328745918501) (lf 3260715)) (node (node (lf 981886983818403986) (lf 8559982881516640485388) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115624304824) (lf 9298226494919463764140) (lf 3178861)) (node (node (lf 55528088969221) (lf 127553684439066) (lf 55528088969221) (lf 55528088969221)) (lf 696403) (lf 8389615707) (lf 138550545711156)) (node (node (lf 59927477723173) (lf 8781641079862801956934) (lf 59927477723173) (lf 59927477723173)) (lf 1826911) (lf 70926620958785) (lf 123158187999296)))) (node (node (node (node (lf 286727) (lf 9396215820) (lf 286727) (lf 286727)) (lf 130854635823270) (lf 1843297) (lf 3178761)) (node (node (lf 188435) (lf 1153042462899437660) (lf 188435) (lf 188435)) (lf 35738222026805) (lf 131407143526599) (lf 3195197)) (node (node (lf 6241624093) (lf 8191291194421656813580) (lf 6241624093) (lf 6241624093)) (lf 745551) (lf 2056439) (lf 3449251)) (node (node (lf 11745419427) (lf 129753378816036) (lf 11745419427) (lf 11745419427)) (lf 6510272597) (lf 70926889361469) (lf 139653010145376))) (node (node (node (lf 9463472261) (lf 806234503587856410) (lf 9463472261) (lf 9463472261)) (lf 1466531) (lf 8657838161) (lf 3293455)) (node (node (lf 1302679) (lf 6936714436824497684488) (lf 1302679) (lf 1302679)) (lf 139101174472861) (lf 1925227) (lf 3260753)) (node (node (lf 6375596047) (lf 90169483231246) (lf 6375596047) (lf 6375596047)) (lf 7449747535) (lf 16712114389) (lf 94568469331996)) (node (node (lf 128105521160357) (lf 8781641074365243818044) (lf 128105521160357) (lf 128105521160357)) (lf 14967087323) (lf 9445872513900345000124) (lf 123155772080156))) (node (node (node (lf 13355901063) (lf 1153019921904435236) (lf 13355901063) (lf 13355901063)) (lf 1564851) (lf 13060772241828668530722) (lf 3244321)) (node (node (lf 10404368998033204142098) (lf 8560280116893024223240) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819325103) (lf 1639378441399517228) (lf 3211615)) (node (node (lf 158336117375006) (lf 8781587005880947834894) (lf 158336117375006) (lf 158336117375006)) (lf 15034097868) (lf 8121131113) (lf 1376296)) (node (node (lf 4094009381) (lf 130856648556636) (lf 4094009381) (lf 4094009381)) (lf 12839492374438441811996) (lf 9445881518900173848766) (lf 9297969755648862617644))) (node (node (node (lf 112160656171140) (lf 15570108467) (lf 112160656171140) (lf 112160656171140)) (lf 1515701) (lf 128108474425509) (lf 3211569)) (node (node (lf 1946378253) (lf 7674584201973245181964) (lf 1946378253) (lf 1946378253)) (lf 1630279) (lf 13503584176538450182222) (lf 3342701)) (node (node (lf 95119098552483) (lf 8117504225823265783834) (lf 95119098552483) (lf 95119098552483)) (lf 134155184283858) (lf 8255135803) (lf 116561118134336)) (node (node (lf 130304812884109) (lf 9445723872015111913552) (lf 130304812884109) (lf 130304812884109)) (lf 105784551419033653416149022) (lf 141304359002337) (lf 123159530176596)))) (node (node (node (node (lf 1204357) (lf 990890333708189708) (lf 1204357) (lf 1204357)) (lf 4362444841) (lf 6510338129) (lf 3293449)) (node (node (lf 14161207443) (lf 76974940848136) (lf 14161207443) (lf 14161207443)) (lf 68723570860085) (lf 9076870067985174806694) (lf 3211591)) (node (node (lf 121508719730843) (lf 8781641047976964751372) (lf 121508719730843) (lf 121508719730843)) (lf 1794253) (lf 1859795) (lf 3391869)) (node (node (lf 15503515783) (lf 8117504231320823922724) (lf 15503515783) (lf 15503515783)) (lf 189124053827668) (lf 114852675792889672658288700) (lf 2064508))) (node (node (node (lf 1006706695) (lf 1112503467505221658) (lf 1006706695) (lf 1006706695)) (lf 7852171301) (lf 123710025212113) (lf 3227925)) (node (node (lf 14429642899) (lf 8117414143935113560072) (lf 14429642899) (lf 14429642899)) (lf 9298023808194401697964) (lf 893035) (lf 3178841)) (node (node (lf 105014032031887) (lf 7305757407988951777294) (lf 105014032031887) (lf 105014032031887)) (lf 5302181903) (lf 16980549813) (lf 117658213859356)) (node (node (lf 1044936279962452104) (lf 129755660517446) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 14967070931) (lf 70927023726687) (lf 8265096195010743402526))) (node (node (node (lf 145136138895364) (lf 13289021510) (lf 145136138895364) (lf 145136138895364)) (lf 1564823) (lf 15504007331) (lf 3195173)) (node (node (lf 87421711769747) (lf 78074720927756) (lf 87421711769747) (lf 87421711769747)) (lf 17114325167) (lf 139104127590605) (lf 3342687)) (node (node (lf 319523) (lf 7305649328194964455450) (lf 319523) (lf 319523)) (lf 14698586323) (lf 141303956185273) (lf 116559910174766)) (node (node (lf 7315365933) (lf 130856782774366) (lf 7315365933) (lf 7315365933)) (lf 139103322218701) (lf 70927023841377) (lf 123156845821996))) (node (node (node (lf 1171471) (lf 15838666860) (lf 1171471) (lf 1171471)) (lf 16711688377) (lf 134706081079461) (lf 3375413)) (node (node (lf 4093878299) (lf 8117414146134136815628) (lf 4093878299) (lf 4093878299)) (lf 15503909063) (lf 131407411994799) (lf 3285391)) (node (node (lf 125905692598437) (lf 8560289133987883630618) (lf 125905692598437) (lf 125905692598437)) (lf 1761367) (lf 16980598971) (lf 136352327729216)) (node (node (lf 129754989961356) (lf 9445732885811436437596) (lf 129754989961356) (lf 129754989961356)) (lf 140202833862875) (lf 141304224555201) (lf 136354743648356)))) (node (node (node (node (lf 1335443) (lf 806234502782550030) (lf 1335443) (lf 1335443)) (lf 167130062766124) (lf 6510338129) (lf 3244301)) (node (node (lf 5704687645) (lf 7305550239107557474312) (lf 5704687645) (lf 5704687645)) (lf 68723839311925) (lf 66527500754985) (lf 3162443)) (node (node (lf 120958896808090) (lf 9445732841830971326476) (lf 120958896808090) (lf 120958896808090)) (lf 14832771277) (lf 8121131109) (lf 3359103)) (node (node (lf 2751766537) (lf 120958896275516) (lf 2751766537) (lf 2751766537)) (lf 8255152219) (lf 141304224719069) (lf 92369446043676))) (node (node (node (lf 4764852231) (lf 16577232932) (lf 4764852231) (lf 4764852231)) (lf 1098979476296319140) (lf 1153045214564942032) (lf 3195163)) (node (node (lf 1507478) (lf 120955406614536) (lf 1507478) (lf 1507478)) (lf 4362592315) (lf 16040960235) (lf 3490139)) (node (node (lf 855771350710796430) (lf 120955809267726) (lf 855771350710796430) (lf 855771350710796430)) (lf 1712209) (lf 1040503) (lf 138548935098396)) (node (node (lf 1342130966160048162) (lf 122059750096976) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 16846119067) (lf 141304358985967) (lf 116559507521576))) (node (node (node (lf 1122437) (lf 13959618640) (lf 1122437) (lf 1122437)) (lf 2023575) (lf 59930430972003) (lf 3457321)) (node (node (lf 102815008776339) (lf 7305604284502109274124) (lf 102815008776339) (lf 102815008776339)) (lf 532541) (lf 1135037413930598604) (lf 3457381)) (node (node (lf 15235080355) (lf 108861986488346) (lf 15235080355) (lf 15235080355)) (lf 14698569875) (lf 1121531563521933496) (lf 102266661453876)) (node (node (lf 7315234853) (lf 140753058660456) (lf 7315234853) (lf 7315234853)) (lf 9298167940976811344028) (lf 70927023611969) (lf 9298023803242437673012))) (node (node (node (lf 1216014783430770703) (lf 990900781685899334) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1531963) (lf 1099008067021611172) (lf 3522869)) (node (node (lf 237581) (lf 122055186694156) (lf 237581) (lf 237581)) (lf 14027382921) (lf 131407344877742) (lf 3359091)) (node (node (lf 6641602578041397330052) (lf 103365099356196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5839052823) (lf 16846250171) (lf 136353669906516)) (node (lf 516143) (lf 140202699612375) (lf 1157564759124213952) (lf 139654889193596))))) (node (node (node (node (node (lf 155653) (lf 1112473779751305228) (lf 155653) (lf 155653)) (lf 131403384938639) (lf 1144037465621479582) (lf 3318163)) (node (node (lf 11678236815) (lf 999920075568562268) (lf 11678236815) (lf 11678236815)) (lf 1126003273486450842) (lf 131407277777123) (lf 3391803)) (node (node (lf 6241624093) (lf 8117459182130410602508) (lf 6241624093) (lf 6241624093)) (lf 127557309087880) (lf 2007267) (lf 3539315)) (node (node (lf 8412526040113757855876) (lf 120957285662756) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1108007568553951382) (lf 68727732019293) (lf 1835104))) (node (node (node (lf 106501) (lf 999897533097164814) (lf 106501) (lf 106501)) (lf 417811) (lf 70925010313297) (lf 3211535)) (node (node (lf 10182981059645553131524) (lf 7674539163777948139528) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 139100906021045) (lf 16712016103) (lf 3178833)) (node (node (lf 2080595983) (lf 7674539167076483022862) (lf 2080595983) (lf 2080595983)) (lf 15906480269) (lf 7852564533) (lf 3309953)) (node (node (lf 92919941079177) (lf 140750105870396) (lf 92919941079177) (lf 92919941079177)) (lf 6107586587) (lf 139104664527037) (lf 7822284264148849655836))) (node (node (node (lf 10134610055) (lf 999897534573559844) (lf 10134610055) (lf 10134610055)) (lf 1515687) (lf 140752589652176) (lf 3440927)) (node (node (lf 50031738724379) (lf 140746616209416) (lf 50031738724379) (lf 50031738724379)) (lf 12953575599) (lf 1941613) (lf 3293533)) (node (node (lf 158333969612828) (lf 140747018862606) (lf 158333969612828) (lf 158333969612828)) (lf 184724396580942) (lf 2023655) (lf 94569274638376)) (node (node (lf 499757) (lf 122060555403356) (lf 499757) (lf 499757)) (lf 12839366271999406669852) (lf 9445881521099734106334) (lf 95669054717996))) (node (node (node (lf 147337511141389) (lf 16577691740) (lf 147337511141389) (lf 147337511141389)) (lf 8120639541) (lf 13134604257418583777378) (lf 3309867)) (node (node (lf 981886983952621714) (lf 8781343810401557757964) (lf 981886983952621714) (lf 981886983952621714)) (lf 140750441922748) (lf 1135037413527748780) (lf 3195245)) (node (node (lf 88253503491431971867082756) (lf 129752707727386) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6241820755) (lf 8389615675) (lf 105565599039546)) (node (node (lf 103915460010125) (lf 8707863110767084290118) (lf 103915460010125) (lf 103915460010125)) (lf 69825364451359) (lf 14167680482238152835136) (lf 136352327729216)))) (node (node (node (node (lf 286739) (lf 16577036300) (lf 286739) (lf 286739)) (lf 130853629116558) (lf 6510338141) (lf 3211529)) (node (node (lf 221203) (lf 1071978769118249054) (lf 221203) (lf 221203)) (lf 35738222026797) (lf 131407143297191) (lf 3350935)) (node (node (lf 51131384569869) (lf 8560226075896518934540) (lf 51131384569869) (lf 51131384569869)) (lf 876623) (lf 2056419) (lf 3187075)) (node (node (lf 15503515811) (lf 130852890460196) (lf 15503515811) (lf 15503515811)) (lf 8120885333) (lf 68727329366109) (lf 1867876))) (node (node (node (lf 11074084997) (lf 12013748250) (lf 11074084997) (lf 11074084997)) (lf 1466515) (lf 794705) (lf 3326223)) (node (node (lf 1237127) (lf 90169080578056) (lf 1237127) (lf 1237127)) (lf 139100905971869) (lf 7449976939) (lf 3293521)) (node (node (lf 52228882915343) (lf 7305649321597894688782) (lf 52228882915343) (lf 52228882915343)) (lf 5436465167) (lf 16712114357) (lf 95667980976156)) (node (node (lf 128104447385737) (lf 114362497499206) (lf 128104447385737) (lf 128104447385737)) (lf 14832853203) (lf 9445872513899808129212) (lf 125354795368476))) (node (node (node (lf 13356032135) (lf 12617932860) (lf 13356032135) (lf 13356032135)) (lf 1466535) (lf 15504023779) (lf 3277089)) (node (node (lf 10404369013426501156891) (lf 8781641045777941495816) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12819325087) (lf 1639378441399468076) (lf 3244383)) (node (node (lf 158336117375004) (lf 8707854072781503954958) (lf 158336117375004) (lf 158336117375004)) (lf 6107619411) (lf 8658034793) (lf 105564659515436)) (node (node (lf 3020201997) (lf 140752253354076) (lf 3020201997) (lf 3020201997)) (lf 139103322218715) (lf 9408965512754617893054) (lf 7084387488397454164012))) (node (node (node (lf 112161729912964) (lf 15570231400) (lf 112161729912964) (lf 112161729912964)) (lf 16711622837) (lf 130307497681061) (lf 3260721)) (node (node (lf 4093878299) (lf 8117306059743079727116) (lf 4093878299) (lf 4093878299)) (lf 1468229559387799623) (lf 13503516619794991923246) (lf 3162479)) (node (node (lf 125905424130211) (lf 8191291202118238208026) (lf 125905424130211) (lf 125905424130211)) (lf 14765695186) (lf 17114833147) (lf 117660629778496)) (node (node (lf 103365704188044) (lf 9445732879214366670928) (lf 103365704188044) (lf 103365704188044)) (lf 105785658228184424664121374) (lf 141304359002305) (lf 138553498501216)))) (node (node (node (node (lf 1335429) (lf 1112511163147206668) (lf 1335429) (lf 1335429)) (lf 1369129474180087848) (lf 8657838175) (lf 3326217)) (node (node (lf 14161240211) (lf 7674476113383164837896) (lf 14161240211) (lf 14161240211)) (lf 68723570860077) (lf 1908841) (lf 3227975)) (node (node (lf 121508719730829) (lf 9445723834631716569100) (lf 121508719730829) (lf 121508719730829)) (lf 1925325) (lf 1859763) (lf 3416479)) (node (node (lf 8486285992611741450374) (lf 8191291207615796346916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1794139) (lf 139105067180221) (lf 2080894))) (node (node (node (lf 4764803079) (lf 1071955127940530202) (lf 4764803079) (lf 4764803079)) (lf 93091568025198314593337380) (lf 141302345490653) (lf 3277077)) (node (node (lf 10671546503) (lf 8560136001704948105224) (lf 10671546503) (lf 10671546503)) (lf 9298023808194401697948) (lf 909419) (lf 3211609)) (node (node (lf 122606218076303) (lf 8560136005003482988558) (lf 122606218076303) (lf 122606218076303)) (lf 7449862223) (lf 16443547861) (lf 123155772080156)) (node (node (lf 7181131821) (lf 130855172161606) (lf 7181131821) (lf 7181131821)) (lf 16846151899) (lf 115457138711704186634747998) (lf 6420241649148895789096))) (node (node (node (lf 1188972292462395396) (lf 13288529990) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 2023615) (lf 15772442787) (lf 3227941)) (node (node (lf 102815008792731) (lf 8117206980551277395980) (lf 102815008792731) (lf 102815008792731)) (lf 17114325151) (lf 139104127590573) (lf 3514795)) (node (node (lf 811043) (lf 7674584209669826576410) (lf 811043) (lf 811043)) (lf 14295916691) (lf 1153058410315284712) (lf 117659421818926)) (node (node (lf 7315234829) (lf 140752387571806) (lf 7315234829) (lf 7315234829)) (lf 139103322218653) (lf 70927023841345) (lf 7084387489496965791790))) (node (node (node (lf 1215997190170861574) (lf 15972884590) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 1515689) (lf 1099008067021611234) (lf 3391797)) (node (node (lf 6241361947) (lf 108861046964236) (lf 6241361947) (lf 6241361947)) (lf 15503777927) (lf 140203773485231) (lf 3309935)) (node (node (lf 125906229469349) (lf 8781650062872800903194) (lf 125906229469349) (lf 125906229469349)) (lf 6376054867) (lf 17114816747) (lf 138551351017536)) (node (node (lf 1062952877763625100) (lf 8707908158857985982556) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 123710025195679) (lf 1157564759124410592) (lf 136354877866086)))) (node (node (node (node (lf 89070240841860) (lf 846775145766289422) (lf 89070240841860) (lf 89070240841860)) (lf 167130062766120) (lf 8657838175) (lf 3260685)) (node (node (lf 1243022086335774724) (lf 8190993954647226564616) (lf 1243022086335774724) (lf 1243022086335774724)) (lf 68723839311917) (lf 66527500738601) (lf 3195211)) (node (node (lf 990895282651873420) (lf 8707908114877520871436) (lf 990895282651873420) (lf 990895282651873420)) (lf 15906513101) (lf 8121131061) (lf 3383707)) (node (node (lf 7046766629) (lf 122058407919676) (lf 7046766629) (lf 7046766629)) (lf 6241869851) (lf 141304224653533) (lf 6420241642551826022428))) (node (node (node (lf 9597689991) (lf 891811143516471332) (lf 9597689991) (lf 9597689991)) (lf 1098981675319574692) (lf 123709958095056) (lf 3244315)) (node (node (lf 12349259912) (lf 122054918258696) (lf 12349259912) (lf 12349259912)) (lf 4362592287) (lf 15906726115) (lf 3178845)) (node (node (lf 999886538786652302) (lf 122055320911886) (lf 999886538786652302) (lf 999886538786652302)) (lf 184724396580942) (lf 974951) (lf 139648446742556)) (node (node (lf 1342130966965370924) (lf 127557308317776) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 9224371956933029675162) (lf 141304358887647) (lf 123156577386536))) (node (node (node (lf 1384585) (lf 16577593424) (lf 1384585) (lf 1384585)) (lf 9076653869361316282518) (lf 59930162520101) (lf 3162411)) (node (node (lf 837756402579759250) (lf 7674539165976971395084) (lf 837756402579759250) (lf 837756402579759250)) (lf 8657575997) (lf 1135037413930598572) (lf 3408231)) (node (node (lf 1017911383462019235) (lf 114359544709146) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 981902380739747986) (lf 1153058410315186360) (lf 105565196386356)) (node (node (lf 4094009357) (lf 130857722298476) (lf 4094009357) (lf 4094009357)) (lf 9298167940976811278492) (lf 70926889590881) (lf 105565599039546))) (node (node (node (lf 9961593105864873598982) (lf 1062958375723958342) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4094124059) (lf 1892455) (lf 3359031)) (node (node (lf 499741) (lf 127552744914956) (lf 499741) (lf 499741)) (lf 15637995657) (lf 139654017663150) (lf 3391859)) (node (node (lf 8412526040113757855906) (lf 7305757420083579682852) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 122609976631495) (lf 16846119099) (lf 123159664394326)) (node (lf 385039) (lf 122610245099679) (lf 1157564758855778496) (lf 9127223304))))) (node (node (node (node (node (lf 286725) (lf 9395658764) (lf 286725) (lf 286725)) (lf 131404458745999) (lf 1144037465621446814) (lf 3547567)) (node (node (lf 95668115988614) (lf 1044956071842349148) (lf 95668115988614) (lf 95668115988614)) (lf 1126004372998078618) (lf 131407277777095) (lf 3522875)) (node (node (lf 4093878285) (lf 8191246158425383026700) (lf 4093878285) (lf 4093878285)) (lf 15570878600) (lf 2007251) (lf 3252619)) (node (node (lf 6912598055) (lf 122056797306916) (lf 6912598055) (lf 6912598055)) (lf 1108003719927611542) (lf 70926889492573) (lf 136354475212896))) (node (node (node (lf 2483134469) (lf 1062947927880466446) (lf 2483134469) (lf 2483134469)) (lf 1482931) (lf 6510321745) (lf 3244303)) (node (node (lf 1243039680132513796) (lf 8191047997842755108872) (lf 1243039680132513796) (lf 1243039680132513796)) (lf 103916399599773) (lf 16712016101) (lf 3211601)) (node (node (lf 6375596059) (lf 8559982882616152113166) (lf 6375596059) (lf 6375596059)) (lf 5436465223) (lf 16980582645) (lf 86871887822876)) (node (node (lf 128104447402149) (lf 8117459208518689669180) (lf 128104447402149) (lf 128104447402149)) (lf 8255135771) (lf 139104664395965) (lf 8265096193911231774748))) (node (node (node (lf 11208351879) (lf 1044933530847346724) (lf 11208351879) (lf 11208351879)) (lf 1515671) (lf 6913040483) (lf 3178785)) (node (node (lf 50031738740763) (lf 8117504215927661133832) (lf 50031738740763) (lf 50031738740763)) (lf 12953575583) (lf 1639378441399517284) (lf 3342685)) (node (node (lf 158336117096476) (lf 8191246159524894654478) (lf 158336117096476) (lf 158336117096476)) (lf 22549364817) (lf 2023639) (lf 95668786282536)) (node (node (lf 368653) (lf 127558113624156) (lf 368653) (lf 368653)) (lf 105181121531399715726983196) (lf 9445881521099734106302) (lf 6862999537914772619308))) (node (node (node (lf 1206988891270258692) (lf 14899634270) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 4362543145) (lf 107598678076773038304280612) (lf 3326251)) (node (node (lf 1286173) (lf 9445426597056309575692) (lf 1286173) (lf 1286173)) (lf 140750441922744) (lf 1957999) (lf 3260781)) (node (node (lf 88255274378863047984037892) (lf 130852219371546) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7852499029) (lf 8523833435) (lf 1523770)) (node (node (lf 130304812884133) (lf 8191345275000580702288) (lf 130304812884133) (lf 130304812884133)) (lf 69825364418591) (lf 14167680481138641207360) (lf 138551351017536)))) (node (node (node (node (lf 1161947396767268868) (lf 1112497969007476748) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 130854635823246) (lf 53332690051153) (lf 3227913)) (node (node (lf 679955) (lf 1153049059969204328) (lf 679955) (lf 679955)) (lf 68723839311931) (lf 9076870068535266394278) (lf 3547567)) (node (node (lf 103914386186381) (lf 9445669791436188024844) (lf 103914386186381) (lf 103914386186381)) (lf 876635) (lf 2056403) (lf 3219847)) (node (node (lf 11745419399) (lf 140748495257636) (lf 11745419399) (lf 11745419399)) (lf 189122443133012) (lf 68726792364093) (lf 1884262))) (node (node (node (lf 11074117765) (lf 891811142845382682) (lf 11074117765) (lf 11074117765)) (lf 1482805) (lf 1056865) (lf 3178773)) (node (node (lf 1761431) (lf 7674584199774221926408) (lf 1761431) (lf 1761431)) (lf 139100905906333) (lf 7315742819) (lf 3342673)) (node (node (lf 86441664369572064459407374) (lf 8781388847497343172622) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 6375989319) (lf 16980549861) (lf 105563585773596)) (node (node (lf 828755251310133384) (lf 120959567364166) (lf 828755251310133384) (lf 828755251310133384)) (lf 16846135515) (lf 9445872510601273245884) (lf 6420241643651337650206))) (node (node (node (lf 1122313) (lf 891816092325429308) (lf 1122313) (lf 1122313)) (lf 1466519) (lf 15772459235) (lf 3293473)) (node (node (lf 10404369013426366930962) (lf 8560289124092278980616) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 17114325179) (lf 139104127639781) (lf 3277151)) (node (node (lf 1335331) (lf 8707908115977032499214) (lf 1335331) (lf 1335331)) (lf 12470404365078758055954) (lf 113643749955258445950943288) (lf 1409068)) (node (node (lf 7315234853) (lf 127558247841886) (lf 7315234853) (lf 7315234853)) (lf 123709890977949) (lf 2105473) (lf 9297996777246626889772))) (node (node (node (lf 112161730035853) (lf 15838576691) (lf 112161730035853) (lf 112161730035853)) (lf 12953526441) (lf 134706081112293) (lf 3309873)) (node (node (lf 6241361947) (lf 103363488743436) (lf 6241361947) (lf 6241361947)) (lf 1468220762757849094) (lf 13503584176538449985582) (lf 3211631)) (node (node (lf 125905692565667) (lf 8781587012478017601562) (lf 125905692565667) (lf 125905692565667)) (lf 16376307922) (lf 16980599019) (lf 123158187999296)) (node (node (lf 129754989961380) (lf 8560289170271767347292) (lf 129754989961380) (lf 129754989961380)) (lf 105785658228184424395685918) (lf 141304358772929) (lf 139653010145376)))) (node (node (node (node (lf 1204359) (lf 1112519959240359948) (lf 1204359) (lf 1204359)) (lf 1369129474180087848) (lf 794719) (lf 3178765)) (node (node (lf 945853788618670227) (lf 6936615357632695353352) (lf 945853788618670227) (lf 945853788618670227)) (lf 35738221977645) (lf 66527500755045) (lf 3260743)) (node (node (lf 103364630364300) (lf 8560289126291302236172) (lf 103364630364300) (lf 103364630364300)) (lf 1925339) (lf 1728691) (lf 3441021)) (node (node (lf 1384489) (lf 108864268189756) (lf 1384489) (lf 1384489)) (lf 6376104027) (lf 139105067049149) (lf 139654620758136))) (node (node (node (lf 1543626759) (lf 846775147242684452) (lf 1543626759) (lf 1543626759)) (lf 103916265447589) (lf 141302345490641) (lf 3326229)) (node (node (lf 14429708439) (lf 108860778528776) (lf 14429708439) (lf 14429708439)) (lf 9298010295745849426076) (lf 876643) (lf 3227993)) (node (node (lf 122606218043535) (lf 108861181181966) (lf 122606218043535) (lf 122606218043535)) (lf 6375989263) (lf 16443547829) (lf 1277980)) (node (node (lf 7181131823) (lf 140750776959046) (lf 7181131823) (lf 7181131823)) (lf 14967070875) (lf 115457138711704186634747966) (lf 98967321215016))) (node (node (node (lf 1188972292462395396) (lf 13959299123) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1368215) (lf 1053968771944571042) (lf 3260709)) (node (node (lf 120407194837147) (lf 6936669403027247153164) (lf 120407194837147) (lf 120407194837147)) (lf 1581121) (lf 130307497500845) (lf 3309923)) (node (node (lf 11208532131) (lf 103364428267546) (lf 11208532131) (lf 11208532131)) (lf 14698602707) (lf 9445854497302812360888) (lf 123156980039726)) (node (node (lf 4094009381) (lf 129757942218856) (lf 4094009381) (lf 4094009381)) (lf 9298167940976811344076) (lf 70927023808609) (lf 7084387492795500675124))) (node (node (node (lf 1216014782356905990) (lf 17181335680) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 16711622825) (lf 1062977070778040484) (lf 3424565)) (node (node (lf 33537051025421) (lf 114358605185036) (lf 33537051025421) (lf 33537051025421)) (lf 126458200121478) (lf 140203773452463) (lf 3342703)) (node (node (lf 125905424130181) (lf 9445777885523826507802) (lf 125905424130181) (lf 125905424130181)) (lf 5839151175) (lf 17114816731) (lf 139650862661696)) (node (node (lf 1433647) (lf 9445777921807710224476) (lf 1433647) (lf 1433647)) (lf 123710025162911) (lf 1157564759124410560) (lf 138555109113976)))) (node (node (node (node (lf 872488965) (lf 12013649934) (lf 872488965) (lf 872488965)) (lf 167130062749736) (lf 6510321745) (lf 3293453)) (node (node (lf 1243039678521819140) (lf 8559928836122088685576) (lf 1243039678521819140) (lf 1243039678521819140)) (lf 68723570810925) (lf 1621353597059760168) (lf 3260747)) (node (node (lf 990895282651873420) (lf 9445804899425009385484) (lf 990895282651873420) (lf 990895282651873420)) (lf 14027432077) (lf 8389566565) (lf 3408255)) (node (node (lf 57727112224777) (lf 127555966140476) (lf 57727112224777) (lf 57727112224777)) (lf 6376087635) (lf 141304224653501) (lf 94568469331996))) (node (node (node (lf 10134560903) (lf 936847139790258212) (lf 10134560903) (lf 10134560903)) (lf 93696104730989123072213014) (lf 140752589668572) (lf 3277083)) (node (node (lf 12349259912) (lf 127552476479496) (lf 12349259912) (lf 12349259912)) (lf 8523358271) (lf 16846266603) (lf 3195229)) (node (node (lf 999903581552459926) (lf 127552879132686) (lf 999903581552459926) (lf 999903581552459926)) (lf 184724396580942) (lf 974935) (lf 95668115193886)) (node (node (lf 1342130966965354530) (lf 129756331606096) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1810525) (lf 141304358887615) (lf 125355600674856))) (node (node (node (lf 1155085) (lf 14764703795) (lf 1155085) (lf 1155085)) (lf 1515577) (lf 64328745951333) (lf 3195179)) (node (node (lf 981871590655615122) (lf 8117261023746805940236) (lf 981871590655615122) (lf 981871590655615122)) (lf 1056833) (lf 1067481769849749676) (lf 3457383)) (node (node (lf 1351717) (lf 120956614574106) (lf 1351717) (lf 1351717)) (lf 1744981) (lf 8523849851) (lf 123157382692916)) (node (node (lf 7315365933) (lf 140753461313646) (lf 7315365933) (lf 7315365933)) (lf 9298154428528259072156) (lf 70926889590849) (lf 9298023806540972556346))) (node (node (node (lf 96217938911367) (lf 1071965574978715718) (lf 96217938911367) (lf 96217938911367)) (lf 94905178124558541550665754) (lf 61029942616135) (lf 3408183)) (node (node (lf 761885) (lf 129751768203276) (lf 761885) (lf 761885)) (lf 15638077577) (lf 139654017630382) (lf 3424627)) (node (node (lf 8412490009117514285188) (lf 8117414159328276348964) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 122609976631447) (lf 9372081034554964132026) (lf 1753174)) (node (lf 909359) (lf 140202699579551) (lf 1157563659344150720) (lf 9127780360))))) (node (node (node (node (node (lf 155655) (lf 12013633548) (lf 155655) (lf 155655)) (lf 104465350049934) (lf 1144036915530088606) (lf 3383707)) (node (node (lf 1204243) (lf 1071977669606621276) (lf 1204243) (lf 1204243)) (lf 1548349) (lf 131407277777063) (lf 3178813)) (node (node (lf 6241361933) (lf 8117504218126684389388) (lf 6241361933) (lf 6241361933)) (lf 15570960520) (lf 2007219) (lf 3408249)) (node (node (lf 11745435815) (lf 127554355527716) (lf 11745435815) (lf 11745435815)) (lf 1108007568553853078) (lf 70926889492541) (lf 138553498501216))) (node (node (node (lf 303109) (lf 1071955127135223822) (lf 303109) (lf 303109)) (lf 1532083) (lf 8657838173) (lf 3260687)) (node (node (lf 1237139) (lf 8559982879317617229832) (lf 1237139) (lf 1237139)) (lf 106115557073053) (lf 1117020816129425576) (lf 3244369)) (node (node (lf 2080563215) (lf 6936714440123032567822) (lf 2080563215) (lf 2080563215)) (lf 6376005711) (lf 16712114405) (lf 92369446043676)) (node (node (lf 101716168319113) (lf 8560280145480326545468) (lf 101716168319113) (lf 101716168319113)) (lf 104576584825608357357961242) (lf 139104127525053) (lf 116558702215196))) (node (node (node (lf 13355835527) (lf 1062947929356861476) (lf 13355835527) (lf 13355835527)) (lf 2023609) (lf 7181475939) (lf 3211553)) (node (node (lf 10404224882845128286226) (lf 8191291192222633558024) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 17114341567) (lf 1639370194860933164) (lf 3162463)) (node (node (lf 1297089473536049180) (lf 8191291195521168441358) (lf 1297089473536049180) (lf 1297089473536049180)) (lf 15101206733) (lf 2039929) (lf 123156577386536)) (node (node (lf 892973) (lf 129757136912476) (lf 892973) (lf 892973)) (lf 12839492374438441861148) (lf 9445881521099733975230) (lf 7084360466799689891884))) (node (node (node (lf 94568470126724) (lf 16577708126) (lf 94568470126724) (lf 94568470126724)) (lf 12953526453) (lf 130307766132963) (lf 3178801)) (node (node (lf 237595) (lf 90169349013516) (lf 237595) (lf 237595)) (lf 140750441906360) (lf 69826438324327) (lf 3309933)) (node (node (lf 88255274414894044026257412) (lf 140747824168986) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 761941) (lf 8255266875) (lf 138550948364346)) (node (node (lf 130303739076749) (lf 8781641085360360095824) (lf 130303739076749) (lf 130303739076749)) (lf 105785658228184424664186958) (lf 141304359002361) (lf 139650862661696)))) (node (node (node (node (lf 1106053) (lf 936847138179645452) (lf 1106053) (lf 1106053)) (lf 4362461225) (lf 6510338141) (lf 3260681)) (node (node (lf 10403111059) (lf 1153052358504087662) (lf 10403111059) (lf 10403111059)) (lf 33539064504365) (lf 9076843046387410583718) (lf 3162439)) (node (node (lf 121506572230797) (lf 8191345237617185357836) (lf 121506572230797) (lf 121506572230797)) (lf 181426532859982) (lf 2056371) (lf 3375485)) (node (node (lf 15503581351) (lf 8191246171619522560036) (lf 15503581351) (lf 15503581351)) (lf 189124053827670) (lf 114852675792889672658419772) (lf 2031736))) (node (node (node (lf 1105927) (lf 936847139119169562) (lf 1105927) (lf 1105927)) (lf 4094074917) (lf 8657838161) (lf 3195157)) (node (node (lf 10671546515) (lf 103363220307976) (lf 10671546515) (lf 10671546515)) (lf 7084401006900703232156) (lf 8255283307) (lf 3195219)) (node (node (lf 87421577519247) (lf 103363622961166) (lf 87421577519247) (lf 87421577519247)) (lf 7449731143) (lf 16980549845) (lf 116558702215196)) (node (node (lf 1044928033423917192) (lf 122059079008326) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14832853147) (lf 2089087) (lf 8264916051025648255006))) (node (node (node (lf 1188972292462395396) (lf 13288128563) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1564839) (lf 15772475619) (lf 3326241)) (node (node (lf 10404369013426501148690) (lf 9445777875628221857800) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819226783) (lf 139104127639725) (lf 3318163)) (node (node (lf 303139) (lf 90170288537626) (lf 303139) (lf 303139)) (lf 14430150867) (lf 141303956283625) (lf 105564793733166)) (node (node (lf 4094009357) (lf 129757271130206) (lf 4094009357) (lf 4094009357)) (lf 139103322218709) (lf 70927023841401) (lf 9298023798844391161900))) (node (node (node (lf 918828892453707908) (lf 15839158380) (lf 918828892453707908) (lf 918828892453707908)) (lf 1581241) (lf 130307766132901) (lf 3326257)) (node (node (lf 1946378253) (lf 7305757406889440149516) (lf 1946378253) (lf 1946378253)) (lf 1468229558850871302) (lf 13503584176538181550126) (lf 3244399)) (node (node (lf 95119098552453) (lf 8560280126788628873242) (lf 95119098552453) (lf 95119098552453)) (lf 16376365269) (lf 16980599003) (lf 1572928)) (node (node (lf 129753983254668) (lf 8781650099156684619868) (lf 129753983254668) (lf 129753983254668)) (lf 123710025195735) (lf 141304224751841) (lf 126459138850916)))) (node (node (node (node (lf 1335431) (lf 1153019920293822476) (lf 1335431) (lf 1335431)) (lf 167128854790184) (lf 70925010329681) (lf 3195149)) (node (node (lf 5704687635) (lf 78074452492296) (lf 5704687635) (lf 5704687635)) (lf 35738221977629) (lf 57731273498665) (lf 3342663)) (node (node (lf 120956816408716) (lf 8781650055176219508748) (lf 120956816408716) (lf 120956816408716)) (lf 15705260236) (lf 9224480056518695862450) (lf 3539325)) (node (node (lf 2751782949) (lf 114361826410556) (lf 2751782949) (lf 2751782949)) (lf 6241869907) (lf 141304224719085) (lf 139654889193596))) (node (node (node (lf 2617368583) (lf 12013830180) (lf 2617368583) (lf 2617368583)) (lf 134702859460773) (lf 141302345474257) (lf 3162395)) (node (node (lf 1228936) (lf 114358336749576) (lf 1228936) (lf 1228936)) (lf 9298023808193998979228) (lf 1007723) (lf 3473755)) (node (node (lf 122608365592719) (lf 114358739402766) (lf 122608365592719) (lf 122608365592719)) (lf 7449731087) (lf 991351) (lf 136349911810076)) (node (node (lf 1342104577880981538) (lf 120960238452816) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 14698569883) (lf 115457138711704186634616894) (lf 105564391079976))) (node (node (node (lf 145138219294724) (lf 13960110160) (lf 145138219294724) (lf 145138219294724)) (lf 2023591) (lf 1876069) (lf 3309861)) (node (node (lf 102814874558611) (lf 84671790792716) (lf 102814874558611) (lf 102814874558611)) (lf 532543) (lf 139104127393965) (lf 3391845)) (node (node (lf 15235063971) (lf 8117414153830718210074) (lf 15235063971) (lf 15235063971)) (lf 14430134419) (lf 1153058410315284664) (lf 1425454)) (node (node (lf 3020201997) (lf 130857453863016) (lf 3020201997) (lf 3020201997)) (lf 8265136760400524181660) (lf 70927023808577) (lf 9297996781644673400884))) (node (node (node (lf 1216014783430647814) (lf 936857586157355078) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 2039993) (lf 1099005867797004452) (lf 3473717)) (node (node (lf 51131384569883) (lf 120955675049996) (lf 51131384569883) (lf 51131384569883)) (lf 15638077639) (lf 139654017663206) (lf 3482023)) (node (node (lf 125905692565637) (lf 9445804907121590779930) (lf 125905692565637) (lf 125905692565637)) (lf 6376054855) (lf 17114816699) (lf 1736788)) (node (node (lf 385063) (lf 8781713149551467921500) (lf 385063) (lf 385063)) (lf 140202833862815) (lf 9482770506747171569856) (lf 139654620758136)))) (node (node (node (node (lf 73733) (lf 9530433550) (lf 73733) (lf 73733)) (lf 434227) (lf 8657838173) (lf 3326221)) (node (node (lf 1243039680132513810) (lf 6936669400828223897608) (lf 1243039680132513810) (lf 1243039680132513810)) (lf 95507501207548606221221916) (lf 1621361843598295080) (lf 3293515)) (node (node (lf 120958896808076) (lf 6936669404126758780942) (lf 120958896808076) (lf 120958896808076)) (lf 15906611405) (lf 8389566549) (lf 3441023)) (node (node (lf 7046766601) (lf 129754989428796) (lf 7046766601) (lf 7046766601)) (lf 8255168603) (lf 141304224522429) (lf 7822203199355556839452))) (node (node (node (lf 11208302727) (lf 1112503468176310308) (lf 11208302727) (lf 11208302727)) (lf 1515699) (lf 1153045214564942032) (lf 3293467)) (node (node (lf 1507464) (lf 129751499767816) (lf 1507464) (lf 1507464)) (lf 4228341807) (lf 16040943843) (lf 3244381)) (node (node (lf 999903581552459918) (lf 129751902421006) (lf 999903581552459918) (lf 999903581552459918)) (lf 22549241934) (lf 2040055) (lf 105563719991326)) (node (node (lf 1417261) (lf 130855843250256) (lf 1417261) (lf 1417261)) (lf 68725718605909) (lf 140204578824415) (lf 126455112319016))) (node (node (node (lf 147336437276676) (lf 14765416540) (lf 147336437276676) (lf 147336437276676)) (lf 4362543157) (lf 59930430971941) (lf 3244331)) (node (node (lf 981886983952629915) (lf 8191048000041778364428) (lf 981886983952629915) (lf 981886983952629915)) (lf 141300197728441) (lf 1135037413930401964) (lf 3309929)) (node (node (lf 55528894308389) (lf 122056126218266) (lf 55528894308389) (lf 55528894308389)) (lf 6241820755) (lf 8389615723) (lf 1474612)) (node (node (lf 7315234829) (lf 8191345269503022563398) (lf 7315234829) (lf 7315234829)) (lf 9298167940976408625308) (lf 70926889394241) (lf 8265096213702441074752))) (node (node (node (lf 10604372102) (lf 990906279244038224) (lf 10604372102) (lf 10604372102)) (lf 138001528627387) (lf 61029808136231) (lf 3424567)) (node (node (lf 4093878285) (lf 130851279847436) (lf 4093878285) (lf 4093878285)) (lf 15570960582) (lf 111830139851395718072385586) (lf 3473779)) (node (node (lf 8412526037914533249156) (lf 108862657576996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 118211661586583) (lf 2072701) (lf 125359358771296)) (node (lf 7449468943) (lf 1144037465621479638) (lf 3195139) (lf 936847137911209992))))))
set_option maxRecDepth 524288 in
private def p19873 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11221d3c6b7074d1a6e35c83a6869b1abc1a6430f8d3a0c3a34cc69b061d19fe34f830e8cfb1a64187423d8cfe08f22ffc67d047900362ff800c8c0318040064a0d86622832530c53f14c129c61ab8a70841b15041064a418a8629021fec54107f928e629f8a38946b14fc51a45c38a82170a142c22705090a0e11382828b9715042e545c58a8217122acc53f0ab1155629f85548aa714fc2a945c98a82172204ac22b0129123e2a1848e93f3150c4fc44918a861242246c5430919056e114815a870715141c143878a8a0e1a366c6f10d992956077808b14aa0192599c54b093d2c7e1d68b1e8de71b3c3794b318b6213b2597c1d300c52cb625584ec8c271a2c309461f8c3e1a2c356833e96571a9430b805e96530c6421b8348964f16341e34b25806601420c1c1a904b505ee0c1801302f52c8e022820301012c86097825a963f0eac28b4b1d80160332394c11b0e512c6e0dd8b198cc618fa31cc70d0c71291613682e08d7b291435e4b17878e2c5635e870d0c8e052a585c02b0356060a4abc3b502662c2a46ac95711aa03b4478495781d204044ab4b138c16185e386861682e305c40d74b1185ba1dba587c03315892c3616e89a287af0ea41eb4b0b81ba2c2600a807e960f15d42e34b058b1a1322581ca2f04311dc62de820509f519e607f80eb0cf11b9618583090b1a1b922eac7750eda17543b84b0180522bea10ac19b042918de31b809d0e1618b257fc31d06912bf616c82188cdf1a2c3374af5801e2bd257dc11900d11b9637284c895f315442fa4a17833e285a37dc6fb09fd0a8618482a095e72bcc0664af7810a00540714af5802e05e2579c00b03792bc60fa812101050a8615080cb140e1a1a577c12102852bb60d8877695d70d9c1e14ae9882a0512573c01f01392b961e18ae395621a92371c6e30e1a1a9254dc2190cd21c3430b8a9a8c5f1c34317460d8e0a183402b4ae184a20b82528c54514a12b7e13882e08c631c143184add804623ca56dc08b01992b662188abe951b061c1044057803e015a1c2ca8d080201fc1a783848503089c1404ad78c6e1c2c3224ad584ee096a569c6ad0c9f1a2c3274ad185b2051a567c1f503752b360e384c8959716ec27d45718ae20a02564c02900d11a263868688958f09bc1704ac5803e0142561c1f10e992b062048348957f0c641a44abd863a2aee21a834895731a2c30f4ab78612296255ac03b0101192e378864a956719a410c465b8cb61c2c3334ab18e1a1af2557c0fd078d0e160218384955b15141c24aab8d4a2aa621583448dcb1b9451483c6954b0ea42dd8aa4954f0ea4552c43308052a8e08183c695431a9454fc42906892a7601d807e953703fc0314a99876a0372360c6c10de21aa41a24a978c3e1a2c3568344952b00740304a93868a2a4610e8a8f8cda1aaa546c5450a82101a545c48509f12a26116817e950f0074029463d8de218f2542c19b14652a0e50080609503132437386c294ff08ac114801a940328042644a7d8852272a336c6cf0cd927ae35686c5067a0c241e149e994fa27a4208841d13e127a653e89e9081627aa53ec4130852107c4f24a7b864601ba53cc02314ef03e402f4a75884a0d12373c6cf0dcd29ce18a840094e302c41c14a3f8a820b3451f45c78a82171a537c03100c229b630b870d0c160142350c6a1061d29ae0308a69867a299e30f868b0d59155e29f855694cb1c14306455b8a7e156a531c70d0dc5284e29f8a1294c309dc5094a5f815202e213ec22104f91c6e12080b88e331c6c38c42758a7e09d42aa4a5d874204ac0644a5b84a20b9252cc08b0191295e29485aa94ab0324529ca070c29294605a834f0709293e34987050c492936363870b0d4519d638486748d031c6c3404a4b859e081a524c4670a2d28f629f8a3c91bb0b14172470785a213e233cc10911b9181630286788cb31bdc32c46738a5a16a211dc225047504fe3398706827704ec128813e948f051430b8a458e1a191a521c5310b511b7637b86dc8df314fc295826b0aa9181e30386f909fd2906225848e8ce71c4c3394a3f8aee171a51ec5250aa908e629a8238946f089c2a085770a2d08e61128238841b15ac2e2420b8416093c1064633815a02ea0c9c155032516b637886328b570d3c1b64479875e037223ac5ad0a0216aa173c53f146d02fe23a850308f102de05f8245016d0b8e173824105c51fde3f187f50ba61fda51dc53308e51b7e01689fe8c07180c36f436f83ce0c8c016806a86d714fc13a855a83630dac282836e835f06bc12181b0947309dc2ad4a3784ee156251ac5270aa50ff605a83fd05a60e0c28685c6946700940eb80611463085c517c6170e1a19a2516c70b0cb528ae30d8a298de21b02331c6030cc5289e18d8a2589720c5a32bc6cf0cad288e1d88516944312e426e465d8e1a197250fc039143b07fc03b4a039406197250dc3b5062d28660cc8a178066014a50ac4b303fa06e2509c5250aad284613782e48d1f1c2c347467b8962131a338c23d0ce21c6c33d4a0f8cb61c2c30a4a0d807201da505c077061606e2504c6150c431c2c3104a078e1618da502c63914071c343114a018dce1b3c30e49ff863a01aa329c7050ca527f622f84c682eb05ac0ba801a93f709bc05c49f9831e12423e0c7f3092e1f020b7c445090105a60b4816f0035) (ReplayFast.packedGroup 6 0x13fe30284fe98f70cac03c4c79882231de193834298eb0cac19f4c73862a0c4426c45378a3614da38bc6050e2d1a06340870e98e30c5452ec5430a8213da502ca0514b931be2508a4098db0d9c6314c6b89560ca433e4c6982420dc41f64c25984a0d02633c1210801319637d80c898c7041c5c88c6194560f0a62fc6a5067d0f7e01c82ee87b30f6418883de98bb0b3c1044c5b863a01a25f1c0e717c531660748b2e98ab185c3108c5500bd2806500806496b30e6c5ac4c5786ce2d2a62ac00100e92ece25881bc8c5b0cf45c986a485db00cc17644e381ce022c04e862d0c42281c5d944db89b60c4c2714c53876a037a2b7c01b14fe062412d456d8ada15bc18b45b584ee02f2160c2c10b6931460fe81ba989f011c0404c4d8aba16d2625c32b067e309c03b4c498972137a623c56b0b8d31161d4831698870ca419f4b9d98361532595c1011656308a33bc35b173905460a881850371196632c867698830c5426e4c3f88662d6a5d3cba70d4930f655c89ea9877007461cc10100bd30de00f8c35864a10ac5928c1f067930ce1d780e096ab2d543044c318a7e129a5cec4e309ba15b45ce4c2f862a1362616ca89014130ae352833c9853053c0064c278c561ab2612c67d0d452d460458b509847109419e4c218d460cea60fc6130d5930762cd83d482cb053c0b24c1b8d261a9a60ccae30791305e2638c158dc61532609c54d1823299c0304c0f87361a625d2c01f17491c3638686a4981b085c03c8c0b8c42199a604c43307b5301e0048bf4980b0ed40a04c03897213ea5e5c1f517952d060108b40980304d403f4b3f8962071c59f84c697ff00e4198807497fb18ac5d74bfb8b7613da5fcca9d059e2ad25fbc13715392fd625881c703712fce0fd8bf1896206e25d4c0e1175203725f4c02917d12fbe00581b8943b0cdc50e4bed86422fa22c2c585084e0f2229bc2630a6d2fae12a8208979f2f3c23c457781162f22166c577059a17125f4c10f00d12f9e0998a9c977704a42078bba97cb2d2c5d7862b0d892ece0188bb297c7007c01880510c16182431c862117652f860188bbc96a300e4091800d16a12f7e0c5845102b52f7605a838697b712ac2634bd981d20e8409283e90d921b2c31c86930192001c1764bd78c6a1b125eac019010e05fc116809a97a7080c102825a97a304d409b825a955b0d5c5564b41964a00cc196837716812f3e098831701c215e41404bcd87520f525e5c12101091a1613e868509fd2f260928bc7874203225e2c4b3037129561978a54964304c45904bc38736048c0648ad7028929b60188a6c96a70e6c0918b530191005e00b817e941f12c40e981bd141e018a5e0c36701392efe1bf835a977b04a420a8bbb975e2ee60a28bb78c96189a5dac04b04b52ebe19a8bae9767048c55b80749763022c04e4baf825201d2504c0390662048c07480751412017a5d6c08701c52eae25c8a1a97530b2c2b84ba78c2e29e25d2ca6500a1282e0fd814f14152e8e2d6861a8a57075c030426b8a5609aa5d0c335025601e25cfc4bd173b12ec28b45358a6a08ea5cdc59b09bd2e661778b9783ea11ec27c4b9583f628343118b938c2e2e460e28b36971f0ddc1764b8d963e145c25e8316970b12e42378b84971712e45454b7b866a2dea135c26b0aad2e2600c817c970f0bbc5278a0c970b11a45c14a8783ae066454a8b13150d1b6e3068a948d9f0edc28b44658db61b3c2324b83863e13645c0c5a1163e0c5a5bfc2c90ae12df60778a5896f704ac03a4b798c2e01925bbc4eb0dda1bbc32e8693142a2dd600482ee96e7165c28b4b71863e2dbe2cd84d896db00940a78065141e28525b5c6d30c46185c0314b69833201525b3c5cb0bf12d9630a8064949311b45244b638bce16a2306c60d0c310d3e1a7838296c300a40354b4b872a2d2a5afcab900bd2d761f486958d9a1a521a9c35301292d6e2dd83fe96b3022c5abc0f3019102ce05780b300352d56310807496a718f4313807496a3188c03a4b4f850215c4286850106da0f7203dc07b140606e25a6c14f03712d2e20583c29693010400d4b478b0a13225a2c45702c92d0e25886989683182434782ec8d7f1ad435f4b3f8cfa1b82350c1b90cca1a82234c15708d11bae37586da967b011c0fa80849677055400d4b3989920c341e34b37820e018a59ac39b0cf9295623e82ee8e470ddc37b472187421a32385c1df0e151c4e0e98a9488d311a424184548e23011c042470d8c2e1c2e01180608e13018400080768e0b07ec03c470383f606ea380c577059a0a0237fc1ff14191bf60958a5d0df7001c03a44ed895607fc27646f780720bb2378c04700fd1b4e0fd8a0c8d3f07ec03b468d804629522a6c325067d05be29d816e890314ec24045378a6e15322dbc5390b6d16ce29c85b28b6b14e42da4233843e08ca2b8c2270ae11a1634686848d171c2434f423d8e1208f2332c68b0cc9190634586408c6b1a2c31a462b8d1618aa1a6c70d06991a663868698801b1c3400646518e1a194234dc6d30d351b6637b86d88dd71c4c37d46d78e261c42367c7130dad1a0e389868288931b3c22446d58d9e1c8a363c6f10e41180638286008d6b1c1435a46938e0a1a4a33ec70b0cf91ae638586ea8d6f1c2c36344ff8e0613fa357c70109fd1a7e37e84fe8d3b1bfc27f44498daa)) (q (ReplayFast.packedGroup 6 0x2c6e58d80c6811f023c00d4d5b85ba10bc0a44d5980520c84564806b1aaf044c0f64d55867e354e54782169aa3095412180b89a9f11f46944d4d849e04f26a5c1a70346096a2ffc1f703f217fa6a4c37707d1351e054825a95fb077457e40d9815e03626a2c1251a792cb62d78b2c9a8712c40e68b4c819b0e6c07b80cc9a830b241044d2d838634b2694c4b31a512cf60908b3c9a7f00640bc4d3d81d62b42582c1dd16092c260998b0901c519ee0e3867a94b3039c52c4d39873634e235ec14b0d7a0f2269dc00b014534e607683c288f302a40478478998f0c846634d37840a04dc0424d3585ba106c0a34d338736308c63586a2830706940c1448781f6052a0c9c487032518de2bb80e7011618da698c1c301d609ec6288b191a210fa609283a107d12a06593858d150134be53186689a5b0b64075827b04322c7433347d385b209ec3e94d2b83c6340a06fc3af01bd31763788c5d189d34a60fe84ea9a4f04441ec4d2582421c4206cc2cb01b204f2691c10d0279348616e821c9a3f00ec0238304971300445c44d1d844a08a40c04b9f9a1a03840498b9e9803010c6004d1b82662bda68cc5430a8a011c17a4c1198220cfa68bc54305e92f160a78bc4971b0c7c5c64d1582022d2a689c4b9159534461d081250195343e112822705693436115822701c127c620c842f13e1342e27d85af07d51b3e1dc86ce9a130c542704d078a960e42682c6650d59340e11a817a9a031404285847681a70ac406982b699ff16746234c318a8630c267ec6b90d452cc61998b3096a30cc45a84b5381da2d4a5e1c0ed17852f661968bd8870b1bc41c24a0b8382282a384c32b0e112ff61988bfc96db0c946114263838a2db209fc263027d1c8e1988722993b007464e44e3803e138a675c32319d5146e131851a87bf0cc41ef4cfb863a01b22dac0ad0b6932f61908cbc88d312fc2344a718a8a29c267cc4b303791dd63ca87750f2f17743cb4cd1863e334267bc3af062d33d616e821899db169c6764cf3872a0fa2678c12101c5293652683ea8e0f1c1c27b4cef8052019a64bc325192d33b61d7811107b933ae0f4806a99d3001c323862f0139333e20a8377065a0fa250fc0390662333c50f4a679846299c59b4c078856051238ecc790e3a15da32fc6a30c421a9432e81fb180e1a7a329c6530cbd339e5a186a499cb0c6c1a44ce387960c5a303c39d0b23181c387859099c32fac09e4bcf80222f3a2bbc0e70aed2ec60738bb099bf00840cc8cb099bb2ac453183c3061a131a02ac60f00a9336e0198b8e987b10745c8810706ce30f2659c19d004232ca029c199038200c40108a0b00a518ae0948335081e0e543154cd98656308a505c6090c42182c32e8a0a8a6f03e45f0413f8a3604fc29b4b3b80962cea5c7c32d171d235627983168cf319e446a4cd78592081a28dc51b046533562b1827c8b930b442e4428585920a1258eca2d140e06ec0db830d163900de1688c46806b00d401b823c861f0cc41874cd3829e058a668c5a709bd2dae0e28b6a945f08745178062999f293c52a462b8c560fa2666c2a705c5332e55883c6999301e4605821884cb085c1328218997b044c65e4cc7821e01ba662c14f142916962d2851699870ec41ff4cc183aa327a65ec02d197932fe01681e300d532f60f1806e98a312cc6284cb1806632c205dc273017609540d64cb1996215325d3c42b174d13be02386ab09de1bcc18684e8966b12cc59a4cbb811618bc04d4cb986ce0e32571cae3078d32de07280628ef70ddc3bd4ba7974e0d12093c035024e01d25aacb5500a132d60188ac48deb23f40e7899e8da313ac33286f48c571b4431580748a571a9430b852a99670cac018833f1963307c0294ba5974a1a9a657c0250a5532b601489fe946328c40314cab838a23f25f4c32117d101ce09181470c8e191431c862100f201cc1848007019132a60818ad0994f11c4235851689df1aac35186f30d6e0fac1f3812106e2021417a81f508f613ba63bc40d18ed3296194832713a131061888c4099470ca41a046f786621bda5ccc4b9063e311458383168b6f1c7c2db467f88de0c8c0f38a20861f00e4310868f173201da066c4b103a209ec187867f0c7a198c066800b1765328619181e900d9327e16c821c97fb1c8c01c8bfd0d2d2d5e1cd8b56964f040c2078395164d327607f80649937071c2588c6786821b8c26346f78d1e188401c86f700ea0dc46334c9982a205ba64bc03305dd321616e8c84992b02d41c14c9388de136a5afc3c716be1b12648c3b506f6323e049835a8e6f10ac39b8344991b066402b4c8b8b3a136a60ec3a908663072630cc6100c5322618f8c1c976b0c74564404980922ed2643c13301c510a60548400868710a41a14c85885a052a534ca6900bd1cde60f80568e63094412080bc87171cdc397838b0e61005e0078016990700640bf4c8185161d6a63fc3310ded1f3e195833c8f9b0fdc16985c88f9724a449f845f12791f26190811300dd00fe0aa802b007e006a3e3c48509f2081c023838305e91f163e287cf0f920a243e647c58f8a1f2c14887c68f8b0a3414c87c498fb07744ca40a78156029c00d4c4d865601da625c45f11f51bf65038621066a1bf238ec63d0d511b5e2338b1e8b3300e462545338b3214cc1ec46058aba31342c886d70e39) (q (ReplayFast.packedGroup 6 0x10940808b370c36185c51486a5078e0c24611422983ea1f4c0c08249047e089c11281790452173467a82e50cd20acc30b8cb684531f4c0c08227044a08a40318caf01ca03a415a81e50196374441442298452092c3e98249041212e40fa81810a26141c11382250c3a185c33686630d4a086410b82d50562079423b84d9063e201c0cd8a751081201e422881d169a0c2c611422984961f4c12482090972060403d882110be33440f288270452201c41b8c1310a1209e3e9824903ea060411f8227044a0b9415980e5104e018c30e866d19ea21d2413c1f5030201ec40b842f19ea209654783449043092411f88210b9a0b74172876e904310941258249041212e40c0807b10ea201c1148b3710a2185c1928c2a903b144c283888d110a167418f8cd109b2079423b42298496092428a824d0451206e0fd88268fa7212c16c8249047e0b843b74229890a2fec3e34181838a05e603d8806827307942378b0a80f702f46f58ddf027201ec6028d0f10a22074415885f064a00e45a9407b82720c8c1258249017a01ec6f58207047e0b840bc81fb1032079c5b0417986de1d3c41a4139817a01ec6f58ddf0052092411f817902720b840c0824b0492081c113887b1042213419581fb0cbe1f4c611882d1bb221e20c0c229044a0c942cc882510360cfc35286ab14c619b433d8d6f08ae05fa0bcc83b108e37a440c41398052144c2838229044a078c0c08179035611ca03dc0bd027201ea3d6c02919d504e60e0824b049209346f5881d040e07ec4328ded180a07a409c87ac9bdb092411f82e110961d3e16c874e9bd700a46f5407b817a377c014886f10a212c4192807b103a37ae01d8a7e80f707040a781fb10ca00e403d40bd847e093405e42af849208fc1138225055e0ad42ce82e49bd30cac32f854c980b04346024de79406350a658c01f033e32c26f2c1fb0e9d0a463ad876305221dca2ccc1fb0b3131563528c550d45378e0908c0694df00745374167829e009c0b34d0d9a1a37863518cd89bbf00a45a44b51804e2d426eec6270c96375e0738c069a1b188450386fa980b092412682270456036c6028d0c90cb089c1158121024604a44158dd710c930863108c209bb70c7c5124b49845208ac5a44dd9821e37425d2c32500662e946114b09876a2c226ebc3b501c537560888dd09ba710ac3b64a7b83d229ea5a9c08b16a537461d78d0c9a1f044c2d381e91a1d373e2368b8c9b9b19140a246ed82061bb2227c44f0919372e07e88f69b932e2406e4dc782420a240a14c13804a304a515ca2b07912d3e0128b2a8daf11b436b40e18642043c5f683af0022037407082cb169d30862128c209b8b04cc0424db38cc62fc264ec3b5026610025e7ca290d52308a224c31f08912eb66d983d88e4304943904b7584f204845d64b13993a2c4c56246ef86422fb41d7810f179d1bb62c683c8847714c411d469389560cbc27586ed0dde19743498b7517e1370e30f8cae8a5700942958c789b832b4c0a24c67839a12c422f8c669b7f1a840fa8ab49b7b041c59b8c5798ae186a3bdc43b0ef51eae09087208da312cc3688bc483a707340e988e68f431eac3cc815f0f4136ee01380fb045e026a056c0ad070d059e11781669b73008c01388e68dc71b8c5ed4dad839a0592365c6c90d9618e43498dad019136760e88d9c98af28a462b47f388fa152c3f94db789be136c25d847681a70adc06981169b6b02a409e44498b4e11222d2c59f089116562ca85a488f3044423c49f1884a27c26d5cdab132d36ce1d781149b6310d467240cb82022102063c0c70196002c18681bc96af107c68342a382f62e2415146fb82461bec5ab4daf864a0cf26d6c007171d15be2b7818d04b536462188d909b5710bc4d14da984f233e26d3c43119c9369618a83dc9b4707d45a643d788620f5a6d0c18f094d19de620867689c3169c18f84e09b3f0b1c27d425984b2091c05c4193808a064a6cec27b1766002c0634d9b8b5e17542eb85d90f0936661dd83169b2f161c6b24d7f9afe1bcc3558c429b2b01241c082f49b2704144cb4b5580622d52151c2a301c136461d486f69b1f19740dc4b658a7e15042fd47238d9e038a29cc0610c3a185433186210a71189631286930e4514e66c1807681eb09ec07a8b1d16c913a629c853b09d111261d7811107b5054e0a98448979b0c642188bcc81df03bc02f4d8d845a05e2028cd8300a1362e20a8d4887130e240a24c2d801605346164d8983ea2fc2693c59f1a4d346e1da8d1a88370b740a5414988360b740a44d87846a096a5e4c0e9179135fe1948d7e8d370234045869a9b0b313c0c78c5c9b0700245f84d8181e6027227ac4f5094d35fe25584ea9afb198c5fa4d7b98f2306c5c74d798dc60cea688c2c304112a260a68a888d7b163435e4b2781d6344456b8d44962b103c5938103162935de07d809c9aeb0b642434d738c9619aa357c39b16851a6e34d86ae9ae315e4141448b89160bd2688c27b1a21025e04b8162967b2bf459e81489adf077464f4acd89622b326b6c2d9090135ae0fe8d2c82ff06540bf4d6981d6052a604c3a91811359e0ee858d1acb12ac2644b3983ba16342dfc103167115f62df857c890307f40e1821888cb111423284809ac70e546674d6185b203ac0a14beb84a22faa6afc5bb086617ea6aec299027d) (ReplayFast.packedGroup 6 0xc2c2088b8f0d9a0f9c2738c7918360baa5c7c6a918f128760458bc29103022c5c74695872a1a52115c22b072a22022dbc39519cd159606a813c89d3082404143e3881e33ca15ec31d197d00d619484ab0dc21ae427486e90cde18840ff8337143a01e410c8265057a31ac1f180350aca16da2aec329095613a431081ff066e287403c821904ca157415e8c6b07c600d42db4c0b941a302c67a4c878cd2305632e8b4c904301ec42b4767982a19ea3b0c32b104108ae113822b07260e6c643882e85131d84144876698c307ec6f386d2893312643c74c5781f223f2628cdb7017d312e17e80be91d707144754c3b81f2372a610c0f9184130ae2ba8a229843235c07988f6834700ac0d14c1d805a019a40bc4b1102d306632f893c9747008c5d14bfb858a0b0c3434be580521f220d1c1a30fe123ae0e088ea97bb2eec68484029747041c5c88ba301492f5620c89b6978b0c8c26c4bbd977a040c075895c977b2664076895497770c44201448b80fe081a07ac1cf01e9012e025848a8fe305540be47c1862636923c6c53f0a8217ca24cc4990f191ef63de87c10fe12e76022807e8deb1bd40ee81df11d92e3e00f83671b012e1e0168c5a96fb039c539c1230dfa3732443c01d110d1966094840f072a1962279c315080e29cc27982d1086a1712260c4c1062d2d761848c6c8dc71b8c6214b5b82422c863278dd6963b04a45de8ce915d102c605880dc96171c1c6234a358aa628d429284d88cbf0cac32f834095e70f3c0d84aeb8ae6170a557c4251832308a556c021009d23260cd819911912a8622f89c492e32d0c36446cb882a0e84092832d0d9635223f7c3f517b9114e288850b0775056e0ad85110a16114c6cc47bf8252048c4b847bd8fde1ef424a87be8fdf126c24c87ee94db268c13d897494a7093c12081ac8c8319043624a518656343250ccbff184e36ba459c4fb09ee063c24747318e6236d23ebc6e319451f5610280848d03080c590427d8ac6163c340827c853b126c0af851485270a7414987d485170a2c14d82950fad22a663c8c27175d18de0108a18834b06940cfc199033e261a0d2c8b3033622a20c9c1a5032513b600f8636866f0cdc2764a4f838233121a9c46b06a5206e191881a82a712d40a9488f801e2fb21a7c0b5069d02c60588aac89df0ccc277488d81f632ea445c01117a91f362b983168b931f342e4808291131084630488794da30ea442c41d15d5220e1928c210dfd21f601c85bb09f613dc0fa847b170d21ee21a899a90f30ca40e28c108df71a9437d86a290eb067c39b486f88ce373a1a9c15709120d4a432c1990e6d21463838206909b1214512884989ee1c1c583434f87ea0d3a423ca4f18fd211616885c48fef312c47347978ebe08223bac36711ed173e3ba87f70b9e175c3cb484391e600e4468484181fa2eea41dcb91020e315a34bc6230e09184e0198cdb0d2e184c562444f89e2063c22748379a2a04045f286c500022ae461c40ef80462df452980ee8d2b2e3c34a8cce906b314c0e3827918a114e60ef81fb0a7120ce00080fd000e2f02416c1e90f911bee31c86210df520ae0fe81c517220b7458148298cda0862413c10d12ad14a62948558904704cc20148218cbe0cfa40ec42518461a945588a631671206e0f488198b3a312240bc1c703f62d1c6978cf4902310846364807803a01923e9c31f18391a1e01d808488a309ec58e8687053d062e0c58451091d1dce0918bfe8cb30cd41bb8b5d18fd14562ee8d5c834308cc32c81a086d314542838368815702a4055807e8b9f173c3b947899b361e221a9c4bb08a902be05780d106a51f0e1d48b5b14a22a923afc081059e01fa332c3f1062d106e213841a8c8319043328af28e332e7464b470982422a72346c0051429196e2ab84a6858312e415ac31f18890abe61080768453022c6144181942a07f40bcc65b042d01ee03d886f02f2077c3868aa881971a9435186170c421c2203dc07b0452032c3ab81fd1035032e06586170d4a08a40bc807b0fa6060415782c1056a37543468341085e07f4447468d86120ca4192887d1066349434642b5855e032c30b86a5045201ec3af82b48583092411f82e50196185c352861d0cc619b411487d30302089c1128cf5111e0ca45e282b51092169c0f282b0855f0b04065c1790fa606040318caf019603940748dd5055e079441442c1845201ec30b86a50eae0b0438c8c230ebf0ca41928c4f10f91c660fe8886858306043e9807b0c3a08a433186170d4a31e416084330e1f10ac3c142c1911607f45e287c303ca210a114c07b0fa612e440382c1010608a46ea81330196185c3528c7914ea220a160c4c30fa60a1c03d88070b9a167440884e502f2060411382250e9a1d943af87570f2207942b185211032163c657870f0c2e1c6435282c118f21e4c2dd8822902307ec3ab48079022092411f82e5044e08943e985a70566039443a818102f2201c03148118196185c352880714ea2222403c61715410ad61a08c23085e2222114c249049a020c27d85bb0279032e0bc87d30302032a03dc7d3030201ec0fa82290afe169c15a842f19ea19a43368ab10d56201c4088c2306122aba403c18103ea0ad467a86690c2e1f4c11485a70197018c65780e50196079415742b58fa608a42d3859d0afe060403d88171112)))) (q (q (ReplayFast.packedGroup 6 0x1f3c0cb423d821a33ba0cbcb6d160226240e0832518461aac33686a50cba19bc2728425067224fc4368871153a2ad43c187ef03ea110c21d877d042e2d3467a821904ca16ec1f08379032e12dc16b823d0f261c7c2d9466f93b60c943378c2296db2db43b089c696db2c044c189c7064a24e44f5cab503ea2dc46a14635884a0d9c4f58635013d2a8e10b800500160efc0d080a28a7b1634551453b8a7614f417546858cba298c0ec814f096219ec5668d4316862ecc607845b08c2160c0fc83970d092c0619c83008dd72e9445f4637864a2d0c1ce865d14c607641928c9b159a12c45a18c9908b611842b086ea8c130b646b4455f83fa2fd2223c4b70d310d7e2b68a2282a7379c304863716da0c9461186ad0c9e1a8c35b868f084a239c1af88f902a6040c1b2c2d902950d7e1ca837707ce0bac2d7847b1541054e25c832518461a8c18788d102a62f9c46b415389720c9461186a3061e234440288090d4a2ac43558425098603b41cd8c0f1a7237bc1e3835f06ca24042af858f0b761c54550868b08f6111c0a946378c6e0c9461186ad0c9e1a8c21287ad1aea12e4580830f125d18de6f88393064a308c3538a650d4a2ac464b86371a4a22bc08188849a4b03f46f646099bce23dc304842b06461eb44cc8b01127234945fe8bbd1756270a6f9c6ad0c9e121a6f3cdf31bce109447f88e70cde0d126f3cde7064a308c355866d1bd20c8c6ed832518461ab432786a50cba10945278d75134137a6014898b19d637a26f3c3251bce308a6fac66f155137ce6f58aa89be30c8c5124b0d85b22c326f7c42505ba308c35586ad0cda193c0a38121010607d40e08cf49447297451183169a4b01d44e18bab12ba1dcc0918d2496db22445b688e69bdb109419181e9189215fc5e7cbcf078d325e5d288aa8c1312e445c89830c6e18443048a650cda1a3c3538c9708f637b44cc881b153e272a6f6c19905b2075410981f509f12db65b68c1f0c6d37ae352865d1392293c4c14de79bd61a9c53286a50cba379a6f5c6a714ca2c3c4554de99ada25e26f3c637149e23026f0cceb0231377e0fa8cf49bb707a45b04dd98b4e13626e7c45f0ecd37362dd843a9b9701ec5e880829b5f072c5a64d7983ca324a346c6170cba1a325bbc1c303fa12cc5bb4ba1863e289436b8d788e5319e43944a05888610021d0ca0516f5033e0fd827b074204ac5d086230c7219746d780ce9b6f107432f433b86ce0cea571c6a51562351a3e7c6d30c42378234dc4b90d35108e2c4842315c61f3a6d7c00b036d317e5a18c5e9637022c58d4da597d22fe454e82c11b3f02ac09e4b0186462c04682ca9d0646289406a8ac8850715ec1414b719a0a0cfa548c359194d120e25c8323144a0b0454886d709062f145b88b0b96162a8261fc3a9187d35e60f58c4099ab0b6c10e4b8385b61eda548c4b9063e33545c14a778b1a13243728d788d8f29dc16d8a9082f307f40cc81c102f119ae363866a814b10ec3c1409f814a000c04f4d9585a215ba3c5cb070f9a171a24dc78b09361e3a6c5c2990e2d2f0e0ec81dd12f12b861228ae096c7081c27c47178a422f0c38b858e84c3043453d41a184c2068215cc56b0a4a2d8a123c24704a60b8213ec2b904f935de29f85410be930ae00f8d7690fb09346ca429b8a8230aa149c29b05250fee1968d8a87af09bc52f420386320f5a0c9c20303250d561aa83fa8d370cc443e422384461a6a6cac2451b292f0607e8bc0973f0c545cf4cab838e32aa6cec2c31b3d36664cb827b12b50836169820c9787097c5e14d81838a23ca478c1fd11e1359619885388a5b18e432e8d9c87bb16541ee44738a5a11ca260c3b30981296e1228a5a9abb2ff44814d49875e376a6a3c39b01e622121adc1b106b501d61968039025201d4692cbb715a11bfe37f8c271885343e047811f0e69343623788fa9a1320ec4e5408f81f6023a679c18f148213da674c3b3194d23c60fd8940891f0f2c1e98ba8832301040c8848e806b00d46b2408f81f203f4478403d807a023a411c3b510450b1616282c30105339e1d483da8c3f187c031452380920bd20d0c52302be0682671c0f901ce235a0c7c4f7031e13ea0c5c18b00351bee19586fb06812a8625c84f6945f271c550898294070b6407f8a2e8a73077c0fd85390962001400081b914061a7a58fc4b9063e297458f8a2499ab1b5c512417f829a05fa535c32b14d5331635583449823105c1a047878f0e1e142ee876c9467077c608416583360592209c1fb14650e3e2a58413071d21e60118878997f0c6c26e4141848a09040a04c95899a134418b47c3875210cc3e183d4990f12c40e684c6984b321c10b4a4594a62912037c32100dd0fee1fd8c94946b12e418d8a34881b10341ca8c2499770fac0fa85af09f51a0e3418cd487f30d541fc83ba996f0dec17a4c6b87620c5a572c32316c11ba63af813c8da30c6c510433b95ca0cea35cc47d03fa1b42349c47d03fa1a4a0bcc179149d19be352865d149d0cde0ff86e10dd21b9c01a86b90cde1aac19b82190bb2328a053c0a701712c162588b0494ef108c1a2468d838a1a3453b4c1b8b26145a565c4b908762b2c2214671805a01a210fc21f057619c45e143d187a2338a2f3c5e7188d0b3e1678d469787148414c823294870aac5214b8f82263282273c377061a) (ReplayFast.packedGroup 6 0x193c355866d19ea2bc46ad415182a207dc6db8151064a308c35281f7160212c45a18c0f0d5a193c3528a63084a207456681c7078216dc176892f03c604343ce42ed8d5a193c2d9415183ee1d840a8416f885635d20a8c9c503ee05440d5832512722a7455a8a5f03ea10ac5548c9b0d56115c3368d2b15fa26620a8c4e5064a218442e88b90a9a1c6435286a30962071c531865d16861a3c0a884c9182e0bb428e844502de1b742b0834b0d3907de0fb87cf062627cc1918039115227b45d5869b12de27d4091842f14310c4e33f89c683ef07dc49e867f127d07de18981f702ba0c9433f86eb153a297c1eb81b104ee03f41b386350ef22abc28a87688627271c33f89c482af00340ab831309560fec27586ff139113ae49c8941064a34cc490881d125e078c086820b11e2071c07e879a862700340ab8313095712ac468888311fd12ae48886ff11a50c4e189836f13b6220c49f431386de27dc37f894a82af055c189447f83ca322a1fdc15d06ce04fa189c31306721094052430f9af61a94004830e86270ce44e18419015a1dea111c36f138d055e1898157001a088c1fd445b83ea2cb21fdc425064a23fc2558d331946235c355881d02661bcc61d8c3711221a1c0fa84eb08fe328c355866d0d4a19743178a63038e326c5a18acd1546157a189c00d044623da0bec0051859055e006822311ee1094192807b174a23fc47e88fb10162244686802b03560d1425986a50d56303c33688d71ada04cc476868703ca04e40be81a3171208dc0ab8d410e45088e111831307f60c9440e832518461ab432786a50cba2ac422d8d3308c215a4099810d106915a645080fd090f378c54e4461915e2f9c4aa445b91822f9c6a3896487f70c4c45c8aa917ce2a743568b5b12b90c4e1118ba5064a10ac61a833d13920014352830f8cba157a09fc42b064a0cf43528ab10dda1a9c35a80fd0b0a18d409f8390844730dc192836f117e276c4e38be71846258c59a86a283ef0dbc4ea41538646271a006c153015e030c1fd81f7090e10ac192833d0d461a941d4832511ce210c46886f7086624046dc800d06260c3a006c80907c2298c1de8c450952073434c84c70992053c22d84610b02088c00641f782a602bc06183fb0ad210ac192833d0d461a3c35284e511ce202440281f711f115a62158325067a1ab432786ab0cda239c66f889103b215a41d389008ad310cc3c143fb87f6246c18f8a2505820ebc48a871d11c10fee03d83fa890f23e45fe88d087f7099447e43a785ba33d40fa8687024204cc671814684cb0c7c25c8a2514ba2e8436b8dd882c335d447640c3815e239c6fa88fe815f054c05780a1818602840b084c31ab209921bac1211bad09962158325067a1a8c34786a519be139445d87fb0ffa07de1bb863705d505860508325130a10ac19e86a30d1e1adc66d83fb11562fa44a740c3814201ec061842b02c227345a0871e82c301ec0b08b41125a068603d86ae82c3219c24189ce8187261c41c89888143028406181610642311425483e109ca0ef41928c750d4a1a8c531865d0d321884347877318fe0f7c1ba814f039a2ecc2b483a70dba32642634161864231d435186a70c4229943b9894f021e2b2465a88aa818702841608871018622fc0a78be916a2258a062c2650da5030e050887105820c940108039164a053c5aa860b001a0484091808712c6043c54c40a1931a1fbc66f8321188a12a41f083bd064a10ac19e86a50d561ab4531862f0cba19b432780c3103e07345a18d43193613240fb845b08c215fc2b087c312860b742c3821d125e06840b081130f820d7411180a081870c8462284a90582121c32e8a63064a053c0e68b431a8613245d981f50afe09e43e18d1b1186228416e80c50186051a3f7c2c10fdd263643882c119be24b61908487117d21c6160898890db12e45b7471f864222f45648be902261c7a41cc83909051abe25c8a5d090502be0a980af0d5e37d426187ef986e1df6190848711550e161c28c748d5f262c66f88c106420c942158be915920cf44b281130d4a022c35789a0890f2d846ab8ac8815f054c05784870dfe276a357c62f1b75121e0a980af0dfe1abc4c588c108562ff401489d1105a0ea44d081d505b208bc07d84870c8e191431786890c4236ec14f877317fe021c13c8cf112c90e166138772815f02bc1c28df513b51a1616c8df306890e164c480af815e2c043428be90ade0e1238fc9cd133a2c9c4b04451845e0b640fe84508cdf10645934441888219ba342cdf5128119be5868dd28adf00a4110cbf7156a08241218189014d02be33786af0d0a07a445580af17d208821c2ca9d156a2fe467040af8b360c8403d83a908661f4c604878d015e24b4105842b03fa1d52057c02900762fdc6008385010202bc10482430add091e1238d768d5f0134580466f8cde1a140f482e316222632342c32116c222aa337c033131a2b1460f8a9e8443262c4a789851a6225e20cbc1211a15054e0a9819716da2c046db82208b7f16342128c230d4a2ac453185be85af053c2588dbe84431094192881d06821a9416b81d90cba0c940a78bb304421a144f5881e8b6f24842d9ca9d0242051216bc425064a0d0425b82d7130a253c5f38928896f0c941bcc4250b6e0d0216bc6a5064a1aba132c1c103f63054311419796da)) (q (ReplayFast.packedGroup 6 0x1a9453180a5077a111c62f867b159a0e7428e83771aea0bac222859083ef02844688581038e07da1a6c0a111f506ce0d985670ec20d322b3c58101420c9419f86ab0d5a19b432788d1014a02840e38c371122159c09081331bae235a2c5c8a911f116060d9834c8acf2a943438ddf120106ce00680a5014206cc68684eb097212d4270c2e3036b2c343b741b3864a0cfc050800d014a0b0418f81b3144a0eb41d583af0e3a06d225ac1e509c106d6192833f0d4e1ad4052807b001a02844018ca709d623941bb838e83671aac33686a50c721a8c18f83bd00f6204c5128393075a0eac1d7867d194e237c27580e7096a2b6c0d981b519e913f635586f31a9d11861cc8716814b0ba423080a4898b162c22e84c4888f0e7c22344eb863e21b225bc0111905055e25e8156896b2464160891288c7028447f439186ce0e420cbc1c1042e07d40cb808488c3124c19c82fe801b00342498339085f0ba417f440d838230921dfcaa5187e04841b8884717fd0d3605088fc811b02341a643a58d4a185c385436585a61f520dbc3ad062d059e21c8782820b08bc082809e801b00340db800d02ce21e44c54167801a059c0dbc1d71825059e00680a1064a261c1b28167036e26221b2c32513060d8e20e862c836f008c519400d85d200320b3c07b04c903260a78025036e2d342b3830d096a2d7c1e1851f06c61a2c34e87150db2163c2318166818704bc04140af885e29aa050c0c9015e2fa406480af021e0c8433880a100ba0ce417483a5018502860648321015e043c33880c9015e2fa4064833905d20e9405042239aea267a0e6c62903f620a2064c0c906ca088c0e640c981920d940e6805d05d201ec052854d0ec2218c49c8cb111722f9c4e18419038e1a4c3b389c908ae2ad454e82ed17f204bc34080fb1a9634ac4cc43a38ec224e21b2c4eb081a0efc0e6832518461664212836506de0e8c07d82ec86cb0c9461186ad0c9e1094016893f04c203f41b2892e881b0efc0e684eb0ec20c94060804d103a10340f1823c881b24bc23084b1081a266a1c2c5c109f507360578599039a0e1449c83bf064a27ac4e38d0517ce37ac243cc7913850efe1df84fc870b07344c1434b8c9e35d20e6c599015e0c9427e8385077e308c0e686ab0cda1094014819b19820e8c130834a8747267c07e810d0e690e160578325192e0e144c48c230d5619b44948d051bd10e1664b80af12522f9c25b8984839b117c212854d0d4a076407e81cc853f117c0e6c36719b90596258813f839a27f2063c6230c72197406340af986e03240578cbd064a0e1419f86ab0cda1a94344865d14c604fc0b28955064a0e1419f86ab0cda2bf40fa8ab5015e0e140648cbd0ec216020b2c0c9070a0c9419f86a514c6197434486ab0cda1a8c31080af027e1ab432780e70ee60e8c2438cbd125d04fe4508cbd01ce04fc01682d91ade07740ca867b04f6115c5d98a89053d02be61b82e900ba02bc1c280c9064a0cfc352865109861df40ec802708be05921c2c0c9070a16cc65e836f133e0b640648cbd133e00cc56280fb0c1e192c215814a8b670ba41c2805d10ea02ba2c3c1131591160648f856188561a121c2c561070a0dbc4b14561870a22844b1802905d2017405780c9064220b42b089211592369407289550b0210642b7895e8b030d14356864f06c9158601c8a1f1152257c1608964874710ac5548ad30c110e160648385074632f438e856106de267c45f89cf05b21dbc5fb8ac68ac324fc0648cbd0e3a24bc49d8d2d058223c21d1c2e900ba02bc2c0892d05d20174057849306720e8c416802906050e8e174805d015e0c84192856116c236940df83a3131625e423ec47d16ed0e8e192819b0d720e8c4d04561915e15844554581912e00a4496882d125224bc2b0c19b07450e962498302874707040138c9f045e223433440c989d60174174895d10c2217404580a501ce30dc45c85610a9a1a9435586a314c618e433686210ee624e454e8ab5024207d40648afd074a0e8c0e38767159a33d428e84590b2115862758c37117200a44e381530ac114560138039018a0c341ef44eb89fa14542758cb10a9a1ab43278963114203f421287610b6d145627e8cb10a2a0c8c0f384eb16c222822b4c45f0d4a298c64345619bc22b2228ac4fd0a2a13ac4b18dcf129d145627e83bf06461534355866d09d6253c0cd8cc11bb625521dfc493077d13f602e82e9014913ae19284aa8993009c61444ab95c60cfa1fdc029064633ac57d43df81e2022c0a7827b0c0218ec56d43a180720e821ebc66d08323312063c12304f603ac06343c182a233021dfc33905d20c0a1a5c6ab0cda0c8c0cd8cc102c224ba189c19b1981058656480e505d9055e1d9831682a32a3c554413f986e22ba052c34b062600340ab815111f604fc66c813f06721a8c3108a0d03ea1a3c21283df08f602942218782814b0ce427e85bb014904fe1928c230d4a0584531815d064a2d0c56683bf027d058647e8d0d02c2109419c83c103ca04e46bc8c8b055610fc07e87a88783109419c811f011e06c421d87750f49058646881ab186211a403d819302c2079409c8d7918822e2411b82350b26145c6e58bd306fa0d6a0b0c6ad0c9e10940b0434b86260c94611800d02ae05443538a65161e2242189c00d02ae054447b41f78d5a) (q (ReplayFast.packedGroup 6 0x2344494893912760a6e0128327165505be195816f11ee370c4c1416f82de0cac1b1416f884a0a6c0b78cd914a21a9c35688d70d6a193c1c681211876301a1c6c3b508020dc43ba838c853716044e1841911ee260c012829a8b031604080832b19b22cac62a8025025226122c0c8f919b222a435284fd8002001c3178bc084532f7c17a416f99b21a8c31086a50c5e2b2c0fa8833189902be2b38021126a02bc191802102de07ec63a86a30c4231ec091812912a22eac4c7416f815e00a4191807b05fe008425c816f03d2206c13087c914423124221846d08ce0d7c09d89ad135e0704114416f815e008427e82c1132a26bc0fd812918f6189c325816e89fb0c8c0108995135a10ac0fd82d9020601cc4ac8bab0b0226ba220c42509f902be010897f0042110449a80210382163c18f85a711e6009403086150c4202bc0fd89b518f61f0c09489ae888300840f584410b3224d2220c4b9063e2e6c16082e308811666010858f865626b45a788f28b17108450e4589904a327a2c0c12919522edc63d42e184860b822b3c0211355153609181fb1bba31ea29dc42b074109860148260899307040e1897a890707ec0948cc88783066c1e043e387120f8a231c1f51a25106e0cd8b32882707ec60643df883a0e8654b8cae85d3012c12d42b583d6136a14dc1d714d509f60cd841280eb0c9c1958944809f079468140338c2a01940128980804300841b7803304fa12e415a804e806709f4006804f063e01d401988da80eb003413e804f1212203c01081250aee039c5038645020a106a010c02100e908a620581290f5d03162608a49144100866a4802080670ebc512402184fa003417480c50452008441e883f05350086062827d0452008418f85a703d23122010c2e9001a031413e8229004220c4417829a80430ba400680c504fa08a418f8997074200cc0108a2507260f7a1d0c8010ffe0a6e2418302845300344748893101e236c019802104ca242c50b82290c150316062831f04fa003425c829b0052311441689971b4a248c4a38415164d031e3258ae8818b031418f8bab001a2ff44dc40c589720c7c0628c45001a031c46380531325031e1d080c688c3070406740c7801a256a062c27d001a0a6c014882d132e031c0948bff0c4e1b340e18461018a0c3466740c7801a09f414d8029105a265c25c831f188a264c4b581d5018e14ea230c0cf12a510be0f48cd0883734d448643a18072153213ec07504fa0c7c51283af001a0ddc20a8bd912b509f618f84b9188a00344dc4231970a0992082c4eb08d611c458f4075801a26dc03a8b95009d01d603a804f17221864532800d161e22da03ac04f17221854503800d126e01d4175895a80eb2e4430d8a290c961864318861d0cc6008c08384c3018201d40eb836708422f0427381051746106c0a583c900160c3411880f184fa06f203acb910c3628a43258107098607141b3842109ce2e8c20d814b1aea11841e4404f885e00340278463120e19fc4c8807500a6231203ac00d085e19fc4c8832310fe12e4014807512d2022c264846708da14544f283a101ca03c453d89968a2b130451144c98646003428a4075805200341918bab04c227944cb80fb082a01d2231c04f08c60a6c2c0856700720cc4006869f0c46132404580531145145626e81e90a2a265a2c0c42f0cfe16022b3c42f064619fc5d58589004e00e40068a0b16d222da231c04f05360034231803906622d4c4ad446380520c8c0068bab04c2265c084846313710f1616e8427028d013e006804f136d025e68283fa809f159c04b83c5001a160401388b712b600cc04581990992182c0274581801a26021e2c09707f60a6a04bc5670b020a6c1918bab085e12e40068a2514ba0e4c1db83b90b1222dc42b89b9006606645248bc509ba15fc0df814f004e03f4207804f0c162ac432883c5012e13222c4c00d115a184c4c94581801a24dc68288f48acf10bc006867f11e915363128b7a8a7700e40068baf0ee625aa27ec129195107360e6869e89f30b7410c8bcb028d139e080888888b7340422d4463881e01d222dc4530776141423b44458ad617a42d4441f8bd2311a16dc2db0b12107c2a58cd50cd61792202c85109f10e9e21080fd0a96106c1c886b50c910e761748304869b33cc68081f70b8d0cfe5d585c702621f5400a80da861f06c43ba872e85d71c245ac429b801a23d210dc1c111cd07de1278a410e0d06ce0f28a20814b0a6c20240a18f2e0202006c54d0d4a185c53c80a10dfe0032050c1b308c5003605281b30142003447f88f9061e31e2006c0a50366003405088fd11fe23e40fb846f09ce35ec55480090d4a1aac32e866d0de607f46b68a15166223b40df8c8b120107de05081b311fe106419288fb09fa0d12058c31f19d9029605088d103ee2aa4356864f0d561bcc33680a1036623fc21580a5064a0ba461b8d75112223b410d8901086602c46718c0702422a9c22d868681630ea40998c9d022202c210dc1c7074d07de0fb8493014a0ea40d9800d014223f468688ff085607f41a286ab0d5a19b43278d6d11da0794645890105ba356c10d814b024206540728dc919c507de1a681f719fa15320fbc1b301420c946a788fe836706cc05081f70072162a0fbc0a103661604192833f03ee23e420c88050d461a3c29d86ad0c9e) (ReplayFast.packedGroup 6 0x21340d7819f0f7202643da40ef897200945e280e5064628941da807b0006004c2cb8531032e10fc17181af01de06743db87bb0f6a0a5c6d540ef85c6066407e89f51706269a019c4b914ba00941918a25076e0ee403d80030066137404bca49060d00ce03d8003006603bc0b88096806700cc01284b914ba0c8c51283b500f6000c5e281590d9e165c298884d035e10fc4f8875d0e8e057c3bf4159891211540ac8404806700941918a25076a01ec00184b901e200cc26980130b2e14c40b78197971612141028b07154105be0d787a080272974367848908aa004c0344033804a0c8c51280f1097201ec0018bc501de05c401940f181aa1bc2019c19f0f3100960198025130101861698c46804b00cc47a80330006072c45b8199004a018445b40ef89722974236846709aa1b3c51240618c1a0182019c021006605bc4bf40c1835e025e0cf874880e7008400188b48067000c0198021116a00cc04b807300f612e407880330006030444b827d117903060398d4900660c7c0018a2505820e4c29588a5119a2a140fa8711024203ba019c0c1006605be039807b097203c40a3c003060d03c62428aa10e0e032625c8a5d063e0c5c5cc86d709d503060e5807300f609940cf86da80e701cc4c180c100e7000c07888b9019214ac03940f5864e293419e4073819201cc0188a8680e7000c0398493033a06bc3a44073800601cc06480f11272270c62781f511d62a5430e866d0742102453e80250b762a84411848512de232407a8213134e0b542ce85f881e330f4064c8f7083a01cc06480970332000c3788b2301e21d1c183843b090a0fdc55040f1800609cc0d640eb86e20f9a064c073012e12e4468832b006232cc47d8a8b03ea0aba04bc003112101ce0398021135901ce1ef8033804223ca001c033012e032407580730582352417d800312b626e44c089bb01d2049401281d70336019430e86150cda195c5038d21178e27040058b4509d503ae0648073000626dc4c082fb1376066c0eb80250202019430e866d1a42270407589b91a2607d454240eb83ae36f2064c00311e901ce2b380038066025c03980c91a920b04473894f130a0c9c0748c79083229a435280030c722f22064c983018303045c888e680e700cc03980979b4a025a039c53b00e5030630b8aaa815f1ba403f4073815e0bec03982c111f623dc53a86ab0cda066c0e080c91a420d8a039c07311ae1c7447c40af80e6008405782c1135a00844798caf0c3628a4080895907362212057c02100e623cc6578615140e25642bb89ae80e700cc6a48021098601cc099808303ea030417d80c911f62714434886b195e075c2128101015d03260cd81c1150a103410b88f706161102060cd49098626b40e088f310a6213c2128101166e2a14057c61d0c3619b432b8663145233d406440738066352401d807305f602bc47d89cd05362712057cd490182130c0cd80af004a32bc0eb861d0c36185c501866d0cc628a4352821d1a4231e44e184250202299c184830b16be0f0c0a7851f01e102be6a4819b097223dc47c8425064e0e5463b86ab0d4619b435b819680e7352401088f3135e0a6c4d6403380e6352401982c101d600a441689971372260449b846112b500ce01980731a9203ac4ad80e911e900ce03982c101d62604075893700e63524075895b11ea26e437e81d7006501ce07580af05f612e419d8323062e26ec4c08937136e0e4c0cd814712b6048c0768073132e206c4e08a5915ae0f12039c0ed05f626ec0cd81d505b205bc4dc842105b601cc23189c082df03b40918335081e05bc6a24147864612e41308bab132e26e408181d505b204a419a840f028e1934322866d0d6e32ec109433b81d602bc17d89bb01d6260407588f5136e24dc0128c390c3a186433686b5062626e421081d7033634844e08d130b7607d410982d505b2265c2ce85f50a8e0e42189c61b1452192c30a86b7020204a419a83e31a2905be32386450c72188463240eb815e05bc01482fb01d60c4c6a4882d05822484497893b127a24a40ea8419024a066c64f8d731a790c4e17d893d125224e40cd8313125e206c1d389428627330433686ab14e903ae057816f00520bec19d8d49105a0b041898961133a27343df80eb08321bf43228d3c86270b04014882d1a9215344af83d706250cee0b780af05f60cec4e2842507d61bec4b043eb884a0bec1918261175627344ce812902062b4432586a919b10cee0b784b906460c5c1c9802907d6098453d80e515521a9431c833b12ba048c52c433b8656109419d43eb82de12e4191831707260fac5de832b15521a9435586a30c7219b4310831302463192189c94f06262552220ca8f18450fae0b783231756121c356864f07d6260c4c2844112f10fae0b7832309720fac18b448799b2121a1f5c323175610ac1a286ab0d4619b431086b707d60c4c4cd43eb86560e4c0948c7b04370fac0fa85af180505be10d816f0a7624a210dc8d102df02bc0b78d4905f6086c2c08961130e048c07480250396019430a862103f631ea2c0c32b04fa253c09180e918aa2aa210dc0af05f623ec0b78d490656239c46b812304360e360cd841286c707d4689890082df05bc49c838d06c605bc494802518722cac30e86170616198c3528a9f1286344c0fa8dae871b05bc468436382de))))) (q (q (q (ReplayFast.packedGroup 6 0x1362039cd9d018900ce00184b9034a0c1c019847f00e6024413281728123000c23f84430056079468e804101de0d4c04885c101a6029428b837b198502960f282370b460ac41658bdc8123000c23f84430122069c01581e51a3a068c02080ef06a6096c26d85a30b26145c1d881748123000c01581e51a3a0d4c027817b046e02e452f8381014a035a039c16b0256000c0d2803308fe27a421f83070056079468e81a3008203bc1a984c309ca01cc6a5818509b6168c2c98517012231041ad41858082057405a82f109161e043c2877f0eaa061424a851908c901ce00181a5006611fc4f4843f060e00ac0f28d1d034601040778353009e05ec5c4825b046e1eb405484db055601cc103412b800606940f2803308fe0872069c4b90b2609fc0954049838a2402019c30700660124001847106a612e4069851482e736741724049809205ae128871a824b049449d812312bd049609481251241012600181a503ca00cc40c8a110091034e0158b488093000c0d281e50066206421c8003034a079401983070972137c2c9804902d60682024c1a50066000c0f28819051500ce0018307008203bc01584b9062229fc02480d31596110c2dd818f02e600cc5e88a4a82e7034c00181a509a2110c23882df05ce067a069c04901a605ca0bac38101220d6a0b9c3110172035e1c0842881a7000c0d2804909a20c8c23881e506a608d413782b7056206c406981171776324451b40498876000c2388175060e156425c80d71b3a00ac0208a7f09a20c4407782e50be601242dc817282eb09bc06bc003060e00ac0208a7f09a20c4423880ef0512156406b84390bea01242dc85bd02e706c400c8155194e2efc12d40d780060694183804109a20c8c0f2828d02e605d415882b701ae045a146c00308e20a240d2855909a217f4145c9e903ca0a2a144c43b00061344238828905ce17f2145c7e10fa208443dd4289800606940f284d1046a0ac41208323097228fc06280d30de109f625c8a5d09b6168c60d4275876233a2132c26d009d087637c836b02f5084e08b8734840f308439941d78baa366c3c485e10f2906be37c827502f501262dc85bd194e012400d809106ae0ba20d6c7ed0fd6174c3f041a580060dbc68741a1808203bc0158b4900362a44512419f8bfa37342fa419d8ede1d941468790832f004469f418d8ede1e3c2eb8792817b173c05e89a282e31e443c785dd0edd05be57089fa82bf17e42fe85bd15a905661078726828f0b4c3c5412b876615f207bc1310fa903be2a28d16819f033c1478c80819f1d6414a87628193126c3a440c5831e081c27d40bd85220a2414682990eb102662fe85b916e501ce36780dc806713dc17884068027004c3e282930fb20a3c3ee401385aa0a2c3e240038026008400189aa804b17c42f68cf318e5000e01283230972289400182c10756051c2428aa10e0e00cc0644003804a0c8c5128003028e02640f4881b00e602f40624099804a051c1918a25019e0264023815e819f12e42428707064628941da83b7019e00ce126824b0f8d004e00980250342000c181802500260b0403d8323097228941d5814700e6297443784ea80270084019897f004a004c40d81e900f60c8c5128147018a01ca009c0330042004c4bf40538af60a02009c07b004a0c8c0298bab028e004c0af405380a6000c01988aa80a7009403d8053019f004c0ac815e80270c8c512804700260262029c053000600cc0d7819f12f2070c3a140538066260c0df8033084a25e40cf8588806701ec0198053004a07a40a380c5864612e418b83b114ba0312029c0250066014c0f483231442206c25c8a2509422122029c0cf004a014c01940738972121442440538646289440d81e90972288462488490b4612142448476806700cc0398021006603bc029893481e30b8c3ed40ef804200cc4d68021004a00cc03d80ef132a0c8c51283b109820e4c00184b9060629745248bc50afe040c16c8425162d03be010803301de26544d7866f12b103be0108033000622d40198025064628941db83b9004201ec2648393097203bc52e8a49178a15fc4ca819905b203c44ef8419152503c616c8103084a0f1c36186c50cda193c1098af115a103be01980cf80060c0a019c003004a0c8c0678bab01e2057c01988af06462eac512839300f622e407781d501ee066c36388c281ef227445388cf01ee108a078c003004a033c1918a251756011c04c8306819f000c01280f102de057c0d7803302560754067819b0e9104ae44a899b113e0694195812b0382104a0afc323144a12e40af416f81e2009403d814702b30c8c51283b7077212e42428a5d109229240ac8bc4819f227446680cf114d05662cb81590d9d03c60788025064628940238099028d03c6012807b00060c1c009c323144a0edc1dc8d1909722e2c2428a49040a31045e28aa1050203c419f8323144a03c425c84d30b2e004a077c4b914ba0c8c51283b10982344c2dd84f7031e122410385170586165c2fa8527178900ce0778033004a0c8c51284b9028e057e5c584850132063420240ef800600941918a250066011c0608099890a2a8417a857507f1025e20282550706012a019c02500060c8c51283b90972297403d83b7012e009403d8033097229741918a25076a000c5e280ef02b21b3c2cb852f0a62) (ReplayFast.packedGroup 6 0x2342039c5ed00e50146028818301fe26f4095820502e61c744b14173937a32f44c48be902e50816028818301fe26f44cf82050cde258a102c12b17d202da0b9c865117d04ae4de88fd19561c3463c40ff816e060c0b9810b01fe060c0b9812b197a01440d7c32708220d04356864f1aea06a632f892e82e703fc028818302e60c9c20883410d4a298c14381af19362b3428e800d11e6201440483bd05f623ec22c8327088e181c5a141758cbe23420b9c6f5158504ae0c18d59025505ae356834b11d904ae0e9812a81ff060c0b58937021601440c180ff11ea077c0b9872112b505ce08880f90e6903fe47a81df132e03fc031861b0c9606a20b5c18300a208140b58175197a265c19a8172840b081417d898103b204a419a838d137508164c08c61135506a620a8d748307060c09a89bc830704d40c1419f8cbe24d20c1c0b7035201444db8183040a24dc103819f132d081e01d802903c6019c0868a9d156a02bc4ad812103ea02cc5ac814d1afa18fa102c9b7072a0cd41024183936e060c17d898103b20e544dd845f040e0c2c19a84c7126e1b8455a8a2d1b45060e4c081d9136e0e544d5832d041e060c49b420f865a0e5416b4207930226ec22f8b3e840b04a45a1869683df17f416385f28367003447941a9836601440d481ef11ed06a60d9805103de0c9c5ea81a883df0c9c1bc416b82d623d20d9c05111ea20ec4db41af864e06a61d28340834f35d40118b790c8d06965fd8ac6833f0b6458a4193872a139a0a0c14114bd060e258814f03f61a820bac1bf03ba2f944cb416b866a14e2028c9cf00a20c1c0b589b900ea00344d786f1024204d45548be90d5a2c844af417385b212c40fd81cd15fa00246c7866882d726e45d388f880eb1d8449d40358d5600d4351405180a20bec05b405180a226e400689e30ec22512028c051137201d44e7816b197a266c16c800d135e10ac55486ab0d5a19b43278b3c82d700344d782fb117621944c2407580a226e44e789c300ea26140b58ca5103a266c0f189c3084a10ec0e387d082d700b400689af05f622ec02389c3084a121421d82f50e6e29c40e3819500361f442da816d094d01d600689af05f6219445d4051939e26e4028807505f605aa01ac0350cda1bcc2ae416b91f2077c49d8a6f117501d6028800d128a01d429c890480a323e40ef800d135e059c45d8c4f003a1c4c0fa861d0c32198c532805082cf00340a9c2fb135d04d621d870e825707bc3a6410b953a2fe45f48d9e81d72d7429c40d785ba034e0fe81c50d1a2aca052caeb0b8615d418b4099808e16c419384170d46026427786b703ea11ec3888c6905e902660238417066616c435586a309de1bcc35b847b16620bd418680ea812f17340b340918a4a05ac0d7405389761242019c7490ede083c3ab4021863e0c54048401780a60c5a001c4b90006005c019802108de19fc23480d7013229740d080d3026a029423f8097021615c42cb835f09ae2c24394410b8042005c019800308de035c04c80d3014a11fc25c813514ba2b1c2dd819315f2300412d40a5821600cc00180170042035c04c84b901a629740d0867f06022f9c052410b897200cc04c80d3026a005c01080d714ba0684001819308d211bc0a981e504fa042c188812a826b08141c2412b826a0df4502410b88de096c0c1804e81a700cc25c800308de042c6ce80d308fe2b1a069c0330216000c23780d2821700cc04c80170042035c25c8a5d0342000c2378175021611fc0b9803b0356067c15c812a833f00cc00b802101ae12e452e81a1021610ec55084a30bf504ae27a8080821705d404c8017004204ac4da810b031904ae0ba8033094604aa0bac0030066026425c80170042035c52e81a1032605d43b8819f0aa202ac12d4175813200cc0ba84b9002e008406b8a5d034205cc01d89e9087e0d942e38501136a1e1c13b855682eb005c01081750b9e26d20bac175006506863578230831f10841c8418583821ae20a9c46f036504e651a803280eb0c9403a40cb8642054a062c25f043d0266001803308de19fc01080170972026427584b5012e26ac4da893511e60cac0fd80cb068502660108017000600cc33f8099012e26ac49a88f3132a0314195861e813300cc001846f02e606ac01080170cfe07946bc81390556310415180991b021e720bac4a3154105ce00b830082d709ac50981a902f504ae25c8b0a81a712e46ce80d2823b140c28585a88217311c16980f385a2020a06bc07b10ed034e171826505c90316479810b1359026607c890301e6236204bc1c3038a23ba019c2ff002f000c019809710421214550856b09721c1c52e846f06a6026443e85bb0306129c1358525002e32dc28b4099897212143838aa114ba11bc5c58353188e107c2f385eb09ea02640d4818306fe148a04bc821006612e4001846f09b20c7c1888485154235e4380870714ba19fc04b887d0b76060c253826b096e005c17a83fd01c6029633c811d0e69025e01984b9000611bc649848515421c1c52e82fb06a6025c2dc80a5080a090c319804a814b1214023819305ea29c40b484a70aa2153c12d837f0a2d025e24287070b8e14342808097090a1c1c023819305ea1f1c538824502d2196a019c003060e00ac5a48003060e01040778033063e12e41a98b81062e02461d683ab194e)) (q (ReplayFast.packedGroup 6 0x1db416c89790302267204cc067006a02dc49e892912722aa40cd86ab0cda330449782610956248203dc0b5012e02d40068035063e02dc194806711a2202c2158aa911e600ec35586a30cda1bcc35b80cb1a5211ec17a837100f623e4538809907d2235c1d780b108920d3c06e407b806a079405b807b0672000c0ab837b194e068c62e40cb9ada23b205ac00d067202dc01a8003017e00a441680cb0ade2fa405a807583fa01d2065c067127a24a41e0892e817f239c0c088fa812f0dbc01a408d85ba073203ac9951a5a2562033c07100830ce41458035806a01045d388fc808300d405b8339001a26c4020893f0de22aa409086a50c72019c1de813517ce258c07e8ab70955019e01a80b7008224fc554842b01960582020c42b06560d0401a86ad0c9e01045288963077a00d421581b11aea267c086836701fa1e9a020c035085601044e38cbd0445010601a8989016e00344d882fb13aa066c02d8748806b2e9c05b806705f601d404680350081023601a8067011a02dc0068097017e31e40ec86a50cba0bec49a8ab50962368a05fc0b705f625fa04bc153016d0236046807100ce003420c80b705f6067a046c03500ce059c05b407582ca019a020c00d135e31e4352863900ea081c020899503c630742bb810d12b101d605b8c790d5a193c20c800d197a26546a28be912b1019e01a833900ce025c05b810b011a32f40d78074811b0ce404680978856025a046c0b706720c840468ac9022606945888050811b02342088c1908220c9c32f8108811b26144e685691551019e19c803511f6202440288f908562aa419386a50d4e2ac4531862f0d6a019c47b843b008202340ae84b1046e326a046c0bf0fee1dfa033c00d11e623ec55486ad0c9e1a9c35a86a30d6e1aac36a866d0d4a19743178a63006a23e4193842b100a20241de806701fe05ac143808d09ca071c64d8acd08b2117407682dd0292152c1c783e50bc503b61938c9b08ae12c405b802b01da085c5f881bb032a05f42b183610b2103b619381f503f21c44302812107da03d41b9839f0b210266088871d11ad023619c800d11e600d447c809911fd019e47d8aa90d56180c33686a514c6201440488e703a61fdc20d819b027e3304265849f061a12b425785490b220d841b9808c8083109414a4035806a010405b80ef083a019c00682fb17ce2a744ac812101da370453a4067816e107417d806682cb05cc05b40ef816e003417d89ac80cf00340cf4041808200d40b280b700ce10741a286ad0c9e05d45f38a9d0242051407280ef177905d603380b7083a0d143528a630d4e1ad4355866d0c5e00ec0c188d71b8a07d40e387751876086410b8cdd159a027c14e818e82cb00d4020806702ca02dc0ba81e3047a10746db8183124105d620e83450d4a2ac45318b390351059620e817481df078c6774067816e2aa4356864f07462f9c54e837512b9010601a804101de06c40338165130e009c07e836704021cbc086896082cb10743b083450d4a298c0d98165125106ce05b841d01fa0bb2084cc671251019e5e180ef016e1074014810903da019c08c8be703660a4c4974109930e04244ce41b3865633642df86a512f203f414f40ef9306271451781d9033610ac55487d70d4a1aac4e48a630cda180c14d813e80832aa43528a63036500d601a8283064202dc2c38321188a0ea426080b700f60a3c02082fb01de1d8415c8d3717ce2d8454e8ab5164630040d2828103da2f4446a84f11a9609dc3a487651abe12640c68a6c85731584497428f801a02dc63e899505b20a3c49a81a50edd0a3e0fd82b8850700d405b800d11e6010421583450d4a1aac356865d0cda193c0e384b10cbe23440b5828f01bf371408881330506037a147c0b7001a23cc215804111ae338c6eb84f902422a94480416b885605ac1a241b3816e003447982fb11f605944734035836600d414742b995fa0ae4333428f816e15bc3b08940806b00d465e80b70ade1d84497842b068a1aac0ffc66d11e22bf201ac035016e07761908586806b02dc0ff82fb001a07744ca800d109e02dc2b7842b126a0d1419b803483ff02dc2b78bc303fe1f2c37141ff83fe0ca462186e31aaa35fc35584970cda2bf44ce41b3816e06cc17d88ff08560a3c47d42b98c4228b46c18c4c856f24a4117892e855f0dc465c4237959a131422c858301fa0d9c442818f013e0e5c27f851a84030d9c11b8d4680ef080403b42ab800a0a8e0058bc083bb07640ee897a851f0d1435586f3065207f469481c71936125c14740998132014201acd9700690a6e24e821709522e5a14bca4f130d025e04b8050852b0774149c81d02061b92148c7c3136902661948099182106060cd814f03820602147cd5306890a36272812a8517000c095428997d602ba11ac5411b2908a62588234816b011c37880af016a08a4059428384f22b3a13fc2831ae20c5a13ec2551a9909ee1648016846b03b41cd81d1046909961aa81e19b0a0bd20c1c6c11a8d005e1408579002d04262c6810903c2060a11ac2350a79091669c823797ae2ec211ac27b0c8108c62e68050843f2f9c1fd421d8336117c0138b4d0ca636b2107c1ab1711081e00689ac8097012c5388b3a83b7076c5818062840b076c54d418394ee1b941868bce82e70bec0d9412b841623c43ab40ff8ec2) (q (ReplayFast.packedGroup 6 0x10845c8802300ee187411b861880eb04ac4e4822b13a100e601a8001051e369c09589d102560be45fe89b28003000401a84b900060c6c18b83af036600e405b4001806a06cc25c800306360c5c1c9808d011e1084636803511f2040c5f0800100ea2242000c129084220dc18980791872191400083890c5501d600182f900e9023e01a81b30972000c18d8317075e023c0464079866a188435b821b00f1023e143808f0246270c5f088b8811b02dc01a84b900060c6c18b83af072606cc0c082f904c2266c115808c8303048c115842118da23e2091c9c3006a000c09180f905f20602091c129082a0a0417c89ac818f10f40d7403583fe0b640638123006a04ac0d8821d053507fe09180350539031e05b80c715b200d409181ff17d20a7416c812b00e204ec0c2816f0e7d0a7609589a083ff04ac01a89db0256048c01a88ff038a01c407c89a100c607fc30e41fb8256274432c89b28247048c01a8071041604ac0d8821d03f61d42141c72f043b0d9c4e4417581f21dd2091c123018e044c0accbb5016d048e01a812b13b604ac01a817501ce056416a80c7043a0a0c385861d0c32186c33186310c96050c6428123053905d60ac80c702ea0a5652d89fa808310c4020415982b2031c56c8294853b008c0ef812b12ee167c5e6835d013a002c5f94295825600d4038813b030a01c4105829183f61cf2141c12b01ce238c09181430c8e191431c8621156e1c1210ec0e7030a050c32386450c2e1c2c47186fd122d0616091812912e5039e07c80e711c505660638035025601c40c282dd02ea247407c815882eb0c640ba4159822211e410580b90e5609cc0ac4185806a01c41058de48283040c2108367052903ae0a1852d0c8d032e2c580ca818f04ac01a80ee811b2ff44d240758cb223ca01ac0c700ea023401a89c708420d9c07e88fd004631b45c883090c2a18643108631013a001c34f40c7826a023604680c700eb02dc18e8035036201d45da8cad15763334075842106ce28743b482dd161a04344b340eb9622272a063c0b7006a01d404680c703620d9c210881701d62404092c4350fd1031e47b82f91aca26b2046c075006a01c40d8807b084203f41b38a1d052a03740b0808d021a07ec6a8879f1496335c629408d80f603ac0334075806a01d44e3822b139d01d605b803500ea00e60468bb505f206c40568039138610841b38a1d053a04344af4039845600e44d6408d80e2042c141807a80eb00d403a89c311f2108407540758456031c47b4035816e023418c8075011a00d447e8c5705f22dac4d8408d806a04d201cc07102520ddc0a08740806b00d418c803900eb2ed417c8be901ca2b64038812500ea2b041404075935e06144ac4039806a01d417c8319195600e4258821c807332ac1988039077e364430a870b011a240210ec8f315ba03e438581fb0c3a2804336857f19ea0a4203ac03505f201d45fe8d6511f101d647980c7135d00d603a82fb043a00d41df81c7006a04240fd8c0a843b0bec1574075853e0c841538c45095201d40e381fb043a02d465e816115fa19a432e870317d2003210ec1c704390abe0858bfd00690a9e014810b00ea10541538b7d01b90a9e19a8129198e06fc0fd8483181a0b640cd8161197a02d214fc29f00ce03e438586150c36281c3258c85021210cc61f8aa50b7604840a182d505b205842cf85f714ae349c06e8ab70a710a7e08580c700cd0a764cd82d9053705bc3b4429585b21af2149c8c117c62592147c12b01dd0a2e09588fe850704a421d842103620d9c0a087b085032ee45ff423d86ce03f45ab86bf0b0908de0e5814f0cc618c409381bd16ea2f02093ca4700c503166e380e280ef03e4011842106ce2e446368ba30c2a186430d83090c4218c43258a29024e2f040a2814b0792001c03b80c4846300a46f08bb482571394038812a84570d9c07e884100022c72063c0f914f204a4063861a84470edc1dc8ca71881074637681d11b661b0a106c87b1345081e1b3888117ae0f220d2c2a70349030602680c08407000c1184201862a21220cfc19f103107e60cf8c4883a70edc64741cd8da2000a0d9c19f175506be67280028353289c001419f8636000a0c7c2c305c1061620a8a7283070cbc23e41819aba243a0bec42d1a0d004e2e78013134505d621b85a482e70cbc0c2416b8862339a020c20319ce14bc2d58041080100360068d9882cf00341154165801a364a0b0c00d132d054e00688b682a3003442a413f801a216209ac00d1379042e00689b8821300344e040ff801a24da07ac00d10b503be00689be81db00344f340dd801a256a065c00d12d902fe0068952816b00344c04097801a252203dc00d136d01d600689ba80cf003447a4041841a0ffa01ac9ab001b0034020807b067200d400180b705f626ca020c87900ea0ce405b804100f600d4215806700520bec10f8ceb034a10ec006876d05b22652033c06700eb02dc03d8035012e00a417d882d17d2003403a4097816e05cc03dc339006a000c03d89d7174e01ec19c8035000602dc47f80970052262c675819b038226840a88c9e81333464406407b90f2026404b807b00cf003421580b70652019c47b88d1155223cc01d86ab0d4e1bcc35a8d2908f60abc17a409980f610ac19c80b7065200d405f80290132087c21d8ceb034a) (ReplayFast.packedGroup 6 0x186c325803b190a04240ff81f501fe000c0338023026a077c03186190c62187433180f5104212c45a681b9037602d4005814d04f2026c116802b007603dc00d803d17a6352c0cb81f10222167c16f82b283ff02146e2812115d2042a000c001056d04b6000812c83f7000449f41f7800224820f1c001124907660008898839f000449441ab8002249a0d3c00111a1025e0008096834700044984191800224ca0c2c001125d0606000894282ff00044a0417b8002225a0b3c00111350596000893a81d3000449a40d780022272069c001127902c6000892a8147040c07c806680a336340514005800a059c07780d7021100160b3801f0b9a001405880ef01a60b640b08d2708660142058c01f000a0ebc0b3831f0b3602c41ea816102ca10240e281a6800b059c00f80050fa6059c0e280dd0e42042a002c1c501fe00ec09a80ef01ba31640fe80e90c3a186451881770dce198c318819500562f6c2af8457000a0534445801a82ef02d413180ee82cf019c081c177020600a405a80ef02fe05ec0b38bed01ca044c06e845102c105fe0df81d915ca04d20bdc01f02ef040c07f8003156a07d409a80b51a8628b4370817702c207b45b08321160a01ea0bbc10301fe000c05a8135156a07d46a18a2d0dc2198431e81c102df05bc0ee807a82df000c07f813509622a740908b4702122d6406e8be70405040e07f803b005229fc1b780f5026a040c54e8ab500ee2fe409081f5197a078c0e3807b19de05bc08680b301ba05345ac8b1917e1048e01481228207115c081412397da0884091401f8002007a081c0ff06de04d454e812100ee32f40f1807b19de043406e8b590c7e1b9c33d407781fe0dbc09a81c709622ad40fa8a9d0242058403b807b0dde037407d800d163501de07f816105b20dbc09a81c709622a74090810300ee2f9c540810a82df352c0d18d8702f5059e1908ac882b31084013813b86ce091207fc00101fd04ae0008003003d04a60a9810b09da0372073c8b9051a1394066c03b156a1d7c6a882088197000449c40c787661f3205fc0011299013e2108228803f03fc03d801f016e108405f804f021a2f9c21d81b106ce03f43d2404f809e04d407780670046077c385861d0c32198c31882a3142902fe05b842106ce037469c86bb140e0baa027c04f003e02dc3d6806680e30a945848116809f03bc2108811072a02dc0858399073600ec261804f017e057406e8dc503ea0d9c0e2882b0d1a2e8c03886691b16086205fc8110736040401180bf00be371430e81f50cc60a5c54280b4809f007c4088395016e042c0b3839301ea032c0f2802b018e06ac23787f1009e322c5e884430d0e100c5f582348197040407340bf84c602fa00fc01f02c204d406580ee803f058421082d9003e03341918b61043e2b240d2843b03620d9c3ef40cd82c20b64081811f06ce06c40b787a2803f058408182d90842052c323815301de070c00f83670199048e0858d3101b9033625981fd0199041e0fe86e70cda198c5ed8217142a115c0bf40ed82f202d2073c26301690336317865d17de0272065cd671a5e35b2063c46f041d02560868bb480730bf41b78039035d023e0018134811b09d40e6407781ba05842c6800d0542033203ac4b909ee1c1c67f4071820e0d9c5158b368083088c64a403980060c6c25c831708a6116c21e88b30bd22f1201ac003063612e41f98316806312e401c834d03ca07e2000c001006200d40388041025608742c584e3119501060958964806b01dc0208031000200d40958071023207a4656807480e300c4038828f04162b640008031025601c409d8185052101de095803100ee00041494077800200c414782f902560a2c0118965141226ca03ac0cb01d90106018804102b20a3a020c035006200041478077008206c4610812b0505010618d83a900ea010203bc001006201c409d812b030a039c39240758636166c21b83db00ea30ba025c2fd016d00c601a8003006200040258077023207a403cccad016d01de01a800302b200c2025c035006202dc01fc4b900060c6c18b8bb5079a06ba018c0350062012c05b4031806a000401f8077027200c4610811700060c6c25c81af062e06c41f7838a80ef36c4001403f806200d401f80c680970bf4001403f816e00d400182fd000200c401a8003063612e401f80b7062e000c25c845305f222cc2f481ae807f01c4000813b006200d4001831b097207e426c807702ee11ac0b68317007e0c14025840505e6006c1ac83bb012a15d4128848b180500fe18b82f919e607dc2dc83bb06b2006c01f819116c501de0008031006a000c18d84b908b60c5a01cccf303ee311a018c0b7006a0b0401a84b900060c6c0008077022a00c403c831705fa0eb4001831b097200e426c83cb035d00e601c8cf280f3000c18d84eb0b3610dc03a4077806a000c01882fd097233440f280030636169c26c8d0119e607dc59485c680eb0f6c1ec853306a20db201cc5c70402093c520403185f2000a000c0b7006a00c4000826100720a3c17c8077157a1382018c001025601d401889c911fe221c46040318256000403a8035051e01e42188449051623044d08031039e2c4a03cc12b0516274429b88c080ef07ec09589ef17fa278203ac035000200e4147831b025601d41da8a1b0952272447f88731876)))) (q (q (ReplayFast.packedGroup 6 0x360068027171e0582013c00d003f2e3c59484e0802312e40d48b2304020f4401f400d803e0044006836f004e0304457402789720334000401f8096007a008c001001a12e46508ceb021a003c0408289003e0004675800f01020034650810d050a0004675800f0972028412b824b004e0004675800f00fe00440f4832315fe136c1fa85a315e619da013c001097233ac00780a1048601fc0f4836f099a08e455e88dd0561007e00684b9003d0036095800106460dbc18b800d0a0a144463583b7004e2bfc01e804b08ee2f1422288b300721cc4378403f98de136201ec32300020c5c0068c6b076e009c01a800f0232316a01ac289010100ce02381e0805f0284021813d09d1009e0f4832315fe137c2ce843c801b0c8c18b800d004e00cc01789a911620dbc0bc897c805f0c8c0008317001a009c019839306de00d417b8aff081200f45e2857f007e173455e85ef041a0eec4d08333005e04c406a8069001e02040508a8d1b4100be03f8083173a00540178d410412036c52980e5094e11ec665869105de265201fc00115fe0bdc019836f087a16a408e83f30a4a020c5ce89f90412294c253403d801a0c8c18b8027007a2bfc26984a5007e268c171843d0cca173a01fc84b048e292201ec32300020c5c03689ff197e137c00786730ebe020403f8abd17d6159201ac323062e0034019839d0002009c4ca804704ca1bc2019c001153a2ed401d8ab5043e0354144402780023284675810d001e0eec03f83f315fd00361918001062e06bc0068ca119d6043400783bb006a01fa006c001035e0c8c18b800d07760f8455d80350cca0834171807f09ee347c251818c801b000468280b6800300cc0c2836f039e0004013822f02f606640064033807a00cc0f481f90b46073419184b9062e297450d8c050d9e112c03a403d806612e421780cb006603f401e81e903f215fc40d818103ee109c103403d82f600060008033806605fa000c033007a32b40f481e7097200fc0d78051087a0154039818500020b643ad4055897207a40f3823b0a6a2f12028c03f006600f40d98230807300fc17c8038807b000c04b4033806600f40bd84e504160dbc019803d11e2073c0e0819901761eca019c1e703d206fc002803305f20bf402882d900aa02c40c1898680ab07f45278a2d0cce08540694051835606440b981a28067079c0e781e9030a139410581e9000a01440ca819b0332035c17b81fd03b200cc1718ae1157a059c1c383770ea501460fe84e50416079c0f48745148a1d3a006c0a3001900f665680fe803b0d9c065400d8392334a004c18f1a21001602a801f001202d400e806700aa03bc002835d01fe32f40b081c3001a079c09a803d0246054a01ec1fd02c20b6424086690c5e19745f8800b1855003600e8067001202d465e8321005a00141ae806f198e2d84072800d025100760e280f9007a054c00e805501de00141ae80ff100e187430c86630c622b9c5d8808700160374028807b0326042c1da81331b52038a028c03d02a6007407c88070c3200141ae863115ce027c5d880dd0016021c30d864b0c3a198c02a80ef075e01440b08cf904f20312028c1111b5230ca01ec009016a0154077800500ae130c01e805102c20b64102405189860d740f2803d004603e401581c50966019430e86190cda198c318806303720654005814d00a1015e01180f9001202d4015805501de00141ae813503be1c2c30e86190cc618c40838a15045a34ea02ac009016a001407f8003016e00ec02a8067195603e403b805702c20b64042808303ea076a042c0ff016e00ec0028009016a0154033808f000632ac03b805702c20b64385861b0c9603e4577407781fe03dc69b87d501ba1eac0854057800a0d7400480b5011e02dc02a806701f2008c001870b0c3218c41438cab00ae027407f80b70006001400480b500aa019c047870b0c3a198c655800b01162fc406e81f50185015e25880ff0e161864318861d0cc6008c07c80b5005600ec09f815101ea208404e80870016022c044801b141e2fc40aa82bf04b609742ff86831505015603b8cbd036100260ae800506ba03fc0a781c1004e002403380f902ee0194047861d0c32186c3318a650c62192c5fa81f5010604846468153007603fc5d8814301ba0b746e2809a801300140d88009004e01540758153033207040a7800506ba023c25880ff00ae182c307862f0cba192c5d88bf501ba07d444780df010a042c101812102920422075c08f038203fc55a81f51a861984516863d0dc205ba02ac05502a6077400f405581de05740764009800a0d740b0800902a608bc07d809f0c62192407f82d90e12050a004c22f01f6009c0ea81990146027c0b185ad00120152051c6550cae16b43088dbb000e2ab204dc2030211013e0e38134800b001405b400d82c2037404d816105b20374047800d009e01ea006c08f02c2003406e832104fe03ac0908aa501e1026e6b580ee80c7085c01ec08f03fa03ba002c103000a019c051803d01ba000c09a81df00c6186c32586190c6218545038023011615dc5e0810b190a01ec0848433154a16ec09081431ac20b540b0859f0bf100f608180ff000a000c033813503be028c031861b0c961864318861d0cc600ec01e807b055636240ff403d820603fc002800300ce04d40ef80a300c6) (q (ReplayFast.packedGroup 6 0xa1c0068900802309c403c4003800600262e680050002169c18f804b00e22b64003802f002201cc6884003800a0c7c001800915b2001c00889dc80132ca4002400389ca001400080f9007601f40428ad9009a04f4088873480030014001831f003e005c21882c102ae02fc0198001022a017c00e8097011e0024422401789c2007c0098003063e10dc00b85f303de019c0fc810503d5005e18f8003008a007c045831f086e1e34009810500420c5c04484bd002d022e15a81eb0a4e3142044c78d063e008429483d4808b0004594809f036900d602f8034806710c45e680bf14ae022408a402f80de017c2e7807b027202942ad4017848209c45b34003800a011405b83cb03520f4c2d0859b063e0c5c64a84cf000614fc50982430482005c5cf802e80070c7c001831f0002073426e85a107a60154026805f012a026c12b8b9e802b00ec04e400386920012000c0051652004c01982f700060c7c0228431015a00042d083d307960f3c1e88c95099e129c03a80a3002a2ea433b8253005d0006009803308620b8c00085cf13460c7c02a819c808b0c7c1a44033835231c40d040038a86022c001801305ee068402240038116000c04682f100650236001804593f21244022807a8117150c28984bb000a0c7c0558316807301ec03e802918b600e405481a901aa025203cc08b05c901ae04580b0805702340d4401380d62afc035850f0a0e092c124823f049a089c1128431086e171c2ab82e5007601e453f809500560ebc6e88dd501460f4c0f9801280f300ec0148a7e80d701ac1b4877680d70d9c42f402d800a012c0164047804610f2016c02d007600a403e8bed018500b6016807900460312016c6df005a00ec03e80a900e207d4042831d000e2e1c15e806b008e2aec1a4813d01a2006c0b4818b029a05b452f82770f7a10244ce89c506ce0742023c2bd170e011c08c40c5807600a403e808518b602a4691406b816601ac070803b00fa030e04280a915b204f203cc1ed00f101ae18e802900d602cc62d81ed009601c401d807d02320354068831702d2006c227816d14be09dc3de89d481670c7415e803b005201f462d8113021a008c13e809502b602ca027c1bf1956013c36f81c703822622060cc5b007603040548069012903060878046813b01d404d40578086020c12d4009886202742cd800900ad02de0348004814b090c120820880e300ec03d405b80b602da02cc059016d00a601480b6805700ac05b403b807602da008c011035d004e15880128083134c020406380e2047a023c04700c500fe01f80a480ef14fc03b405580aa09fa050c4cd014102fe18c816a81770dbc68640b596ca057a058c26d05c900fe063803e815f0fc41fb88d500fd02ae18a831b0dae0d241e884d8814706a404d40a1889a11ca04fc08b15bd027621b8c890b362eb2000c5c9000100be0178000807300e40004035806a0002019c0330001015602a8000807f00fc000409b81420002008c011000101c603880008133026400040979b8a000204ac0af0001023e411800081170b140004089993a0002043c0ab000102163af800081072c8c000408192ae0002022c045000100ee01d800080ff020c000407d80fe000203dc081000101de13b82ce809b01340004075800201140c3808080e7090c12782e480df00040a38027010501a656c802280cf172c2b981b680cb1e1c03285df0bb61f8a032c7e50bc21fd2031c43d15fd010e0008043025e01fa02fcd1f0001015e52b85fc80a3002c08b4023800202dc0118c0100162ed408c82bd063a2aec1188cad055a069462582fd017209dc1398171019227d44c3815912e9008e00581171842008c1874047808e0002011c00b00ba03e4109401d80020ed418b8133193a101c0288435059a2bda005c00117ce02da003c2f9016d0006000805f0195000605b80ff05f2019402f81b10016019c00e805708420604074817d047a1acc35881fb0c2e2ac4317868f00020f240d3857f00462cdc5e081bf000e07e452a817e80af108409280fe8017018c07f80650016069c00080bf157a01a2005c063016e019c03283e10046015c0f183b50046015c0f1842106ce2e445d18c6d0c3a186430d830d0cc618c43258a291782052c0a283c9010e002c04482bb04be048414c852101c604b413c86430cea06f40e5823280d3018c0c0823d01a5019e07f80e50202019a031c063016d019602f80650195019e5da81a680cb0594032805f003a03fc07e8b4b0d761b145038ab90aee07dc59781a700ce05040c24067812a02da032c16508160e5402f801d03f6000463181a680c70bf407f405f81fe017c02580d280bf017c0d3806302ca02dc07f8be9176a0be40fb80e50d9603a202fc06302ca02dc01180f900be186435a80ff1652060417c838f06ee03a2031cad901fd015e210813a80a712e40294055802e04c4164808280a30c5427980c7080d013612a80430141011e18e81331612209c13d8082807f171409b80f28063067c01881cc807b013405b40258972009201ccbeb00fa02bc05080d10312006a013c2d10f150036191800d097a15b45e2800d097a0c8c00080270072058418b8575077215b41b781571a022bfc25284a109ee00d421e80450bea0b1401740398646164c25e81e909bd009e006850b0a02143c28685091719) (ReplayFast.packedGroup 5 0x5e01d808500ae003a00ac00111ed002e01d8069001600e4016400b807601f4090800b06360d242048015002e006400081270ee900660008c3a802f00045764015800206fc0058007009601a401d82110e92343c03a80310135002e00081b100d20034027800f00161cd43bb800102e9002e000800b008600ec03e82d5023e03543a68011810600ec03e807100260ab403b80b5068e23542fa400f8076354404d400d807601f40548094801700040018b0d001602cc006805113a500360008003161a02cc4e5883b1201002e0018b0d0016240418e801d00d9002e00080030016008c4e9400b8002000c68440098092000e0048003009e002c0e1800c8007003c00481bf0006136c027400f801e00240278003037e07e400a400f800a000c00481bf009e07e4237831b0b9a003c04d8af50df200441338078802317340088004801f002402784710b9a11bc1218555000a0c6c00c800300e6173a001c00f0b9a000c1218a3d00e60014004804f0636004600c818c8007003c0028009009e00440df80030dbe006c050846b0176005c52e848d0a7e02643f98814802f0014004804f063615b42e681bf0006003c00d80a10026329c020801718d600d200dc1cd0076026a007c5cd000a0024027831b003206fc00182f708de024465f800f0319005e0008013035e00ac21e4011838a0022001c0090006002a007c07300d6004402984a6800700040028009009e0c6c2b681bf0b9a27fc67d800d001e000c521828700f62dfc067400b8382071447340098e9a007c0058001000a008c0008005063a00742e6843d00de006c004400b8002007c2e68017001610f421682dd0ed9006e0008ce508e9002e000800b0236009a00bc01f0e9a0004010802f002e045c02180b90482006c038402f800200bc01085cd004e10f451f82b304d60192013c001004d00be00080210b9a0ab4017802781023084013402f806e018403f402785ba1cb2010c001000a173401080470b9a29840eb402180021734010843d0011008600080170102308439d872d0ba61ce200fc5cd052900760f4802c8037000400285cd087a00dc2e3850100ca012c2a9401980de00fc0578348802f00040314009801206b42ef85d90ff100260d687e70ba21f92001c2a905c50006002804b0076021403e80710632004c56c8b29000e016402d80ad1b6a009c51c8a1119ee06342278d51013612fc0018019165228e40c683190692021c12c80b904d2000402a848f017900061d783190026044400081d307b900060008a3b0f7a2762001c0a70036096413480d901a2024c39a80fb134616541594001800a2ca400180090002))) (q (ReplayFast.packedGroup 3 0xcc01b8009000e23e44798d630d2a13f43644009807a000c0188007006602b4002800900020074011801f003306a41bb8025005d002601c8005081204040a28b930c8d000e00b8003003200a401a4003807200fc02e800308420514323861700122cda01fc101000500e60908017807601f2009c013002d001667280048023004400240378072001201ac0c10009001e0038004806736c4002403180960012000c00101cd002e005874a805f002c3b5402b8002047a013c0011221008e00089c880430004487401f8002270a001c0010006272a00ec0011359006e00089028033000c480401380260012005c00b0009) (q (ReplayFast.packedGroup 2 0x2400b8003010e001412c8001001a09bc00780f90e6a00ac06a8011001500360098009816e0032000c001009d001605b8007000a23e2003c001005900160008039002a23f41ca800711e60cb44b88d62800300ec001803d006200140198007006e02b4004801d0002008400d8019004d007601d80030072) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19873 : (runProg 6 (evenMask 217) (s19873,get4 s19873 0) p19873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h24 h34 h36 h38 h44 h56 h72 h74 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u44 (R u16 (R u10 Z578 10) 16) 44)
  have u80 := (R u16 Z777 16)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u69 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u76 := (R (R (R (R (R Z4747 u8 8) u12 12) u56 56) u72 72) u120 120)
  have u100 := (R (R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72) u120 120)
  have good : Claims4 f s19873 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6000,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1160 21),(R Z2430 u103 103),Z3321⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z6610,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,(R Z1495 u85 85),Z2616,Z3589⟩,⟨⟨(R u16 Z686 16),(R (R Z7000 u34 34) u98 98),(R u16 Z686 16),(R u16 Z686 16)⟩,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R u121 Z2931 121),Z3840⟩,⟨⟨Z934,(R (R Z7523 u34 34) u98 98),Z934,Z934⟩,Z2214,Z3160,(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6134,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 (R u27 Z1267 27) 57),(R u44 (R u16 Z2448 16) 44),Z3382⟩,⟨⟨(R (R u10 Z483 10) u12 12),(R (R Z6769 u34 34) u98 98),(R (R u10 Z483 10) u12 12),(R (R u10 Z483 10) u12 12)⟩,Z1524,(R u100 Z2676 100),Z3670⟩,⟨⟨Z724,(R (R Z7058 u34 34) u98 98),Z724,Z724⟩,(R u101 Z1940 101),(R u57 Z2953 57),Z3890⟩,⟨⟨Z1013,(R (R Z7695 u34 34) u98 98),Z1013,Z1013⟩,(R u37 Z2291 37),Z3201,(R (R Z5123 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6378,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1379 91),(R (R Z2486 u80 80) u108 108),Z3449⟩,⟨⟨Z618,(R (R Z6846 u34 34) u98 98),Z618,Z618⟩,(R u27 Z1571 27),(R u101 Z2740 101),Z3746⟩,⟨⟨(R Z775 u80 80),(R (R Z7135 u34 34) u98 98),(R Z775 u80 80),(R Z775 u80 80)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u121 (R u91 Z3038 91) 121),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R u24 (R u21 Z1096 21) 24),(R (R Z7747 u34 34) u98 98),(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,Z2339,Z3257,(R (R Z5412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z6547 u34 34) u98 98),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,(R u27 Z1396 27),Z2559,Z3522⟩,⟨⟨(R Z669 u69 69),Z6928,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1653 u80 80) u88 88),Z2804,Z3810⟩,⟨⟨Z899,(R (R Z7358 u34 34) u98 98),Z899,Z899⟩,(R u44 (R u10 Z2121 10) 44),(R u57 Z3111 57),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z1113,Z7785,Z1113,Z1113⟩,Z2382,Z3283,(R (R Z5734 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6063 u34 34) u98 98),(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1196 u85 85) u88 88),Z2435,Z3351⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z6670,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1501,Z2632,Z3599⟩,⟨⟨(R u10 Z690 10),Z7011,(R u10 Z690 10),(R u10 Z690 10)⟩,(R u37 Z1879 37),(R u121 Z2935 121),Z3861⟩,⟨⟨(R u91 Z973 91),(R (R Z7528 u34 34) u98 98),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u44 Z2224 44),Z3174,(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6238,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 (R u91 Z1295 91) 121),(R u44 Z2452 44),Z3388⟩,⟨⟨(R u91 (R u76 Z544 76) 91),Z6795,(R u91 (R u76 Z544 76) 91),(R u91 (R u76 Z544 76) 91)⟩,Z1542,Z2700,Z3692⟩,⟨⟨(R u16 Z733 16),(R (R Z7085 u34 34) u98 98),(R u16 Z733 16),(R u16 Z733 16)⟩,(R u37 Z1961 37),(R u121 Z2975 121),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z1030,Z7721,Z1030,Z1030⟩,(R u101 Z2304 101),Z3207,(R (R Z5174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6398,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1383 91),(R Z2511 u33 33),Z3471⟩,⟨⟨(R Z640 u5 5),Z6870,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u91 Z1590 91),(R (R Z2777 u38 38) u56 56),Z3752⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z7150,(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,(R (R (R Z2061 u72 72) u103 103) u120 120),(R u44 Z3066 44),(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u21 Z1100 21),(R (R Z7757 u34 34) u98 98),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R Z2355 u38 38),Z3262,Z5441⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z6553 u34 34) u98 98),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,(R u91 (R u76 Z1423 76) 91),Z2571,Z3546⟩,⟨⟨(R u16 Z673 16),Z6951,(R u16 Z673 16),(R u16 Z673 16)⟩,Z1765,(R Z2827 u56 56),Z3817⟩,⟨⟨Z910,Z7371,Z910,Z910⟩,(R (R Z2164 u98 98) u108 108),(R u57 Z3124 57),(R (R Z4850 u8 8) u72 72)⟩,⟨⟨Z1141,Z7807,Z1141,Z1141⟩,Z2404,Z3293,(R (R Z5798 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6078,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u24 Z1212 24),(R u44 Z2440 44),Z3357⟩,⟨⟨(R u65 Z447 65),(R (R Z6721 u34 34) u98 98),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1507,Z2646,Z3644⟩,⟨⟨Z707,Z7025,Z707,Z707⟩,(R u101 Z1891 101),(R u121 Z2942 121),Z3874⟩,⟨⟨(R u91 Z982 91),Z7540,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u44 (R (R Z2249 u12 12) u36 36) 44),Z3181,(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6264,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u10 Z1327 10),Z2463,Z3415⟩,⟨⟨(R u91 Z554 91),Z6833,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1548,(R u37 (R u21 Z2710 21) 37),Z3725⟩,⟨⟨Z764,Z7119,Z764,Z764⟩,(R u37 Z1971 37),(R u121 Z2979 121),(R (R Z4760 u8 8) u72 72)⟩,⟨⟨(R Z1041 u88 88),(R (R Z7738 u34 34) u98 98),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u101 Z2313 101),Z3219,Z5278⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R (R Z6534 u34 34) u98 98),(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,(R u91 Z1388 91),(R u121 Z2529 121),Z3489⟩,⟨⟨Z645,(R (R Z6891 u34 34) u98 98),Z645,Z645⟩,(R u91 Z1597 91),Z2796,Z3757⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z7311,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u121 Z2096 121),Z3096,(R (R Z4817 u8 8) u72 72)⟩,⟨⟨(R u21 Z1104 21),(R (R Z7761 u34 34) u98 98),(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2369,Z3267,(R (R Z5490 u56 56) u120 120)⟩⟩,⟨⟨⟨Z300,(R (R Z6559 u34 34) u98 98),Z300,Z300⟩,(R u91 Z1427 91),Z2585,Z3563⟩,⟨⟨(R u10 Z677 10),Z6986,(R u10 Z677 10),(R u10 Z677 10)⟩,(R u100 Z1799 100),Z2845,Z3823⟩,⟨⟨Z922,Z7388,Z922,Z922⟩,Z2170,(R u121 Z3138 121),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z7836,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,Z2411,Z3306,(R (R Z5857 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6114,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R u16 Z2444 16),Z3375⟩,⟨⟨(R u10 Z478 10),Z6739,(R u10 Z478 10),(R u10 Z478 10)⟩,Z1513,Z2656,Z3661⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z7030,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,(R u101 Z1933 101),(R u57 Z2948 57),Z3880⟩,⟨⟨(R u24 Z1001 24),(R (R Z7691 u34 34) u98 98),(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u37 Z2284 37),Z3196,(R (R Z5084 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6364 u34 34) u98 98),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1357 u74 74),(R Z2482 u108 108),Z3443⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108),(R (R Z6842 u34 34) u98 98),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108)⟩,(R u27 Z1554 27),(R u101 Z2729 101),Z3739⟩,⟨⟨(R Z771 u80 80),(R (R Z7131 u34 34) u98 98),(R Z771 u80 80),(R Z771 u80 80)⟩,Z2011,(R u57 (R u27 Z3012 27) 57),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z7743 u34 34) u98 98),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u101 Z2322 101),Z3239,(R (R Z5386 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z6539 u34 34) u98 98),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u91 Z1392 91),Z2542,Z3512⟩,⟨⟨Z656,Z6923,Z656,Z656⟩,(R u24 (R u16 Z1620 16) 24),(R Z2800 u120 120),Z3780⟩,⟨⟨(R u65 Z872 65),(R (R Z7353 u34 34) u98 98),(R u65 Z872 65),(R u65 Z872 65)⟩,(R u121 Z2109 121),(R Z3102 u108 108),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R u24 Z1108 24),(R (R Z7765 u34 34) u98 98),(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2378,Z3274,Z5606⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z6578,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,Z1447,(R Z2593 u98 98),Z3570⟩,⟨⟨(R u16 (R u10 Z682 10) 16),(R (R Z6996 u34 34) u98 98),(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,(R u100 Z1851 100),(R (R Z2855 u103 103) u120 120),Z3833⟩,⟨⟨Z930,(R (R Z7512 u34 34) u98 98),Z930,Z930⟩,(R u44 Z2179 44),(R u121 Z3149 121),(R (R Z4873 u8 8) u72 72)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z2420,(R Z3314 u120 120),(R (R Z5871 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6040,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1193,(R Z2432 u103 103),Z3326⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z6654,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,(R Z1498 u85 85),Z2621,Z3591⟩,⟨⟨(R u16 Z687 16),Z7003,(R u16 Z687 16),(R u16 Z687 16)⟩,(R u100 (R Z1867 u98 98) 100),(R u121 Z2932 121),Z3841⟩,⟨⟨Z935,(R (R Z7525 u34 34) u98 98),Z935,Z935⟩,(R Z2219 u108 108),Z3166,(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z6150,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u57 (R u27 Z1270 27) 57),Z2449,Z3384⟩,⟨⟨(R u10 Z484 10),Z6771,(R u10 Z484 10),(R u10 Z484 10)⟩,Z1533,(R u100 Z2681 100),Z3689⟩,⟨⟨(R u16 Z726 16),Z7060,(R u16 Z726 16),(R u16 Z726 16)⟩,(R u101 Z1941 101),(R u57 Z2955 57),Z3891⟩,⟨⟨Z1018,(R (R Z7696 u34 34) u98 98),Z1018,Z1018⟩,(R u37 Z2294 37),Z3202,Z5139⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6382,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1380 91),(R (R Z2487 u80 80) u108 108),Z3463⟩,⟨⟨Z628,(R (R Z6847 u34 34) u98 98),Z628,Z628⟩,(R u91 Z1584 91),Z2753,Z3747⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),(R (R Z7136 u34 34) u98 98),(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),(R u121 (R u91 Z3040 91) 121),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R u24 (R u21 Z1097 21) 24),(R (R Z7754 u34 34) u98 98),(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,(R Z2351 u38 38),Z3258,(R (R Z5427 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z6548 u34 34) u98 98),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,(R u27 Z1398 27),(R Z2562 u34 34),Z3524⟩,⟨⟨(R Z670 u69 69),Z6930,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1656 u80 80) u88 88),(R Z2805 u120 120),Z3811⟩,⟨⟨Z904,(R (R Z7359 u34 34) u98 98),Z904,Z904⟩,(R u10 Z2124 10),(R u57 Z3112 57),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z1138,Z7788,Z1138,Z1138⟩,Z2398,(R Z3289 u56 56),(R (R Z5747 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6064 u34 34) u98 98),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1197 u85 85) u88 88),(R u44 Z2436 44),Z3352⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z6682,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1502,Z2639,Z3613⟩,⟨⟨Z691,Z7012,Z691,Z691⟩,(R u37 Z1880 37),(R u121 Z2939 121),Z3866⟩,⟨⟨(R u91 Z977 91),(R (R Z7529 u34 34) u98 98),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u44 Z2226 44),Z3175,(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6254 u34 34) u98 98),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 (R u91 Z1296 91) 121),(R u44 (R u16 Z2453 16) 44),Z3390⟩,⟨⟨(R u91 (R u76 Z546 76) 91),(R (R Z6796 u34 34) u98 98),(R u91 (R u76 Z546 76) 91),(R u91 (R u76 Z546 76) 91)⟩,Z1545,(R u37 Z2703 37),Z3694⟩,⟨⟨Z739,Z7086,Z739,Z739⟩,(R u37 Z1962 37),(R u121 Z2976 121),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z1031,(R (R Z7733 u34 34) u98 98),Z1031,Z1031⟩,(R u101 Z2307 101),Z3208,(R (R Z5179 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6494 u34 34) u98 98),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1384 91),(R u121 Z2516 121),Z3472⟩,⟨⟨(R Z642 u5 5),Z6872,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u91 Z1591 91),(R (R Z2779 u38 38) u56 56),Z3753⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z7160,(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,(R u57 Z2076 57),(R u44 Z3069 44),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u21 Z1101 21),(R (R Z7758 u34 34) u98 98),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2358,Z3263,Z5443⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z6555 u34 34) u98 98),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R u91 Z1424 91),Z2574,Z3548⟩,⟨⟨(R u16 Z674 16),Z6953,(R u16 Z674 16),(R u16 Z674 16)⟩,(R (R Z1786 u33 33) u36 36),(R Z2829 u56 56),Z3818⟩,⟨⟨Z913,Z7372,Z913,Z913⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),(R u121 Z3132 121),(R (R Z4851 u8 8) u72 72)⟩,⟨⟨(R (R Z1142 u85 85) u88 88),Z7811,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,Z2406,Z3294,(R (R Z5848 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6084,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u24 (R Z1222 u8 8) 24),(R u44 Z2441 44),Z3359⟩,⟨⟨(R u65 Z450 65),Z6723,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1509,Z2647,Z3645⟩,⟨⟨Z717,Z7026,Z717,Z717⟩,(R u101 Z1892 101),(R u121 Z2943 121),Z3875⟩,⟨⟨Z985,Z7541,Z985,Z985⟩,Z2276,Z3193,(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6286,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1329,Z2464,Z3417⟩,⟨⟨(R u91 Z555 91),Z6835,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1549,(R u37 (R u21 Z2716 21) 37),Z3726⟩,⟨⟨Z765,Z7124,Z765,Z765⟩,(R u37 Z1972 37),(R u121 Z2980 121),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u21 Z1051 21),(R (R Z7739 u34 34) u98 98),(R u21 Z1051 21),(R u21 Z1051 21)⟩,(R u101 Z2316 101),Z3232,Z5313⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z6535 u34 34) u98 98),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u91 Z1389 91),(R u121 Z2532 121),Z3491⟩,⟨⟨Z647,Z6895,Z647,Z647⟩,(R u91 Z1598 91),Z2797,Z3763⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z7312,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u121 Z2100 121),(R Z3099 u108 108),(R (R Z4818 u8 8) u72 72)⟩,⟨⟨(R u21 Z1105 21),(R (R Z7762 u34 34) u98 98),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2371,Z3268,Z5521⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z6563 u34 34) u98 98),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,(R u91 (R u76 Z1428 76) 91),(R Z2588 u98 98),Z3564⟩,⟨⟨(R u10 Z678 10),(R (R Z6992 u34 34) u98 98),(R u10 Z678 10),(R u10 Z678 10)⟩,(R u100 Z1801 100),Z2847,Z3824⟩,⟨⟨Z924,Z7390,Z924,Z924⟩,(R u44 Z2171 44),(R u121 Z3142 121),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R Z1147 u88 88),Z7837,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2412,(R Z3311 u120 120),(R (R Z5863 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6126,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R u16 Z2445 16),Z3376⟩,⟨⟨(R (R u10 Z480 10) u12 12),Z6743,(R (R u10 Z480 10) u12 12),(R (R u10 Z480 10) u12 12)⟩,Z1515,Z2662,Z3663⟩,⟨⟨(R Z721 u80 80),Z7031,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u101 Z1934 101),(R u57 Z2950 57),Z3881⟩,⟨⟨(R u24 Z1002 24),(R (R Z7692 u34 34) u98 98),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u37 Z2285 37),Z3198,Z5088⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6366,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1358 u74 74),(R (R Z2483 u80 80) u108 108),Z3445⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R Z6843 u34 34) u98 98),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,(R u27 Z1559 27),(R u101 Z2732 101),Z3742⟩,⟨⟨(R Z772 u80 80),(R (R Z7132 u34 34) u98 98),(R Z772 u80 80),(R Z772 u80 80)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),(R u57 (R u27 Z3014 27) 57),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7744 u34 34) u98 98),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2325,Z3245,(R (R Z5399 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R (R Z6540 u34 34) u98 98),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u91 Z1393 91),Z2548,Z3517⟩,⟨⟨(R Z665 u69 69),Z6924,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u24 Z1621 24),(R Z2801 u120 120),Z3786⟩,⟨⟨(R Z878 u85 85),(R (R Z7354 u34 34) u98 98),(R Z878 u85 85),(R Z878 u85 85)⟩,(R Z2112 u97 97),(R Z3103 u108 108),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u24 Z1109 24),(R (R Z7766 u34 34) u98 98),(R u24 Z1109 24),(R u24 Z1109 24)⟩,Z2379,Z3276,(R (R Z5659 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z326 u5 5),Z6590,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1455 21),Z2594,Z3572⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R (R Z6997 u34 34) u98 98),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,(R u100 Z1854 100),(R (R Z2856 u103 103) u120 120),Z3835⟩,⟨⟨Z931,Z7513,Z931,Z931⟩,Z2207,(R u121 Z3150 121),(R (R Z4876 u8 8) u72 72)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z2421,(R Z3315 u120 120),(R (R Z5989 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6061 u34 34) u98 98),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1194,(R Z2433 u103 103),Z3339⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z6658,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,(R Z1499 u85 85),Z2626,Z3596⟩,⟨⟨(R u10 Z688 10),Z7004,(R u10 Z688 10),(R u10 Z688 10)⟩,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R u121 Z2933 121),Z3854⟩,⟨⟨(R u27 Z954 27),(R (R Z7526 u34 34) u98 98),(R u27 Z954 27),(R u27 Z954 27)⟩,(R Z2220 u108 108),Z3172,(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6158,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 (R u91 Z1284 91) 121),(R u16 Z2450 16),Z3385⟩,⟨⟨(R (R u10 Z485 10) u12 12),Z6774,(R (R u10 Z485 10) u12 12),(R (R u10 Z485 10) u12 12)⟩,Z1534,(R u100 Z2687 100),Z3690⟩,⟨⟨(R u16 Z728 16),Z7064,(R u16 Z728 16),(R u16 Z728 16)⟩,(R u37 Z1959 37),(R u121 Z2973 121),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z1019,Z7699,Z1019,Z1019⟩,(R u37 Z2296 37),Z3203,Z5158⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6386,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1381 91),(R u57 Z2490 57),Z3469⟩,⟨⟨Z634,Z6857,Z634,Z634⟩,(R u91 Z1585 91),(R (R Z2774 u38 38) u56 56),Z3749⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z7140,(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R u121 (R u91 Z3041 91) 121),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R u24 (R u21 Z1098 21) 24),(R (R Z7755 u34 34) u98 98),(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,Z2352,Z3259,Z5431⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z6550 u34 34) u98 98),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,(R u27 Z1399 27),Z2563,Z3525⟩,⟨⟨Z671,Z6931,Z671,Z671⟩,(R (R Z1657 u80 80) u88 88),Z2806,Z3814⟩,⟨⟨Z906,(R (R Z7360 u34 34) u98 98),Z906,Z906⟩,(R u44 Z2129 44),(R u57 Z3117 57),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1139,Z7803,Z1139,Z1139⟩,Z2401,(R Z3290 u56 56),(R (R Z5748 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z6068,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R (R Z1198 u85 85) u88 88),Z2437,Z3353⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z6698,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,Z1504,Z2642,Z3620⟩,⟨⟨Z705,Z7015,Z705,Z705⟩,(R u37 Z1885 37),(R u121 Z2940 121),Z3868⟩,⟨⟨(R u91 Z979 91),(R (R Z7530 u34 34) u98 98),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u44 (R (R Z2245 u12 12) u36 36) 44),Z3178,(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6258,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1307,(R u44 (R u16 Z2454 16) 44),Z3412⟩,⟨⟨(R u91 (R u76 Z548 76) 91),Z6798,(R u91 (R u76 Z548 76) 91),(R u91 (R u76 Z548 76) 91)⟩,Z1546,(R u37 Z2706 37),Z3696⟩,⟨⟨Z750,Z7093,Z750,Z750⟩,(R u37 Z1969 37),(R u121 Z2977 121),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R Z1036 u88 88),(R (R Z7735 u34 34) u98 98),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u101 Z2310 101),Z3210,Z5208⟩⟩,⟨⟨⟨Z141,Z6498,Z141,Z141⟩,(R u91 Z1385 91),(R u121 Z2519 121),Z3473⟩,⟨⟨(R Z643 u5 5),Z6874,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u91 Z1592 91),Z2784,Z3754⟩,⟨⟨Z830,Z7167,Z830,Z830⟩,(R Z2086 u33 33),Z3074,(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u21 Z1102 21),(R (R Z7759 u34 34) u98 98),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2359,Z3264,Z5452⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z6557 u34 34) u98 98),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,(R u91 Z1425 91),Z2578,Z3550⟩,⟨⟨(R u16 Z675 16),(R (R Z6982 u34 34) u98 98),(R u16 Z675 16),(R u16 Z675 16)⟩,(R (R Z1787 u33 33) u36 36),(R Z2830 u56 56),Z3820⟩,⟨⟨Z916,Z7375,Z916,Z916⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),(R u121 Z3136 121),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R (R Z1143 u85 85) u88 88),Z7833,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,Z2407,Z3300,(R (R Z5849 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6096,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u24 Z1223 24) u56 56),(R u44 (R u16 Z2442 16) 44),Z3372⟩,⟨⟨(R Z455 u74 74),Z6737,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1511,Z2649,Z3647⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z7027,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,(R u101 Z1901 101),(R u121 Z2944 121),Z3876⟩,⟨⟨Z989,(R (R Z7688 u34 34) u98 98),Z989,Z989⟩,(R u37 Z2278 37),Z3194,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6358,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1344,Z2469,Z3420⟩,⟨⟨(R u91 Z557 91),(R (R Z6839 u34 34) u98 98),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1551,(R u37 (R u21 Z2719 21) 37),Z3727⟩,⟨⟨Z768,(R (R Z7128 u34 34) u98 98),Z768,Z768⟩,(R u37 Z1973 37),(R u121 Z2981 121),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u21 Z1057 21),(R (R Z7740 u34 34) u98 98),(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u101 Z2317 101),Z3233,(R (R Z5348 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z6537 u34 34) u98 98),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u91 Z1390 91),(R Z2537 u97 97),Z3493⟩,⟨⟨Z648,Z6921,Z648,Z648⟩,Z1606,Z2798,Z3773⟩,⟨⟨(R u65 Z859 65),(R (R Z7343 u34 34) u98 98),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u121 Z2102 121),Z3100,(R (R Z4819 u8 8) u72 72)⟩,⟨⟨(R u24 Z1106 24),(R (R Z7763 u34 34) u98 98),(R u24 Z1106 24),(R u24 Z1106 24)⟩,Z2376,Z3270,Z5587⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6566 u34 34) u98 98),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u91 Z1429 91),(R Z2590 u98 98),Z3566⟩,⟨⟨Z679,(R (R Z6993 u34 34) u98 98),Z679,Z679⟩,(R (R Z1817 u97 97) u103 103),Z2850,Z3825⟩,⟨⟨Z925,Z7394,Z925,Z925⟩,(R u44 Z2172 44),(R u121 Z3143 121),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z1148,Z7839,Z1148,Z1148⟩,Z2415,(R Z3312 u120 120),(R (R Z5869 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6130 u34 34) u98 98),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R u44 Z2446 44),Z3378⟩,⟨⟨(R (R u10 Z481 10) u12 12),Z6744,(R (R u10 Z481 10) u12 12),(R (R u10 Z481 10) u12 12)⟩,Z1518,(R (R Z2670 u36 36) u56 56),Z3666⟩,⟨⟨(R Z722 u74 74),Z7036,(R Z722 u74 74),(R Z722 u74 74)⟩,(R u101 Z1935 101),(R u57 Z2951 57),Z3882⟩,⟨⟨Z1005,(R (R Z7693 u34 34) u98 98),Z1005,Z1005⟩,(R u37 Z2287 37),Z3199,(R (R Z5098 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6370,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z1377 27),(R (R Z2484 u80 80) u108 108),Z3446⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R (R Z6844 u34 34) u98 98),(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,(R u27 Z1560 27),(R u101 Z2734 101),Z3743⟩,⟨⟨(R Z773 u80 80),(R (R Z7133 u34 34) u98 98),(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u57 (R u27 Z3015 27) 57),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z7745 u34 34) u98 98),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2329,Z3246,(R (R Z5404 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z6545 u34 34) u98 98),Z247,Z247⟩,Z1394,Z2552,Z3519⟩,⟨⟨(R Z666 u69 69),Z6926,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u24 (R u16 Z1626 16) 24),(R Z2802 u120 120),Z3789⟩,⟨⟨Z883,(R (R Z7356 u34 34) u98 98),Z883,Z883⟩,Z2117,(R u57 Z3106 57),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R u24 Z1110 24),(R (R Z7768 u34 34) u98 98),(R u24 Z1110 24),(R u24 Z1110 24)⟩,Z2380,Z3277,Z5661⟩⟩,⟨⟨⟨Z343,Z6594,Z343,Z343⟩,Z1470,Z2600,Z3574⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R (R Z6998 u34 34) u98 98),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,(R u100 Z1863 100),(R (R Z2857 u103 103) u120 120),Z3837⟩,⟨⟨Z932,Z7516,Z932,Z932⟩,Z2209,Z3155,(R (R (R (R Z4879 u8 8) u56 56) u72 72) u120 120)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z2427,(R Z3316 u120 120),(R (R Z5991 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6062 u34 34) u98 98),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1195 u85 85) u88 88),(R Z2434 u103 103),Z3341⟩,⟨⟨Z406,Z6666,Z406,Z406⟩,Z1500,Z2627,Z3598⟩,⟨⟨(R u10 Z689 10),Z7010,(R u10 Z689 10),(R u10 Z689 10)⟩,(R (R u100 (R Z1870 u98 98) 100) u108 108),(R u121 Z2934 121),Z3859⟩,⟨⟨(R u91 Z967 91),(R (R Z7527 u34 34) u98 98),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z2221 u108 108),Z3173,(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z6162,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u121 (R u91 Z1293 91) 121),(R u16 Z2451 16),Z3386⟩,⟨⟨(R u91 (R u76 Z541 76) 91),Z6775,(R u91 (R u76 Z541 76) 91),(R u91 (R u76 Z541 76) 91)⟩,Z1540,(R Z2695 u120 120),Z3691⟩,⟨⟨(R u16 Z729 16),Z7084,(R u16 Z729 16),(R u16 Z729 16)⟩,(R u37 Z1960 37),(R u121 Z2974 121),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z1029,Z7719,Z1029,Z1029⟩,Z2299,Z3204,(R (R Z5161 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6390,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1382 91),(R u57 Z2493 57),Z3470⟩,⟨⟨(R Z639 u5 5),Z6858,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u91 Z1586 91),(R (R Z2776 u38 38) u56 56),Z3750⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z7147,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,(R u100 Z2048 100),Z3052,(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R u24 (R u21 Z1099 21) 24),(R (R Z7756 u34 34) u98 98),(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,(R Z2353 u38 38),Z3260,Z5432⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z6552 u34 34) u98 98),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u91 Z1421 91),Z2568,Z3545⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R (R Z6949 u34 34) u98 98),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,(R (R Z1658 u80 80) u88 88),Z2817,Z3816⟩,⟨⟨Z908,(R (R Z7361 u34 34) u98 98),Z908,Z908⟩,(R u44 (R u10 Z2130 10) 44),(R u57 Z3123 57),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z1140,Z7806,Z1140,Z1140⟩,Z2403,Z3291,(R (R Z5749 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6070,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u24 Z1206 24),(R u16 Z2439 16),Z3355⟩,⟨⟨(R u65 Z443 65),Z6710,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1505,Z2644,Z3642⟩,⟨⟨Z706,Z7022,Z706,Z706⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R u121 Z2941 121),Z3873⟩,⟨⟨(R u91 Z980 91),Z7534,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 (R (R Z2248 u12 12) u36 36) 44),Z3180,(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z88,Z6262,Z88,Z88⟩,(R u10 Z1324 10),(R u16 Z2455 16),Z3413⟩,⟨⟨(R u91 Z550 91),(R (R Z6829 u34 34) u98 98),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1547,(R u37 Z2708 37),Z3699⟩,⟨⟨Z761,(R (R Z7118 u34 34) u98 98),Z761,Z761⟩,(R u37 Z1970 37),(R u121 Z2978 121),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R Z1038 u88 88),(R (R Z7736 u34 34) u98 98),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u101 Z2311 101),Z3211,Z5215⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z6533 u34 34) u98 98),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,(R u91 Z1387 91),(R u121 Z2525 121),Z3475⟩,⟨⟨(R Z644 u5 5),Z6880,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u91 Z1596 91),Z2788,Z3756⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7310 u34 34) u98 98),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u121 Z2093 121),Z3089,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u21 Z1103 21),(R (R Z7760 u34 34) u98 98),(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2367,Z3265,Z5462⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z6558 u34 34) u98 98),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u91 (R u76 Z1426 76) 91),Z2580,Z3551⟩,⟨⟨(R u10 Z676 10),Z6983,(R u10 Z676 10),(R u10 Z676 10)⟩,(R (R Z1788 u33 33) u36 36),(R Z2831 u56 56),Z3821⟩,⟨⟨Z921,Z7384,Z921,Z921⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),(R u121 Z3137 121),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z7835,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,Z2409,Z3302,(R (R Z5853 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6098,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R u24 (R Z1224 u8 8) 24) u56 56),Z2443,Z3373⟩,⟨⟨(R u10 Z469 10),(R (R Z6738 u34 34) u98 98),(R u10 Z469 10),(R u10 Z469 10)⟩,Z1512,Z2651,Z3651⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z7029,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2945 121),Z3879⟩,⟨⟨(R u24 Z990 24),(R (R Z7689 u34 34) u98 98),(R u24 Z990 24),(R u24 Z990 24)⟩,(R u37 Z2281 37),Z3195,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6362 u34 34) u98 98),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1351,Z2475,Z3441⟩,⟨⟨(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108),(R (R Z6840 u34 34) u98 98),(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108)⟩,Z1552,(R u37 (R u21 Z2720 21) 37),Z3738⟩,⟨⟨Z770,(R (R Z7129 u34 34) u98 98),Z770,Z770⟩,(R u37 Z1974 37),(R u57 (R u27 Z3003 27) 57),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z7742 u34 34) u98 98),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u101 Z2320 101),Z3234,(R (R Z5369 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),(R (R Z6538 u34 34) u98 98),(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,(R u91 Z1391 91),Z2541,Z3495⟩,⟨⟨Z650,(R (R Z6922 u34 34) u98 98),Z650,Z650⟩,(R u24 (R u16 Z1614 16) 24),Z2799,Z3776⟩,⟨⟨(R u65 Z866 65),Z7347,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u121 Z2106 121),(R Z3101 u108 108),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u24 Z1107 24),(R (R Z7764 u34 34) u98 98),(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2377,Z3271,Z5596⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z6570,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u91 (R u76 Z1430 76) 91),(R Z2591 u98 98),Z3568⟩,⟨⟨Z681,(R (R Z6995 u34 34) u98 98),Z681,Z681⟩,(R u100 Z1850 100),(R (R Z2853 u103 103) u120 120),Z3830⟩,⟨⟨Z928,Z7397,Z928,Z928⟩,(R u44 Z2175 44),(R u121 Z3144 121),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u24 (R u21 Z1149 21) 24),Z7840,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,Z2418,Z3313,(R (R Z5870 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z6131 u34 34) u98 98),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u57 (R u27 Z1258 27) 57),(R u44 Z2447 44),Z3380⟩,⟨⟨(R (R u10 Z482 10) u12 12),Z6768,(R (R u10 Z482 10) u12 12),(R (R u10 Z482 10) u12 12)⟩,Z1521,(R (R Z2673 u36 36) u56 56),Z3668⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z7057,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,(R u101 Z1939 101),(R u57 Z2952 57),Z3883⟩,⟨⟨(R u24 Z1008 24),(R (R Z7694 u34 34) u98 98),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u37 Z2290 37),Z3200,Z5106⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6372,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1378 91),(R Z2485 u80 80),Z3447⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108),(R (R Z6845 u34 34) u98 98),(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108)⟩,(R u27 Z1564 27),(R u101 Z2738 101),Z3745⟩,⟨⟨(R Z774 u80 80),(R (R Z7134 u34 34) u98 98),(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R u121 (R u91 Z3029 91) 121),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨Z1095,(R (R Z7746 u34 34) u98 98),Z1095,Z1095⟩,Z2335,Z3251,(R (R Z5408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z6546 u34 34) u98 98),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R u27 Z1395 27),Z2554,Z3521⟩,⟨⟨(R Z668 u69 69),Z6927,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1645,(R Z2803 u120 120),Z3799⟩,⟨⟨Z898,(R (R Z7357 u34 34) u98 98),Z898,Z898⟩,(R u44 Z2118 44),(R u57 Z3110 57),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u24 Z1111 24),Z7782,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2381,Z3280,Z5718⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z6606,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,Z1477,Z2613,Z3575⟩,⟨⟨(R u16 Z685 16),(R (R Z6999 u34 34) u98 98),(R u16 Z685 16),(R u16 Z685 16)⟩,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R u57 Z2929 57),Z3839⟩,⟨⟨Z933,(R (R Z7522 u34 34) u98 98),Z933,Z933⟩,Z2211,Z3158,(R (R Z4883 u8 8) u72 72)⟩,⟨(R u24 Z1158 24),(R Z2429 u103 103),Z3319,Z5998⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19873 ok19873)
