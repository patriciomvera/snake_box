import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s39786 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 57349) (lf 57349)) (node (lf 8265006124671624773784) (lf 963857191340261406) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4228341807) (lf 1117015866312949856) (lf 4228341807) (lf 4228341807)) (node (lf 136904835915977) (lf 6936669403027247153164) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379454313395251101828) (lf 3244381) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 8264843990133075312664) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023044231) (lf 1112518859728715788) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449747505) (lf 6936696432321592819738) (lf 7449747505) (lf 7449747505))) (node (node (lf 954862087519223940) (lf 126456924602470) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 97318524526737) (lf 1026930676673052700) (lf 97318524526737) (lf 97318524526737)) (node (lf 745499) (lf 1062947930162167856) (lf 745499) (lf 745499)) (node (lf 141303956283577) (lf 8560181050895361425440) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361549) (lf 1008913531397734458) (lf 10537361549) (lf 10537361549)) (node (lf 12953526453) (lf 1035933478955040832) (lf 12953526453) (lf 12953526453)) (node (lf 17181712606) (lf 5903651732698609958920) (lf 17181712606) (lf 17181712606)) (node (lf 70927023808609) (lf 1062946276331094064) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1597603) (lf 3522869) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 125355869470820) (lf 95119098552483) (lf 95119098552483)) (node (lf 1581121) (lf 9372081032898448162936) (lf 1581121) (lf 1581121)) (node (lf 909419) (lf 8781370831999322030092) (lf 909419) (lf 909419))) (node (node (lf 918828892453732493) (lf 3178861) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 6789194545579406164104) (lf 9298167903037351002136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679555) (lf 1112516661644951578) (lf 1679555) (lf 1679555)) (node (lf 958563) (lf 8191147086930162090010) (lf 958563) (lf 958563))) (node (node (lf 1253401) (lf 878307490923020316) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 8265006123018195828766) (lf 483379) (lf 483379)) (node (lf 191323345469468) (lf 1112518862949941308) (lf 191323345469468) (lf 191323345469468)) (node (lf 16980598971) (lf 9445795903220870905888) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805829783) (lf 125357748936804) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559963) (lf 1035951071141085280) (lf 105016045559963) (lf 105016045559963)) (node (lf 7315726437) (lf 8707583853505326350344) (lf 7315726437) (lf 7315726437)) (node (lf 141304358772929) (lf 8781541995173441486908) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113757855906) (lf 1026922979286351930) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744817) (lf 1112497968739041288) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104127590605) (lf 8781442889593360089100) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11879587985) (lf 3408249) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577741) (lf 9150341751067296202780) (lf 130304007577741) (lf 130304007577741)) (node (lf 184724396580942) (lf 87968916832288) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859763) (lf 1062934181703188506) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 1035935127954047016) (lf 1269787) (lf 1269787)) (node (lf 134702859460773) (lf 900825489865179176) (lf 134702859460773) (lf 134702859460773)) (node (lf 123710025195679) (lf 122057803939920) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768189) (lf 891802891542118436) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 53328528793629) (lf 1117015865977405536) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311925) (lf 9298276001523035996206) (lf 68723839311925) (lf 68723839311925)) (node (lf 1099005867797004452) (lf 8707655911099364409352) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3547567) (lf 999907975236288582) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972292462395396) (lf 3244363) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15503581351) (lf 123159530569824) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 1112479277309526028) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407411994799) (lf 1044912086343876620) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12147957907) (lf 3506559) (lf 12147957907) (lf 12147957907)) (node (lf 11879702695) (lf 900818891990007836) (lf 11879702695) (lf 11879702695)) (node (lf 122609976533143) (lf 1112516662316040228) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 7305703374689027883040) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983818403986) (lf 109964250431534) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564823) (lf 9150611973642008690728) (lf 1564823) (lf 1564823)) (node (lf 8657838175) (lf 1071986465699643500) (lf 8657838175) (lf 8657838175)) (node (lf 141304358985967) (lf 8781713118765142343716) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123705863954585) (lf 1008889889079164952) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472877) (lf 1135017069743407162) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076843046387410583718) (lf 999873890375827464) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244315) (lf 1071978764487606352) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286727) (lf 3244331) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 837761899331797032) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 1117018065336205412) (lf 8523341871) (lf 8523341871)) (node (lf 136904835899561) (lf 8559982881516640485388) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 3162463) (lf 1155085) (lf 1155085)) (node (lf 128104984289447) (lf 954862087250018328) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035945575395639430) (lf 1112519959240359948) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8657936465) (lf 8707583863400931000346) (lf 8657936465) (lf 8657936465))) (node (node (lf 5838659603) (lf 878294296514854936) (lf 5838659603) (lf 5838659603)) (node (lf 106114751766697) (lf 9371909845535072895004) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107586587) (lf 1153019922709741616) (lf 6107586587) (lf 6107586587)) (node (lf 9445854497302812360888) (lf 999887084515360800) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684894365) (lf 109964250579008) (lf 12684894365) (lf 12684894365)) (node (lf 12953526441) (lf 14228717740) (lf 12953526441) (lf 12953526441)) (node (lf 17181712544) (lf 7305604282303086018568) (lf 17181712544) (lf 17181712544)) (node (lf 70926889590849) (lf 8707863098672456384560) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2483101701) (lf 3473719) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 109962840899630) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567457) (lf 806221308240166920) (lf 70922862567457) (lf 70922862567457)) (node (lf 15906726115) (lf 738667310071709708) (lf 15906726115) (lf 15906726115))) (node (node (lf 11745353873) (lf 3342701) (lf 11745353873) (lf 11745353873)) (node (lf 8560118009301034123400) (lf 7084261378811794538524) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925315) (lf 1112519960179884058) (lf 1925315) (lf 1925315)) (node (lf 2056437) (lf 9445525683944693301274) (lf 2056437) (lf 2056437))) (node (node (lf 31338296188937) (lf 107213927727134) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466515) (lf 8412499016312405999656) (lf 1466515) (lf 1466515)) (node (lf 53332690001951) (lf 1153057306910392380) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846250171) (lf 792723699739787300) (lf 16846250171) (lf 16846250171))) (node (node (lf 122608365609119) (lf 139651400097918) (lf 122608365609119) (lf 122608365609119)) (node (lf 1126004373065261234) (lf 1144050656337707128) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7315693605) (lf 6936714436824497684488) (lf 7315693605) (lf 7315693605)) (node (lf 141303956119745) (lf 1062952873400860732) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1122439) (lf 3195205) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 1008911879311720512) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197728441) (lf 999897532694511624) (lf 141300197728441) (lf 141300197728441)) (node (lf 1135037413930598604) (lf 8191201122429109239820) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 97317584773257) (lf 3539321) (lf 97317584773257) (lf 97317584773257)) (node (lf 130304812884109) (lf 864785696924631068) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916691) (lf 1062947929088426016) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 8781650062872800903194) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738724379) (lf 107214062059566) (lf 50031738724379) (lf 50031738724379)) (node (lf 466983) (lf 963880282695057448) (lf 466983) (lf 466983)) (node (lf 140202699612375) (lf 129754385449040) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224653501) (lf 9445624768634053771300) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 53330676293661) (lf 1117018065000661092) (lf 53330676293661) (lf 53330676293661)) (node (lf 11658900736126696718364) (lf 8265006135112823734324) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 61029942616135) (lf 846751502105542664) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227913) (lf 1153030364848586822) (lf 3227913) (lf 3227913)))) (node (node (node (lf 92918464454791) (lf 3178833) (lf 92918464454791) (lf 92918464454791)) (node (lf 22542605918217) (lf 1008923973939626070) (lf 22542605918217) (lf 22542605918217)) (node (lf 1859779) (lf 1112492471449255948) (lf 1859779) (lf 1859779)) (node (lf 139654017663150) (lf 8560289126291302236172) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14295670931) (lf 107212988088350) (lf 14295670931) (lf 14295670931)) (node (lf 16040468655) (lf 7084387479601361141788) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553853078) (lf 1112519960850972708) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 991351) (lf 8707655924293503942688) (lf 991351) (lf 991351))) (node (node (lf 33537319477275) (lf 878307492533633076) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023575) (lf 837768498280611892) (lf 2023575) (lf 2023575)) (node (lf 70925010329681) (lf 5682227753418909384712) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358756543) (lf 8560136023695180660784) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88521223381137) (lf 810733704497758236) (lf 88521223381137) (lf 88521223381137)) (node (lf 139100905971869) (lf 8265105220901695832128) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047274597) (lf 1152996279988125704) (lf 7047274597) (lf 7047274597)) (node (lf 3359007) (lf 1153049056546455632) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 1035920282936459304) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 1117010369560117334) (lf 12953575583) (lf 12953575583)) (node (lf 1117020816129425576) (lf 6051252709085342334988) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 147336437276676) (lf 3318163) (lf 147336437276676) (lf 147336437276676)) (node (lf 128104984289445) (lf 963880281621315608) (lf 128104984289445) (lf 128104984289445)) (node (lf 127556839325832) (lf 1112477079225761818) (lf 127556839325832) (lf 127556839325832)) (node (lf 8657903665) (lf 7305649328194964455450) (lf 8657903665) (lf 8657903665))) (node (node (lf 10268893319) (lf 109964250251288) (lf 10268893319) (lf 10268893319)) (node (lf 7084346957107568115856) (lf 9150611967044938924060) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14967070875) (lf 103366106153020) (lf 14967070875) (lf 14967070875)) (node (lf 2056315) (lf 1153009474127659040) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 1026927930309902400) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 136352865026168) (lf 16711622825) (lf 16711622825)) (node (lf 15369789603) (lf 8781343808202534502408) (lf 15369789603) (lf 15369789603)) (node (lf 8658034753) (lf 8781695110963702595632) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 303109) (lf 3440955) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 864790094165835828) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288241712) (lf 806232303356608520) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1126030764565946594) (lf 8781388846397831544844) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 11678122118) (lf 3457393) (lf 11678122118) (lf 11678122118)) (node (lf 163834346553390) (lf 8412426952121298173980) (lf 163834346553390) (lf 163834346553390)) (node (lf 15839371404) (lf 792721503333777440) (lf 15839371404) (lf 15839371404)) (node (lf 2056439) (lf 8707709964190497603610) (lf 2056439) (lf 2056439))) (node (node (lf 10805780631) (lf 1135014319085289502) (lf 10805780631) (lf 10805780631)) (node (lf 11363716799950966136882) (lf 8412526037910170271784) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 52232909938719) (lf 1112511167039520838) (lf 52232909938719) (lf 52232909938719)) (node (lf 8389615725) (lf 8781442902787499622436) (lf 8389615725) (lf 8389615725))) (node (node (lf 14966579355) (lf 136353670520952) (lf 14966579355) (lf 14966579355)) (node (lf 1548349) (lf 9150422825756193669166) (lf 1548349) (lf 1548349)) (node (lf 128108474425509) (lf 8560027915313891016712) (lf 128108474425509) (lf 128108474425509)) (node (lf 1157564758855778496) (lf 8707863105269526151228) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1237127) (lf 3342661) (lf 1237127) (lf 1237127)) (node (lf 6912598055) (lf 1144019868133081152) (lf 6912598055) (lf 6912598055)) (node (lf 106115288670369) (lf 1112518859460280328) (lf 106115288670369) (lf 106115288670369)) (node (lf 9298226494919463764140) (lf 9445579719443640451084) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5570256915) (lf 3391869) (lf 5570256915) (lf 5570256915)) (node (lf 1062952877965025420) (lf 1026915283510263836) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8043744303020015894674) (lf 806241101328810020) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 6493992592248802672672) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404369013426501156891) (lf 13423370412) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564857) (lf 1117002670025932840) (lf 1564857) (lf 1564857)) (node (lf 1144037465621479638) (lf 1062971569863491678) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1153060609606910140) (lf 1071946878650286116) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10625756967207516225564) (lf 1135033563021803622) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103916399665325) (lf 1008916279774150708) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407277777095) (lf 8781496930589865377800) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178765) (lf 9445732873716808532038) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110510650499205) (lf 3342673) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128485) (lf 1117015862554853472) (lf 57727649128485) (lf 57727649128485)) (node (lf 21744091140) (lf 98415686582284) (lf 21744091140) (lf 21744091140)) (node (lf 8657952877) (lf 8707908114877520871436) (lf 8657952877) (lf 8657952877))) (node (node (lf 12147957893) (lf 107214464483380) (lf 12147957893) (lf 12147957893)) (node (lf 1450033) (lf 8412553052910864777244) (lf 1450033) (lf 1450033)) (node (lf 8120885273) (lf 891811144321777712) (lf 8120885273) (lf 8120885273)) (node (lf 2040055) (lf 846764696245076000) (lf 2040055) (lf 2040055))) (node (node (lf 4093878299) (lf 1008913530995081268) (lf 4093878299) (lf 4093878299)) (node (lf 3825639465) (lf 1135006073687605300) (lf 3825639465) (lf 3825639465)) (node (lf 794657) (lf 6936606350433440595976) (lf 794657) (lf 794657)) (node (lf 9445881521099734106334) (lf 891809488611885104) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123705863938193) (lf 116558702706716) (lf 123705863938193) (lf 123705863938193)) (node (lf 9298023808194401697948) (lf 9298276011418640646208) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7047274537) (lf 8707908112678497615880) (lf 7047274537) (lf 7047274537)) (node (lf 3277089) (lf 8707908159957497610334) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 1335431) (lf 1335431)) (node (lf 10773132748219717271556) (lf 13423181968) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114325179) (lf 9298194964217533874272) (lf 17114325179) (lf 17114325179)) (node (lf 1117020815994978472) (lf 720652911562194956) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 112711552966797) (lf 3457381) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716705222793) (lf 963886878691082264) (lf 101716705222793) (lf 101716705222793)) (node (lf 745551) (lf 891811142845382682) (lf 745551) (lf 745551)) (node (lf 13577380159482921549872) (lf 8781388854094412939290) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 10671546503) (lf 1026927927625547800) (lf 10671546503) (lf 10671546503)) (node (lf 864788446912512144) (lf 109962706796574) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8389402653) (lf 1112511166368432188) (lf 8389402653) (lf 8389402653)) (node (lf 8523833403) (lf 8707908125872637149216) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960982613777399830) (lf 1144021520621748288) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228358203) (lf 126458065682534) (lf 4228358203) (lf 4228358203)) (node (lf 8634112179769926238370) (lf 6936696422425988169736) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002337) (lf 891816085681651772) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1155205) (lf 3309885) (lf 1155205) (lf 1155205)) (node (lf 125906229502117) (lf 1135006071808557108) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421873) (lf 1112485874110955528) (lf 106115691421873) (lf 106115691421873)) (node (lf 8389501029) (lf 792710505600253964) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715085) (lf 3473779) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 7084306414808068325404) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 891800695136108576) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 8560181047596826542106) (lf 2056419) (lf 2056419))) (node (node (lf 12416458905) (lf 878307491728326696) (lf 12416458905) (lf 12416458905)) (node (lf 12416622757) (lf 900822191330246696) (lf 12416622757) (lf 12416622757)) (node (lf 105785658228184424664186958) (lf 1112518863621029958) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389566573) (lf 8560136017098110894116) (lf 8389566573) (lf 8389566573))) (node (node (lf 8191210140627843104918) (lf 1035945575126450262) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504349) (lf 1008916279371497518) (lf 33539064504349) (lf 33539064504349)) (node (lf 134705812644005) (lf 7305703361494888349704) (lf 134705812644005) (lf 134705812644005)) (node (lf 3252619) (lf 9445777904215524180028) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 13356032135) (lf 13356032135)) (node (lf 15503532199) (lf 126457260146790) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 1112473779751305228) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8523735147) (lf 8707754992490189996044) (lf 8523735147) (lf 8523735147))) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 1144008873822109724) (lf 3288719399) (lf 3288719399)) (node (lf 6376054855) (lf 1112497970618089508) (lf 6376054855) (lf 6376054855)) (node (lf 16712114389) (lf 8707601881097975398432) (lf 16712114389) (lf 16712114389))) (node (node (lf 120407194837147) (lf 136352529481848) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564851) (lf 1117009267095699496) (lf 1564851) (lf 1564851)) (node (lf 1144036915530088606) (lf 1112518865902731368) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 115457138711704186634747998) (lf 8781650068370359042084) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 106113677910173) (lf 1144052856904466556) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557138605) (lf 8265006138411358617658) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407143526567) (lf 8560181037701221892104) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293453) (lf 8781713137456840015942) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110512261177481) (lf 3227993) (lf 110512261177481) (lf 110512261177481)) (node (lf 89464347826477860678582308) (lf 1117018061578109028) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1468229558850871302) (lf 1112511163147206668) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7449944145) (lf 9445795892225754628108) (lf 7449944145) (lf 7449944145))) (node (node (lf 810733705035399300) (lf 14228676752) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 4362477609) (lf 9150449837458353291292) (lf 4362477609) (lf 4362477609)) (node (lf 189124053827608) (lf 999897535378866224) (lf 189124053827608) (lf 189124053827608)) (node (lf 2039929) (lf 8781496943784004911136) (lf 2039929) (lf 2039929))) (node (node (lf 4093878285) (lf 1144021519816441908) (lf 4093878285) (lf 4093878285)) (node (lf 4362543129) (lf 1008908582655885370) (lf 4362543129) (lf 4362543129)) (node (lf 8657838161) (lf 8559919828922833928200) (lf 8657838161) (lf 8657838161)) (node (lf 9408965512754617893054) (lf 8781541988576371720240) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123708011454617) (lf 1035913685866692636) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 125358554284132) (lf 4362592315) (lf 4362592315)) (node (lf 8121032745) (lf 9445795890026731372552) (lf 8121032745) (lf 8121032745)) (node (lf 3309861) (lf 9445795942803289505896) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3457321) (lf 155653) (lf 155653)) (node (lf 8265006124671624773776) (lf 1008893187614048286) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4228341791) (lf 1135030264822464608) (lf 4228341791) (lf 4228341791)) (node (lf 136904835915945) (lf 7305604284502109274124) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454317793297612932) (lf 3277149) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 774706007527112728) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575462789314) (lf 1071933684510515212) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8657936489) (lf 7305631313796454940698) (lf 8657936489) (lf 8657936489))) (node (node (lf 954862087519273092) (lf 136352529252472) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 106114751783081) (lf 1117002669220626460) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376087635) (lf 1112518862144634928) (lf 6376087635) (lf 6376087635)) (node (lf 136905641238713) (lf 8707755003485306273824) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12684861595) (lf 1035935129162006586) (lf 12684861595) (lf 12684861595)) (node (lf 12416622761) (lf 1116998272247857216) (lf 12416622761) (lf 12416622761)) (node (lf 15101313184) (lf 6051225685288554807304) (lf 15101313184) (lf 15101313184)) (node (lf 8658083937) (lf 1071953475720052784) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 873787397950718084) (lf 3359031) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 136350985748600) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738356162593) (lf 98417029079072) (lf 35738356162593) (lf 35738356162593)) (node (lf 876643) (lf 9445453618654073847820) (lf 876643) (lf 876643))) (node (node (lf 918828892453707908) (lf 3244397) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8560118009301034123428) (lf 6198817663272125448220) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794253) (lf 1062947928685772826) (lf 1794253) (lf 1794253)) (node (lf 1007715) (lf 8560081968405024210970) (lf 1007715) (lf 1007715))) (node (node (lf 18143619768329) (lf 109964250284060) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482931) (lf 837764099965665320) (lf 1482931) (lf 1482931)) (node (lf 191323345518620) (lf 1071960077420576828) (lf 191323345518620) (lf 191323345518620)) (node (lf 17114816747) (lf 9445804910420125663264) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606352326807) (lf 126457260564582) (lf 122606352326807) (lf 122606352326807)) (node (lf 138001528627387) (lf 1117015864433901664) (lf 138001528627387) (lf 138001528627387)) (node (lf 59930430971941) (lf 8781370829800298774536) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224751841) (lf 9445624781828193304636) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 1116994971833925690) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744801) (lf 74772159815688) (lf 141300197744801) (lf 141300197744801)) (node (lf 139104127590573) (lf 9445525676248111906828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88520417976457) (lf 3424633) (lf 88520417976457) (lf 88520417976457)) (node (lf 103915460010125) (lf 783720903631814684) (lf 103915460010125) (lf 103915460010125)) (node (lf 1522266157846519826) (lf 135800424103968) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1728691) (lf 1071941381092147226) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 1116999921246863400) (lf 32437673631771) (lf 32437673631771)) (node (lf 16443154597) (lf 8412580081105698816040) (lf 16443154597) (lf 16443154597)) (node (lf 140202833862871) (lf 135804584968272) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180221) (lf 8191246171619522560036) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 35736342749209) (lf 1135030264486920288) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311901) (lf 7084387492795500675124) (lf 68723839311901) (lf 68723839311901)) (node (lf 1099008066820260004) (lf 8781442887394336833544) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3383707) (lf 1044943972181082182) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188972293469052934) (lf 3260747) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 15503515783) (lf 126458065453158) (lf 15503515783) (lf 15503515783)) (node (lf 9445602263833815416992) (lf 806241099718197260) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140203773452463) (lf 1062926485121794060) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295441555) (lf 3539327) (lf 14295441555) (lf 14295441555)) (node (lf 131403519221927) (lf 8264952078723155656732) (lf 131403519221927) (lf 131403519221927)) (node (lf 1108007568553951430) (lf 1062947929356861476) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547861) (lf 792721500716531744) (lf 16443547861) (lf 16443547861))) (node (node (lf 981886983952621714) (lf 1116999921649516590) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023615) (lf 9298185926231953539112) (lf 2023615) (lf 2023615)) (node (lf 6510338081) (lf 1112519965682810988) (lf 6510338081) (lf 6510338081)) (node (lf 141304358985951) (lf 7305757426680649449520) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 106113677910161) (lf 1026904287588679704) (lf 106113677910161) (lf 106113677910161)) (node (lf 139101174472861) (lf 9298167921729048674362) (lf 139101174472861) (lf 139101174472861)) (node (lf 9076870068535266164902) (lf 1044909887320621064) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277083) (lf 1153043558988234832) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286739) (lf 3260715) (lf 286739) (lf 286739)) (node (lf 303139) (lf 109962438246440) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 1135032463845720164) (lf 8523341855) (lf 8523341855)) (node (lf 128108474212521) (lf 8707556834106585333772) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 147336437276676) (lf 3211615) (lf 147336437276676) (lf 147336437276676)) (node (lf 128104447402121) (lf 8264952076524132401176) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 1153019920293822476) (lf 128106595147913) (lf 128106595147913)) (node (lf 8657936433) (lf 8781370839695903424538) (lf 8657936433) (lf 8657936433))) (node (node (lf 5838725143) (lf 107213927677976) (lf 5838725143) (lf 5838725143)) (node (lf 97318390276241) (lf 9150593952646429409308) (lf 97318390276241) (lf 97318390276241)) (node (lf 8255135771) (lf 1153057306105086000) (lf 8255135771) (lf 8255135771)) (node (lf 1153058410315284664) (lf 1044923081460154400) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914654638221) (lf 116561320345664) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526425) (lf 123158725492832) (lf 12953526425) (lf 12953526425)) (node (lf 6913040483) (lf 693629114774667272) (lf 6913040483) (lf 6913040483)) (node (lf 8658067553) (lf 8781650074967428808752) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 73733) (lf 3522871) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 963865987433283630) (lf 125906229436579) (lf 125906229436579)) (node (lf 35737953509409) (lf 630578722608611336) (lf 35737953509409) (lf 35737953509409)) (node (lf 16846266603) (lf 8191093036038052151308) (lf 16846266603) (lf 16846266603))) (node (node (lf 11745353863) (lf 3285391) (lf 11745353863) (lf 11745353863)) (node (lf 8560118009301034107016) (lf 900806797361922076) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1925339) (lf 806234503990509600) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 846761397710192666) (lf 2007267) (lf 2007267))) (node (node (lf 2214797321) (lf 878300893987373086) (lf 2214797321) (lf 2214797321)) (node (lf 1482805) (lf 6862999535715749363752) (lf 1482805) (lf 1482805)) (node (lf 53332689936415) (lf 108863664291910) (lf 53332689936415) (lf 53332689936415)) (node (lf 16846119099) (lf 8191147092427720228900) (lf 16846119099) (lf 16846119099))) (node (node (lf 10671579287) (lf 117661972848726) (lf 10671579287) (lf 10671579287)) (node (lf 9224227824150620029082) (lf 6862999539014284247086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 7305649318299359805448) (lf 7852564517) (lf 7852564517)) (node (lf 1157564759124410592) (lf 1071960072789819452) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 1026926277821235264) (lf 1368103) (lf 1368103)) (node (lf 106115557105825) (lf 1044933528968298504) (lf 106115557105825) (lf 106115557105825)) (node (lf 1135037413930598572) (lf 8560136003903971360780) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 792721505079361672) (lf 3187075) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 846773498580074636) (lf 109962706780188) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698602707) (lf 1112518861070893088) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 8707908122574102265882) (lf 8121131109) (lf 8121131109))) (node (node (lf 32437673615379) (lf 107214464712756) (lf 32437673615379) (lf 32437673615379)) (node (lf 516135) (lf 1008916278968844328) (lf 516135) (lf 516135)) (node (lf 122610245099679) (lf 135805524607056) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664527037) (lf 999889283538616356) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 53330676293657) (lf 1135032463510175844) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187765) (lf 8412580087702768582708) (lf 106115557187765) (lf 106115557187765)) (node (lf 108203214782563847118798886) (lf 8191201120230085984264) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260681) (lf 8560289158177139441734) (lf 3260681) (lf 3260681)))) (node (node (node (lf 110510650499207) (lf 3211601) (lf 110510650499207) (lf 110510650499207)) (node (lf 26940786663433) (lf 1026938372449140822) (lf 26940786663433) (lf 26940786663433)) (node (lf 2654308) (lf 891811141905858572) (lf 2654308) (lf 2654308)) (node (lf 139654017630382) (lf 8707863078881247084556) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10537345157) (lf 107213659177000) (lf 10537345157) (lf 10537345157)) (node (lf 16040452263) (lf 900822190524940316) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 1153019921904435236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040503) (lf 8781442900588476366880) (lf 1040503) (lf 1040503))) (node (node (lf 2214830107) (lf 109964250480692) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361316282518) (lf 864790096044884020) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332689952801) (lf 5903588682303826657288) (lf 53332689952801) (lf 53332689952801)) (node (lf 140204578824415) (lf 8707709976285125509168) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 106113677893785) (lf 837755302262030364) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905906333) (lf 9150593972437638709312) (lf 139100905906333) (lf 139100905906333)) (node (lf 66527500755045) (lf 8560289124092278980616) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490079) (lf 1071986461069115472) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 1335429) (lf 1335429)) (node (lf 1017911383462019235) (lf 98967590404148) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114341567) (lf 1035951073825439840) (lf 17114341567) (lf 17114341567)) (node (lf 1049465172316979368) (lf 6493974566855176880140) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 86321394720901) (lf 3514795) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716168319113) (lf 1008916277895102488) (lf 101716168319113) (lf 101716168319113)) (node (lf 127556839325832) (lf 806241100657721370) (lf 127556839325832) (lf 127556839325832)) (node (lf 7047094321) (lf 738675006653104154) (lf 7047094321) (lf 7047094321))) (node (node (lf 14429659287) (lf 116561320017944) (lf 14429659287) (lf 14429659287)) (node (lf 864788446912544936) (lf 9298275991627431346204) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569883) (lf 103362079621180) (lf 14698569883) (lf 14698569883)) (node (lf 8523849851) (lf 8707863089876363362336) (lf 8523849851) (lf 8523849851))) (node (node (lf 52229017165851) (lf 1035935129564659776) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622809) (lf 139651399909502) (lf 16711622809) (lf 16711622809)) (node (lf 15772475619) (lf 9445426594857286320136) (lf 15772475619) (lf 15772475619)) (node (lf 70926620958785) (lf 9445777897618454413360) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 9463472261) (lf 9463472261)) (node (lf 125906229469349) (lf 109963243552820) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241696) (lf 1112477078017802248) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941613) (lf 9445471633052583362572) (lf 1941613) (lf 1941613))) (node (node (lf 11678236816) (lf 3482023) (lf 11678236816) (lf 11678236816)) (node (lf 163834346553378) (lf 9371657643955939688476) (lf 163834346553378) (lf 163834346553378)) (node (lf 5436465223) (lf 1112492472791433248) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 8781496940485470027802) (lf 2023651) (lf 2023651))) (node (node (lf 10268893321) (lf 1144021518340046878) (lf 10268893321) (lf 10268893321)) (node (lf 11363716797751741530148) (lf 9150395800859894513704) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232641437727) (lf 1044943977214443590) (lf 52232641437727) (lf 52232641437727)) (node (lf 8658067565) (lf 7305757420083579682852) (lf 8658067565) (lf 8658067565))) (node (node (lf 122608365592731) (lf 138552693776508) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738222026805) (lf 9297996778346138517550) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307497681061) (lf 8707601867903835865096) (lf 130307497681061) (lf 130307497681061)) (node (lf 1157563659344150720) (lf 8781650081564498575420) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1368199) (lf 3162439) (lf 1368199) (lf 1368199)) (node (lf 11342766243) (lf 14228717712) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695665) (lf 1071955126732570632) (lf 141300197695665) (lf 141300197695665)) (node (lf 1135037413527748780) (lf 891789697402585100) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1237139) (lf 3416479) (lf 1237139) (lf 1237139)) (node (lf 1062952877763625100) (lf 1035922482765021212) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16376307922) (lf 1112485875990003748) (lf 16376307922) (lf 16376307922)) (node (lf 7852564533) (lf 7305649331493499338784) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404369013426366930962) (lf 123158389948512) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1515687) (lf 1135017068535447592) (lf 1515687) (lf 1515687)) (node (lf 1008928926708973726) (lf 1112518865231642718) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 1139548161054703804) (lf 1153011673150914596) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10625756967207516225560) (lf 1144040762276560998) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100906021045) (lf 1135017069340753972) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407277777063) (lf 9445579717244617195528) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195149) (lf 8707908146763358076998) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110512261111941) (lf 3162451) (lf 110512261111941) (lf 110512261111941)) (node (lf 31338833158153) (lf 1135030261064368224) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 76973800554508) (lf 1630279) (lf 1630279)) (node (lf 7449976913) (lf 8781695091172493295628) (lf 7449976913) (lf 7449976913))) (node (node (lf 14295441541) (lf 107214867136570) (lf 14295441541) (lf 14295441541)) (node (lf 35737416622121) (lf 9297996768450533867548) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967193) (lf 1112497971423395888) (lf 8120967193) (lf 8120967193)) (node (lf 2089207) (lf 8191201133424225517600) (lf 2089207) (lf 2089207))) (node (node (lf 33537319477261) (lf 1035935128759353396) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825639449) (lf 864793394579767354) (lf 3825639449) (lf 3825639449)) (node (lf 8657838161) (lf 7305541231908302716936) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099734106302) (lf 8191246178216592326704) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 123708011454621) (lf 963856091828633628) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 9372062987713613070400) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8121032805) (lf 8781695088973470040072) (lf 8121032805) (lf 8121032805)) (node (lf 3326241) (lf 8781695136252470034526) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 1597575) (lf 1597575)) (node (lf 10773348921001831055364) (lf 14228488336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12819226783) (lf 9298276029010826690656) (lf 12819226783) (lf 12819226783)) (node (lf 1925227) (lf 8191075021639542636556) (lf 1925227) (lf 1925227))) (node (node (lf 774704907479523460) (lf 3359079) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 128105521225897) (lf 1008922874964869144) (lf 128105521225897) (lf 128105521225897)) (node (lf 876623) (lf 98416626106394) (lf 876623) (lf 876623)) (node (lf 13577299093589848621104) (lf 6936768489915630878746) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 14429708439) (lf 1035935126880305176) (lf 14429708439) (lf 14429708439)) (node (lf 864788446778294416) (lf 1135001674701570078) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 191323345518682) (lf 1044938479656304700) (lf 191323345518682) (lf 191323345518682)) (node (lf 17114833147) (lf 8781695102167609573408) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615255) (lf 14228717763) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094124059) (lf 136353670332536) (lf 4094124059) (lf 4094124059)) (node (lf 1876069) (lf 7305631303900850290696) (lf 1876069) (lf 1876069)) (node (lf 141304359002305) (lf 8191246184813662093372) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 864793392700719162) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691421857) (lf 846775145363636232) (lf 106115691421857) (lf 106115691421857)) (node (lf 1639378441399517284) (lf 8191147079233580695564) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11879456909) (lf 3539315) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577765) (lf 900812294920142876) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 1112497970349654048) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 8707755000186771390490) (lf 2056403) (lf 2056403))) (node (node (lf 12416393353) (lf 109964250382376) (lf 12416393353) (lf 12416393353)) (node (lf 134702591025317) (lf 8412553059507934543912) (lf 134702591025317) (lf 134702591025317)) (node (lf 105784551419033653416149022) (lf 1071965574978715718) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389500989) (lf 8707709969688055742500) (lf 8389500989) (lf 8389500989))) (node (node (lf 1318945) (lf 1117010368419266646) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 8412724199592309817390) (lf 68723570860085) (lf 68723570860085)) (node (lf 134706081079461) (lf 792708306576998408) (lf 134706081079461) (lf 134706081079461)) (node (lf 3318163) (lf 8781713131959281877052) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 11745419427) (lf 136352864796792) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545776) (lf 806232303625043980) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8523735143) (lf 8781541968785162420236) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (node (lf 4228259887) (lf 8264925057125391384604) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631495) (lf 98417297195044) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 8781388857392947822624) (lf 16712114357) (lf 16712114357))) (node (node (lf 837756402579759250) (lf 138551552737404) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466535) (lf 9150593959243499175976) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 1112519965414375528) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747966) (lf 8707908128071660404772) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123705863954589) (lf 702645114417414168) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138589) (lf 8412580091001303466042) (lf 106115557138589) (lf 106115557138589)) (node (lf 131407143297191) (lf 8707754990291166740488) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326221) (lf 9445795924111591833670) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110512261243017) (lf 3277145) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347790445215167578120) (lf 1144050654458658936) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1468229559387742214) (lf 1044933529236733964) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449944113) (lf 9445804899425009385484) (lf 7449944113) (lf 7449944113))) (node (node (lf 954848893111255172) (lf 117660831580246) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1369129474381430824) (lf 9298023790048298139676) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1794139) (lf 1112511165563125808) (lf 1794139) (lf 1794139)) (node (lf 8658034793) (lf 9445579730438756728864) (lf 8658034793) (lf 8658034793))) (node (node (lf 10805813403) (lf 878307492936286266) (lf 10805813403) (lf 10805813403)) (node (lf 8120705081) (lf 1135009372222488634) (lf 8120705081) (lf 8120705081)) (node (lf 6510223393) (lf 8707493781512778776584) (lf 6510223393) (lf 6510223393)) (node (lf 2105473) (lf 9445624775231123537968) (lf 2105473) (lf 2105473))) (node (node (lf 123708011454609) (lf 1116978479159509020) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592303) (lf 138552693817468) (lf 4362592303) (lf 4362592303)) (node (lf 136904835916005) (lf 5903651734897633214476) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326245) (lf 9445804950002544263272) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 286725) (lf 286725)) (node (lf 8265006124671624741008) (lf 1144001176435408926) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8523341883) (lf 1144037464077221984) (lf 8523341883) (lf 8523341883)) (node (lf 128108608430249) (lf 693631313797922828) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379454317793767399558) (lf 3293533) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447402149) (lf 1008900884732313624) (lf 128104447402149) (lf 128104447402149)) (node (lf 963880284776317062) (lf 1071955127001006092) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315726417) (lf 720660608143589402) (lf 7315726417) (lf 7315726417))) (node (node (lf 1237015) (lf 138551552508028) (lf 1237015) (lf 1237015)) (node (lf 97318524493969) (lf 1135017067730141212) (lf 97318524493969) (lf 97318524493969)) (node (lf 8255168603) (lf 1071955129416925232) (lf 8255168603) (lf 8255168603)) (node (lf 141303956185273) (lf 8781541979780278698016) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914386186381) (lf 1116999922454822970) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622745) (lf 1135012670757371968) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668512) (lf 6493947543058389352456) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658083905) (lf 1153018270220681264) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1089541) (lf 3408183) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 138550009004156) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738221944865) (lf 129754385539180) (lf 35738221944865) (lf 35738221944865)) (node (lf 1007723) (lf 6493992581253686394892) (lf 1007723) (lf 1007723))) (node (node (lf 10671497351) (lf 3260781) (lf 10671497351) (lf 10671497351)) (node (lf 8560081976655523119240) (lf 774706007795548188) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1925325) (lf 1112518860668239898) (lf 1925325) (lf 1925325)) (node (lf 111830139851395718072385586) (lf 8707655920994969059354) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 1008913529384468508) (lf 2214797335) (lf 2214797335)) (node (lf 1532083) (lf 109962706878504) (lf 1532083) (lf 1532083)) (node (lf 1826911) (lf 1112519962461585468) (lf 1826911) (lf 1826911)) (node (lf 17114816731) (lf 6936768495413189017636) (lf 17114816731) (lf 17114816731))) (node (node (lf 12819112095) (lf 136352865214584) (lf 12819112095) (lf 12819112095)) (node (lf 138001528610971) (lf 1135030262943416416) (lf 138001528610971) (lf 138001528610971)) (node (lf 7047258149) (lf 9445453616455050592264) (lf 7047258149) (lf 7047258149)) (node (lf 141304224751809) (lf 999902477678149692) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 8412526037914533249156) (lf 1135009370343440442) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171377) (lf 98415418146824) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307497500845) (lf 7305757406889440149516) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 97316510998665) (lf 3449251) (lf 97316510998665) (lf 97316510998665)) (node (lf 130304812884133) (lf 810742501396086812) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 1044933530578911264) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 1153006175592775706) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 32437539397651) (lf 1135014319756378152) (lf 32437539397651) (lf 32437539397651)) (node (lf 9002857885867424759972) (lf 9298023796645367906344) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025162911) (lf 127555362160720) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719085) (lf 8560181053094384680996) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 53328528793625) (lf 1144037463741677664) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570810909) (lf 900822192135553076) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008067021611172) (lf 9445525674049088651272) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178761) (lf 1062958370958999622) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188972293469052932) (lf 3293515) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8486285992611741450374) (lf 138552693358716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 1112485874379390988) (lf 1630403) (lf 1630403)) (node (lf 139654017663206) (lf 1071933684510752780) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12147990675) (lf 107212585435160) (lf 12147990675) (lf 12147990675)) (node (lf 12819243183) (lf 9150395794262824747036) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951382) (lf 1112518861339328548) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 8191147090228696973344) (lf 16443547829) (lf 16443547829))) (node (node (lf 1286173) (lf 1135014320159031342) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 9150620980841263448104) (lf 1368215) (lf 1368215)) (node (lf 6510338129) (lf 1153057310131617900) (lf 6510338129) (lf 6510338129)) (node (lf 141304358887647) (lf 846773492338098224) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123705863954577) (lf 756690508969213980) (lf 123705863954577) (lf 123705863954577)) (node (lf 103915996946589) (lf 1008916280579457088) (lf 103915996946589) (lf 103915996946589)) (node (lf 9076870067985174806694) (lf 1062924286098538504) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293467) (lf 1062977062656868432) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1161947396767268868) (lf 3309867) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 319523) (lf 1008898685172187176) (lf 319523) (lf 319523)) (node (lf 12953575611) (lf 1117019164847833190) (lf 12953575611) (lf 12953575611)) (node (lf 136904835670185) (lf 8781343810401557757964) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 17985282052) (lf 3244383) (lf 17985282052) (lf 17985282052)) (node (lf 101716705222821) (lf 900822190256504856) (lf 101716705222821) (lf 101716705222821)) (node (lf 15570903238) (lf 1153057303689166860) (lf 15570903238) (lf 15570903238)) (node (lf 7315529777) (lf 6493992588950267789338) (lf 7315529777) (lf 7315529777))) (node (node (lf 10268893331) (lf 878300893584719896) (lf 10268893331) (lf 10268893331)) (node (lf 106114751766673) (lf 9298167905236374257692) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967070931) (lf 891816092325429308) (lf 14967070931) (lf 14967070931)) (node (lf 1121531563521933496) (lf 1062937480238071840) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12684861581) (lf 963877535526600768) (lf 12684861581) (lf 12684861581)) (node (lf 16711688377) (lf 125357748748388) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 8559982879317617229832) (lf 7181475939) (lf 7181475939)) (node (lf 8658067521) (lf 9445732861622180626480) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 2483134469) (lf 2483134469)) (node (lf 99517413531813) (lf 1144009972528431150) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862469153) (lf 806229004821676040) (lf 70922862469153) (lf 70922862469153)) (node (lf 16040943843) (lf 8560027917512914272268) (lf 16040943843) (lf 16040943843))) (node (node (lf 95668115996806) (lf 3375473) (lf 95668115996806) (lf 95668115996806)) (node (lf 163831125229602) (lf 7895918118056491204636) (lf 163831125229602) (lf 163831125229602)) (node (lf 128657491853506) (lf 792721498770374688) (lf 128657491853506) (lf 128657491853506)) (node (lf 2007251) (lf 8191201130125690634266) (lf 2007251) (lf 2007251))) (node (node (lf 3825475609) (lf 109964250300446) (lf 3825475609) (lf 3825475609)) (node (lf 33538930286629) (lf 7084360464600666636328) (lf 33538930286629) (lf 33538930286629)) (node (lf 69825498701855) (lf 135802974240838) (lf 69825498701855) (lf 69825498701855)) (node (lf 9372081034554964132026) (lf 8560081973902582349860) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218076311) (lf 123159530987616) (lf 122606218076311) (lf 122606218076311)) (node (lf 1126003273486450842) (lf 9150395804158429397038) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 107598678076773038304280612) (lf 738665111048454152) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1157564759124410560) (lf 1153024867290447932) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 11208302727) (lf 11208302727)) (node (lf 3154452519) (lf 1116998270368809024) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 1112516660436992008) (lf 141300197728433) (lf 141300197728433)) (node (lf 1067481769849749676) (lf 8707709956493916209164) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 1062952877965025444) (lf 116559776546844) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14430134419) (lf 1071955128343183392) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 9445777885523826507802) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404224882845128286226) (lf 107214867365946) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93696104730989123072213014) (lf 1026930677478359080) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699612319) (lf 130853897093200) (lf 140202699612319) (lf 140202699612319)) (node (lf 1153060609606975724) (lf 1044925280483409956) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10625756950164884652056) (lf 1144039662764933220) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557187757) (lf 9298023803242437673012) (lf 106115557187757) (lf 106115557187757)) (node (lf 108203214782563847118569510) (lf 8560136001704948105224) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293449) (lf 8707863110767084290118) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001325703) (lf 3244369) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112241161) (lf 1144031962760986710) (lf 57727112241161) (lf 57727112241161)) (node (lf 2654212) (lf 1112497969007476748) (lf 2654212) (lf 2654212)) (node (lf 1144045712696983726) (lf 8781650055176219508748) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12147990681) (lf 13087637648) (lf 12147990681) (lf 12147990681)) (node (lf 16040583343) (lf 954865386053386268) (lf 16040583343) (lf 16040583343)) (node (lf 8120967255) (lf 846775148047990832) (lf 8120967255) (lf 8120967255)) (node (lf 974951) (lf 9445525687243228184608) (lf 974951) (lf 974951))) (node (node (lf 33537051025421) (lf 116561320247348) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515577) (lf 109963243782196) (lf 1515577) (lf 1515577)) (node (lf 794705) (lf 6051162634893771505672) (lf 794705) (lf 794705)) (node (lf 140204578824383) (lf 8781496952580097933360) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123705863938201) (lf 864776900026302492) (lf 123705863938201) (lf 123705863938201)) (node (lf 7084401006900703232156) (lf 9298167925027583557696) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 57731273498665) (lf 8707863076682223829000) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178785) (lf 1153051255569743952) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 102266125287482) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 1117015867118256224) (lf 12819325103) (lf 12819325103)) (node (lf 9150634525732254580904) (lf 6936696424625011425292) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95117487743109) (lf 3375461) (lf 95117487743109) (lf 95117487743109)) (node (lf 128105521160357) (lf 1026930676404617240) (lf 128105521160357) (lf 128105521160357)) (node (lf 127556839325832) (lf 846775146571595802) (lf 127556839325832) (lf 127556839325832)) (node (lf 8657707057) (lf 8560027925209495666714) (lf 8657707057) (lf 8657707057))) (node (node (lf 10671546515) (lf 963877532842246168) (lf 10671546515) (lf 10671546515)) (node (lf 797232803100295312) (lf 837764099294576670) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16846119067) (lf 135802303152188) (lf 16846119067) (lf 16846119067)) (node (lf 8389615723) (lf 8781650066171335786528) (lf 8389615723) (lf 8389615723))) (node (node (lf 10551816850933027127318) (lf 1116999922857476160) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 9150449853405299277976) (lf 123159530799200) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504007331) (lf 6051252706886319079432) (lf 15504007331) (lf 15504007331)) (node (lf 8657838145) (lf 8781713125362212110384) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1122437) (lf 3178813) (lf 1122437) (lf 1122437)) (node (lf 125905424130181) (lf 116560313319476) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288176160) (lf 806234502379896840) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8389501035) (lf 6936768482219049484300) (lf 8389501035) (lf 8389501035))) (node (node (lf 11678236806) (lf 3539313) (lf 11678236806) (lf 11678236806)) (node (lf 1342130966965370914) (lf 774711505353768988) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6376005711) (lf 891800691847618592) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 9445579727140221845530) (lf 2023635) (lf 2023635))) (node (node (lf 88520954929289) (lf 107213927809064) (lf 88520954929289) (lf 88520954929289)) (node (lf 103916265447589) (lf 9297969753449839362088) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364418591) (lf 1112516664597741638) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492541) (lf 846766895268331556) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14966579351) (lf 1008923977362178134) (lf 14966579351) (lf 14966579351)) (node (lf 35738222026781) (lf 8265006131814288850990) (lf 35738222026781) (lf 35738222026781)) (node (lf 134706081112293) (lf 8781388844198808289288) (lf 134706081112293) (lf 134706081112293)) (node (lf 3162371) (lf 9445732868219250393148) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1630343) (lf 3211591) (lf 1630343) (lf 1630343)) (node (lf 11745435815) (lf 123158725263456) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695649) (lf 1153019920025387016) (lf 141300197695649) (lf 141300197695649)) (node (lf 1957999) (lf 8191246158425383026700) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 3539325) (lf 1269907) (lf 1269907)) (node (lf 8707709976289488437388) (lf 1116987276057837596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 846775147242684452) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 738678305187987488) (lf 16980582645) (lf 16980582645))) (node (node (lf 87421711769747) (lf 125357413204068) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515671) (lf 963886879764824104) (lf 1515671) (lf 1515671)) (node (lf 1144037465621479582) (lf 1071978769118249054) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 1153060609204256956) (lf 8560289139485441769508) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10625756967207516209176) (lf 1135043458626453624) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 103916399599773) (lf 9150593965840568942644) (lf 103916399599773) (lf 103916399599773)) (node (lf 128108608413863) (lf 891787498379329544) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244301) (lf 8781695123058330501190) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92919001391241) (lf 3178841) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112224777) (lf 1144037460319125600) (lf 57727112224777) (lf 57727112224777)) (node (lf 1468229559387799623) (lf 135799081926668) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7449976881) (lf 9445777877827245113356) (lf 7449976881) (lf 7449976881))) (node (node (lf 14295670937) (lf 107215269789760) (lf 14295670937) (lf 14295670937)) (node (lf 3288719401) (lf 900825489059872796) (lf 3288719401) (lf 3288719401)) (node (lf 189124053827670) (lf 98418102501424) (lf 189124053827670) (lf 189124053827670)) (node (lf 2023655) (lf 8560136014899087638560) (lf 2023655) (lf 2023655))) (node (node (lf 2214830093) (lf 1116999922052169780) (lf 2214830093) (lf 2214830093)) (node (lf 8120639541) (lf 109963646435386) (lf 8120639541) (lf 8120639541)) (node (lf 6510223393) (lf 630578719991365640) (lf 6510223393) (lf 6510223393)) (node (lf 9445881521099733975230) (lf 8560181059691454447664) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 106113677861009) (lf 1008892088102420508) (lf 106113677861009) (lf 106113677861009)) (node (lf 9298010295745849426076) (lf 9372081002112122585152) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7047258153) (lf 9445777875628221857800) (lf 7047258153) (lf 7047258153)) (node (lf 3195173) (lf 8781713150650979549278) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 117659288076374) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325167) (lf 9372063005305799114848) (lf 17114325167) (lf 17114325167)) (node (lf 7449976939) (lf 8560009903114404757516) (lf 7449976939) (lf 7449976939))) (node (node (lf 918820095555379332) (lf 3424615) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128104984289417) (lf 1117009266021957656) (lf 128104984289417) (lf 128104984289417)) (node (lf 876635) (lf 135800021450778) (lf 876635) (lf 876635)) (node (lf 13577380159482652917808) (lf 7305703371390492999706) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 14429642887) (lf 1116999920173121560) (lf 14429642887) (lf 14429642887)) (node (lf 1466419) (lf 1144008873956327454) (lf 1466419) (lf 1466419)) (node (lf 191321466421276) (lf 1112516663926652988) (lf 191321466421276) (lf 191321466421276)) (node (lf 16980599019) (lf 9445777888822361391136) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805829787) (lf 117661167542358) (lf 10805829787) (lf 10805829787)) (node (lf 4228341787) (lf 138552693588092) (lf 4228341787) (lf 4228341787)) (node (lf 7315693667) (lf 720650712538939400) (lf 7315693667) (lf 7315693667)) (node (lf 141304358969569) (lf 8560181066288524214332) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1351813) (lf 3375425) (lf 1351813) (lf 1351813)) (node (lf 125906229436549) (lf 109963646206010) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744829) (lf 1112492471180820488) (lf 141300197744829) (lf 141300197744829)) (node (lf 139104127639781) (lf 8560081960708442816524) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10805715081) (lf 3252619) (lf 10805715081) (lf 10805715081)) (node (lf 103915728511117) (lf 8264898035527627112476) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 87966299349024) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 999883785980477466) (lf 2056371) (lf 2056371))) (node (node (lf 101715631349897) (lf 963877533915988008) (lf 101715631349897) (lf 101715631349897)) (node (lf 16443187381) (lf 9150422822457658785832) (lf 16443187381) (lf 16443187381)) (node (lf 105785658228184424664121374) (lf 1112519963132674118) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658419772) (lf 8781496945983028166692) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 18144022470681) (lf 1135024766928781398) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860061) (lf 9150593962542034059310) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099008067021611234) (lf 8191147077034557440008) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3326211) (lf 9445795918614033694780) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061028098481635332) (lf 3162443) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503515811) (lf 138551888052348) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545760) (lf 1112477078286237708) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449927727) (lf 9445624755439914237964) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 3441023) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 6862999529118679597084) (lf 7449485359) (lf 7449485359)) (node (lf 122609976631447) (lf 135800692539428) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549861) (lf 9445471644047699640352) (lf 16980549861) (lf 16980549861))) (node (node (lf 981871590655615122) (lf 139651064365182) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466519) (lf 9298167911833444024360) (lf 1466519) (lf 1466519)) (node (lf 794719) (lf 1153049059969204328) (lf 794719) (lf 794719)) (node (lf 115457138711704186634616894) (lf 8781695104366632828964) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88521357598865) (lf 94568201715736) (lf 88521357598865) (lf 88521357598865)) (node (lf 139101174472885) (lf 116561655840826) (lf 139101174472885) (lf 139101174472885)) (node (lf 9076870068535266394310) (lf 8781541966586139164680) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162395) (lf 1044957166320730192) (lf 3162395) (lf 3162395)))) (node (node (node (lf 6198790635083801870468) (lf 3178845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582280) (lf 774704908015468568) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127008023060679) (lf 1112516660705427468) (lf 127008023060679) (lf 127008023060679)) (node (lf 8657952849) (lf 6051252716781923729434) (lf 8657952849) (lf 8657952849))) (node (node (lf 954862087519273106) (lf 123158389719136) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 97318524526761) (lf 116561655595036) (lf 97318524526761) (lf 97318524526761)) (node (lf 778331) (lf 1044933531652653104) (lf 778331) (lf 778331)) (node (lf 113643749955258445950943288) (lf 891800692518862880) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521223397517) (lf 109964250529850) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639529) (lf 109964049088576) (lf 8120639529) (lf 8120639529)) (node (lf 8657838113) (lf 8781280757807751200776) (lf 8657838113) (lf 8657838113)) (node (lf 8658083965) (lf 999895880608383024) (lf 8658083965) (lf 8658083965))) (node (node (lf 7084274890716363292816) (lf 1134992877669023772) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4362592287) (lf 1008923977697722454) (lf 4362592287) (lf 4362592287)) (node (lf 128108608659657) (lf 6051225687487578062860) (lf 128108608659657) (lf 128108608659657)) (lf 3375401))))) (node (node (node (node (node (lf 155655) (lf 3195179) (lf 155655) (lf 155655)) (node (lf 8265006124671490523280) (lf 94569275457576) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4228243487) (lf 1035953272043389028) (lf 4228243487) (lf 4228243487)) (node (lf 136904835899593) (lf 8191048000041778364428) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7379454317793767399556) (lf 3342685) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318121824393) (lf 8264925054926368129048) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035937878814244998) (lf 1071933685114978316) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315726385) (lf 8560009910810986151962) (lf 7315726385) (lf 7315726385))) (node (node (lf 2080579607) (lf 139651064135806) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783057) (lf 8265105201110486532124) (lf 106114751783057) (lf 106114751783057)) (node (lf 6376087579) (lf 1112519961656279088) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284712) (lf 9445624766435030515744) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805813389) (lf 1144021520219095098) (lf 10805813389) (lf 10805813389)) (node (lf 16711622837) (lf 1144019870012129344) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668512) (lf 6936669400828223897608) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067577) (lf 8560289146082511536176) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 139649520631934) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862567473) (lf 630578718045208584) (lf 70922862567473) (lf 70922862567473)) (node (lf 16040960235) (lf 7305649320498383061004) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239175) (lf 3309933) (lf 11745239175) (lf 11745239175)) (node (lf 8560118005452542083208) (lf 6641539521041959993372) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1794243) (lf 1071955127940530202) (lf 1794243) (lf 1794243)) (node (lf 2023669) (lf 8781442897289941483546) (lf 2023669) (lf 2023669))) (node (node (lf 1677910025) (lf 1116999920441557020) (lf 1677910025) (lf 1677910025)) (node (lf 1466531) (lf 116559776645160) (lf 1466531) (lf 1466531)) (node (lf 69825498701911) (lf 1153024870713393212) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816699) (lf 7305703376888051138596) (lf 17114816699) (lf 17114816699))) (node (node (lf 14966595743) (lf 138551888470140) (lf 14966595743) (lf 14966595743)) (node (lf 855787295844221082) (lf 1144037462198173792) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7852630117) (lf 6493992579054663139336) (lf 7852630117) (lf 7852630117)) (node (lf 141304224555201) (lf 1044938474622943292) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 109964048859200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171361) (lf 74774777298952) (lf 106115557171361) (lf 106115557171361)) (node (lf 139104127393965) (lf 846753701128798220) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 97317584773261) (lf 3473785) (lf 97317584773261) (lf 97317584773261)) (node (lf 130303739076749) (lf 837764099160358940) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 1112516662047604768) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 8707863086577828479002) (lf 2007157) (lf 2007157))) (node (node (lf 50029725442067) (lf 1144021519011135528) (lf 50029725442067) (lf 50029725442067)) (node (lf 516153) (lf 116561655693352) (lf 516153) (lf 516153)) (node (lf 140202833862815) (lf 135805256138832) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719037) (lf 8781541981979301953572) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 53330676293663) (lf 1035953271707844708) (lf 53330676293663) (lf 53330676293663)) (node (lf 11658900736126696767516) (lf 8264979113515059462196) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1892455) (lf 7305757404690416893960) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 1071965570347958342) (lf 3211529) (lf 3211529)))) (node (node (node (lf 84122371432583) (lf 3342667) (lf 84122371432583) (lf 84122371432583)) (node (lf 1384489) (lf 139652204986494) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 846775145632071692) (lf 1728707) (lf 1728707)) (node (lf 131407344877742) (lf 1152998479011381260) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14295474323) (lf 107212853870620) (lf 14295474323) (lf 14295474323)) (node (lf 131404458762415) (lf 9297969746852769595420) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108003719927611542) (lf 1071955128611618852) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443416757) (lf 8560081971703559094304) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143888236557) (lf 878304193998700596) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023591) (lf 9298275998224501112872) (lf 2023591) (lf 2023591)) (node (lf 6510338081) (lf 1153057310265835630) (lf 6510338081) (lf 6510338081)) (node (lf 141304358887615) (lf 8191201142220318539824) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123708011454623) (lf 94568470151196) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905971885) (lf 1008922877649223744) (lf 139100905971885) (lf 139100905971885)) (node (lf 1908841) (lf 1071931485487497224) (lf 1908841) (lf 1908841)) (node (lf 3326235) (lf 1071984262045827152) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 1026913083681701928) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 1008923978503028822) (lf 12953575599) (lf 12953575599)) (node (lf 1117020816129425608) (lf 9445426597056309575692) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 17985404941) (lf 3277151) (lf 17985404941) (lf 17985404941)) (node (lf 97318121808009) (lf 8265006119719660945432) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490503816) (lf 806232304564568090) (lf 13490503816) (lf 13490503816)) (node (lf 8657903697) (lf 6936714446720102334490) (lf 8657903697) (lf 8657903697))) (node (node (lf 10671562903) (lf 878307490654584856) (lf 10671562903) (lf 10671562903)) (node (lf 106114751733905) (lf 9371954881531346681884) (lf 106114751733905) (lf 106114751733905)) (node (lf 16846151899) (lf 103359462211635) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315186360) (lf 1071944679627030560) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 846764701413228684) (lf 1008913531800387648) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416524441) (lf 126457260376166) (lf 12416524441) (lf 12416524441)) (node (lf 15504023779) (lf 8707556831907562078216) (lf 15504023779) (lf 15504023779)) (node (lf 8658034785) (lf 8707908134668730171440) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 106501) (lf 3391803) (lf 106501) (lf 106501)) (node (lf 95119098552453) (lf 837768496401563700) (lf 95119098552453) (lf 95119098552453)) (node (lf 96716463925156082222497824) (lf 1112473779482869768) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16846282987) (lf 8707601870102859120652) (lf 16846282987) (lf 16846282987))) (node (node (lf 10604380294) (lf 3441009) (lf 10604380294) (lf 10604380294)) (node (lf 163834346455074) (lf 8264852999531353325596) (lf 163834346455074) (lf 163834346455074)) (node (lf 15906480269) (lf 806241101060374560) (lf 15906480269) (lf 15906480269)) (node (lf 2007219) (lf 8560136011600552755226) (lf 2007219) (lf 2007219))) (node (node (lf 3825410057) (lf 1116999920575774750) (lf 3825410057) (lf 3825410057)) (node (lf 93091568025198314593337380) (lf 900818892795314216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825364451415) (lf 999907980940656710) (lf 69825364451415) (lf 69825364451415)) (node (lf 2072701) (lf 8707655926492527198244) (lf 2072701) (lf 2072701))) (node (node (lf 12819095707) (lf 125358554243172) (lf 12819095707) (lf 12819095707)) (node (lf 1126004372998078618) (lf 9297969756748374245422) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307766132963) (lf 8191093033839028895752) (lf 130307766132963) (lf 130307766132963)) (node (lf 1157564759124213952) (lf 8560289152679581302844) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 6912548903) (lf 1135012668878323776) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728417) (lf 1062947927477813256) (lf 141300197728417) (lf 141300197728417)) (node (lf 1135037413930401964) (lf 8781496932788888633356) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1812127763) (lf 3375485) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693858444) (lf 1008900885000749084) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569875) (lf 1112519960582537248) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 8781713113267584204826) (lf 8389566565) (lf 8389566565))) (node (node (lf 10404368998033204142098) (lf 107215270019136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515699) (lf 1035937876733116456) (lf 1515699) (lf 1515699)) (node (lf 140202699579551) (lf 135805658841168) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153060609606975676) (lf 1062939679261327396) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 87046201075363972919820312) (lf 1117019164512288870) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115557187741) (lf 116561655791668) (lf 106115557187741) (lf 106115557187741)) (node (lf 131407277777123) (lf 8707709954294892953608) (lf 131407277777123) (lf 131407277777123)) (node (lf 3326217) (lf 8781650087062056714310) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110511187370119) (lf 3260753) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786647049) (lf 1026943870007279712) (lf 26940786647049) (lf 26940786647049)) (node (lf 21744091140) (lf 76971183071244) (lf 21744091140) (lf 21744091140)) (node (lf 7449976937) (lf 9445732841830971326476) (lf 7449976937) (lf 7449976937))) (node (node (lf 14295474329) (lf 107214061830190) (lf 14295474329) (lf 14295474329)) (node (lf 1071961176731410598) (lf 8264979100320919928860) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510272537) (lf 1112492473865175088) (lf 6510272537) (lf 6510272537)) (node (lf 974935) (lf 7305757417884556427296) (lf 974935) (lf 974935))) (node (node (lf 1946378253) (lf 963877534721294388) (lf 1946378253) (lf 1946378253)) (node (lf 4362543157) (lf 1008905284121002036) (lf 4362543157) (lf 4362543157)) (node (lf 1056865) (lf 6493884492663606050824) (lf 1056865) (lf 1056865)) (node (lf 140203773386943) (lf 9445579739234849751088) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 106113677893777) (lf 109961632940060) (lf 106113677893777) (lf 106113677893777)) (node (lf 9298023808194401697964) (lf 9371954901322555981888) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8121032807) (lf 8781650052977196253192) (lf 8121032807) (lf 8121032807)) (node (lf 3211553) (lf 1153052355081388112) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 105564660170816) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 9298185957018279116896) (lf 12819325087) (lf 12819325087)) (node (lf 1117020816129196200) (lf 7305631306099873546252) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 95118293082253) (lf 3391845) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447385737) (lf 1117002668952191000) (lf 128104447385737) (lf 128104447385737)) (node (lf 15570903176) (lf 1112492472388780058) (lf 15570903176) (lf 15570903176)) (node (lf 13577380159482921549904) (lf 8707601877799440515098) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 14429642899) (lf 1008913529116033048) (lf 14429642899) (lf 14429642899)) (node (lf 864788446912544912) (lf 864785697058848798) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1126021967331868826) (lf 999902483382517820) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8389615675) (lf 9445732852826087604256) (lf 8389615675) (lf 8389615675))) (node (node (lf 10551960982613844549654) (lf 1135014321366990912) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1531963) (lf 125358554054756) (lf 1531963) (lf 1531963)) (node (lf 15772442787) (lf 6493974564656153624584) (lf 15772442787) (lf 15772442787)) (node (lf 141304359002361) (lf 9445804919216218685488) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074084997) (lf 3195197) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 1008905282241953844) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228420168508112928) (lf 806241099449761800) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 68726792478821) (lf 7305703363693911605260) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 9731940489) (lf 3391859) (lf 9731940489) (lf 9731940489)) (node (lf 103915728511141) (lf 6862945485923151052828) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 891811143248035872) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 891797393983979546) (lf 2023603) (lf 2023603))) (node (node (lf 10805780617) (lf 878300894658461736) (lf 10805780617) (lf 10805780617)) (node (lf 12685090997) (lf 7084387486198430908456) (lf 12685090997) (lf 12685090997)) (node (lf 69825364353055) (lf 1062958375723958342) (lf 69825364353055) (lf 69825364353055)) (node (lf 8658067517) (lf 8191201135623248773156) (lf 8658067517) (lf 8658067517))) (node (node (lf 14966841503) (lf 1026938375871692886) (lf 14966841503) (lf 14966841503)) (node (lf 68723839311931) (lf 9298023799943902789678) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307766132901) (lf 6936768480020026228744) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195139) (lf 8707908141265799938108) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 13355901063) (lf 13355901063)) (node (lf 11342766215) (lf 125357748519012) (lf 11342766215) (lf 11342766215)) (node (lf 141300197630113) (lf 806229005090111500) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449960551) (lf 8560181039900245147660) (lf 7449960551) (lf 7449960551))) (node (node (lf 1728659) (lf 3359103) (lf 1728659) (lf 1728659)) (node (lf 1433647) (lf 1135001674567352348) (lf 1433647) (lf 1433647)) (node (lf 5839151175) (lf 891811143516471332) (lf 5839151175) (lf 5839151175)) (node (lf 16712114405) (lf 8560027928508030550048) (lf 16712114405) (lf 16712114405))) (node (node (lf 102815008792731) (lf 126456924831846) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023609) (lf 1008922876038610984) (lf 2023609) (lf 2023609)) (node (lf 1144037465621446814) (lf 1062977067421630568) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2089087) (lf 8707863092075386617892) (lf 2089087) (lf 2089087))) (node (node (lf 88521357631633) (lf 1144050657881211000) (lf 88521357631633) (lf 88521357631633)) (node (lf 139100906021037) (lf 9298167918430513791028) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407143526599) (lf 8191246156226359771144) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260685) (lf 9445777909713082318918) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110511187435657) (lf 3211609) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727649128457) (lf 1035953268285292644) (lf 57727649128457) (lf 57727649128457)) (node (lf 1468220762757849094) (lf 999897532962947084) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 8657952873) (lf 8781713105571002810380) (lf 8657952873) (lf 8657952873))) (node (node (lf 14295670941) (lf 13423370384) (lf 14295670941) (lf 14295670941)) (node (lf 4362477615) (lf 8265006121918684200988) (lf 4362477615) (lf 4362477615)) (node (lf 189122443132952) (lf 135801497845808) (lf 189122443132952) (lf 189122443132952)) (node (lf 2023639) (lf 8707709967489032486944) (lf 2023639) (lf 2023639))) (node (node (lf 4093911069) (lf 1135014320561684532) (lf 4093911069) (lf 4093911069)) (node (lf 4362543145) (lf 116560716202042) (lf 4362543145) (lf 4362543145)) (node (lf 8657838113) (lf 8190984947447971807240) (lf 8657838113) (lf 8657838113)) (node (lf 9445881518900173848766) (lf 8707755012281399296048) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 123705863905425) (lf 1026906486611935260) (lf 123705863905425) (lf 123705863905425)) (node (lf 9298023808193998979228) (lf 123159531028576) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 66527500738601) (lf 8781713103371979554824) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227941) (lf 8781713156148537688168) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 10773348927599102173188) (lf 123156846215264) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 17114325151) (lf 9150621013826612281444) (lf 17114325151) (lf 17114325151)) (node (lf 893035) (lf 8707583855704349605900) (lf 893035) (lf 893035))) (node (node (lf 918828891648401540) (lf 3457383) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128105521160329) (lf 9150593950447406153752) (lf 128105521160329) (lf 128105521160329)) (node (lf 181426532859982) (lf 1112511164086730778) (lf 181426532859982) (lf 181426532859982)) (node (lf 1007733) (lf 792718202181648410) (lf 1007733) (lf 1007733))) (node (node (lf 7895918115861830975622) (lf 1135014318682636312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 434227) (lf 8264925058224903012382) (lf 434227) (lf 434227)) (node (lf 1567320846489042972) (lf 1062952878165819452) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 16980599003) (lf 8781713116566119088160) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606352326811) (lf 123158725681248) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178124558541550665754) (lf 139652205215870) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778806309) (lf 8191075019440519381000) (lf 6778806309) (lf 6778806309)) (node (lf 141304358969537) (lf 8707755018878469062716) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 1008908580776837178) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691323553) (lf 891811141637423112) (lf 106115691323553) (lf 106115691323553)) (node (lf 139104127639725) (lf 8707655913298387664908) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11879456905) (lf 3375481) (lf 11879456905) (lf 11879456905)) (node (lf 130304812916909) (lf 8412471988117571960860) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510223439) (lf 98417028759584) (lf 6510223439) (lf 6510223439)) (node (lf 1859795) (lf 1044919782925271066) (lf 1859795) (lf 1859795))) (node (node (lf 828750302635278472) (lf 1026927928699289640) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685058213) (lf 9297996775047603634216) (lf 12685058213) (lf 12685058213)) (node (lf 123710025195735) (lf 1153030368271532102) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224768237) (lf 9445579732637779984420) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 35736342749213) (lf 1144031966183538774) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221977629) (lf 9298167915131978907694) (lf 35738221977629) (lf 35738221977629)) (node (lf 1062977070778040484) (lf 8560081958509419560968) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3350935) (lf 9445804925813288452156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188963496369373188) (lf 3195211) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745419399) (lf 139651399680126) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595480224) (lf 806234502648332300) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8523735087) (lf 999876089399083020) (lf 8523735087) (lf 8523735087))) (node (node (lf 10537345171) (lf 3473791) (lf 10537345171) (lf 10537345171)) (node (lf 11142328850567662002214) (lf 7084360458003596869660) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 118211661586583) (lf 1044933530847346724) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549845) (lf 6936768493214165762080) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983952629915) (lf 878300895061114926) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564839) (lf 8486529186987256873000) (lf 1564839) (lf 1564839)) (node (lf 6510338129) (lf 1153057309863182440) (lf 6510338129) (lf 6510338129)) (node (lf 115457138711701987074490430) (lf 9445777891021384646692) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 106113677910169) (lf 810731505474502680) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557073053) (lf 1008916280176803898) (lf 106115557073053) (lf 106115557073053)) (node (lf 9076870068535266394278) (lf 9445624753240890982408) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195163) (lf 1062971565098647632) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7379382255801213173892) (lf 3195229) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678565896) (lf 7084252369413516525592) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127007083520135) (lf 1062947927746248716) (lf 127007083520135) (lf 127007083520135)) (node (lf 8657952817) (lf 6493974574551758274586) (lf 8657952817) (lf 8657952817))) (node (node (lf 954862087250788484) (lf 125357412974692) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 106114751783085) (lf 1008916278163537948) (lf 106114751783085) (lf 106114751783085)) (node (lf 1007707) (lf 1112516663121346608) (lf 1007707) (lf 1007707)) (node (lf 141303956283625) (lf 8191246169420499304480) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 103914654638235) (lf 116561320296506) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639513) (lf 1008911881190768704) (lf 8120639513) (lf 8120639513)) (node (lf 141302345490593) (lf 9445363544462503018504) (lf 141302345490593) (lf 141302345490593)) (node (lf 8658083961) (lf 1044931877553176624) (lf 8658083961) (lf 8658083961))) (node (node (lf 8264866511433774596240) (lf 94568604368926) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8523358271) (lf 1117010368754810966) (lf 8523358271) (lf 8523358271)) (node (lf 128108608659625) (lf 6493947545257412608012) (lf 128108608659625) (lf 128108608659625)) (lf 3408169))))))
set_option maxRecDepth 524288 in
private def p39786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14728d7c12b00c946b609581cca35744fc43551a9836244a28d3c7af0f560e3422c81b705da155425586688f9322f43e4806580ca000403151a582f242ea8d1c36108b1418e0879062a3431f5c8a081d4a33f1ebc3d5838d08b1467637b811b09cd466e4658846a33309541775197a1821fba8cac3250751464e3ee88cb0fd946461c9836aa31f012405b80b0a31b012401980b70101462e41d87f2a2231fbc46687df222146268c384aca17f1bdc85f51878c5e18b43625185807e017a8c1c1a7221d460639d8fc4a2ff10940e8517da26e0e6c40587e302a145ee884836b0e0a1eca8bcc24506720daa8bbc2d1159145d68b98fc7097a3f028b9c4b7096a3f3a887c57f221d45c63b78554a2df1d94334516d8f5e15543d8871f22d71b543a951698e420ea28b3c4690d8945962b8851ea2c7060406a80f8a2ab05f48aa809c906f233441b5161871611628afc39b226e0f1c40288cb106945762b0851ea26f126c89b515b90b622828acc13b06d5455e8ab819d02e23ada8abc165017202bc00b800f02e2027475b9155894605728a9c13700fd454616b82aea29f3bf40b48eb6a29b0e5c158514b816e37528a4c39b078d451e41d87daa28b1d84334514383a2450645587f0a27f233443f513d913a231446e513b8aae143489cc6f709cd44de1cd82b0a26b02cc899c0b50092032a898c049016e02ba897c1770a3d44b602480bd015d44ae0b9808ea2530354893c51102b94496013808ca2471bdc3798558a243128c37b86f30aa1447e1ad86c10bbd4476252911b8ba2199a88cc2930105445e38186c4a22b009c03047e391561f8a889c08f0fa2232c3ee911187360542887c7650aa944363a087470d89442e25285d10cc94426221845506d5441e250910586520c9c0115103a1e202d2880c13d00fd43fe1cd8a14902f224440b50fd8eca1eaa87dc871110e43e626084990a3943de2b6856f0aba3f8a87ac4af014543ce14f813b010543c60d081a506d543be1278ffea1db224445350eb871e04fa411c11709c91dd6379841910450e9e3798774868b0c941e88345074e00f411380d5004543a61c882a8a1cf1c4c375877d0cbe1d6a86ac32521a9439610587f690cf219c24f50e38982438623690dfa18221aa86ec02f21b7023486cc4c121af1f6c41d8870a1ab105c1d350d38826116a385c6f10e15416e378905aa1a322f43e450a7a14e235a814c6f1205142268448330a19f0e4c81450cd8642050c1cf50cb86420e7a864c83d218f236446b50c586c21182861c1ef08bd43064668848a17700bc85d808aa0b7183482d50bf898a139a85ec08d217711b43ed883b10a142e644488cb10d1210e421884511a92076462881c905b236441643d387a641e285bc16f1b0142d612c85e0a16716bc36250b1a1420cc2843c6f10722421a857c6f10c121c22856c6950d1619fc7f550ab8de2421a854c6bb0e9d208620e86668f831f044104331863e0cc23b8c6f30e361dc2853c8d9117d200e45988029187231446150a58dba1d3a851c8031166231a850c81b1181427e0e6909d8fa6426e46687eea1331b843a750978dc21c6c3a750958f82210a849c41308c142462c785bc913f22cc44f508f8de21b5c84583530e11423637886db070e1c22845c58f0bc1422641f881b91a6206a411c7270ee91f0e3e188230699200646288009137236444d50878daa1c22458c8b31161421635e836aa1071c6c36250818e361d3415f874ea0ff0c9437987270d8941f61918344a0f7226c46c87fc8eab083c13247518eaa1aa43a85079864a1c841d650778dee044c26284e4a0eb1bc436b8a9ca0e70c941d350718de241c280fc6df0ea52d5e1a6901f107917163788b568b7f1bd412e85950bbd118e2df86ab0b89117e231835108bd41c61c886d90e1941be1a8835f054d41b606a815ca0d71b8c2de5069871e0aa2833c18720cb00e404e50638716077c09f506188a611041b5505f858e12bc01d809e9147228c425c8bd10951c3e1c6870e90ef2124466887690270b7c1a68813118a209a243c465090d4176378905b87221c3a82cc389071e081282bc6a90d76134a82ac2b9013d414e1c79051822604fa155c2590bc50a96152835305552a761c8870c95372a6c54e4b5987261c3a5abc3930e192d565ac8b5709da2d5254dca9b153313b454c504f8dae1c1a826c0af0162020403f811b08360e3c80a485b919620123dfc7bf10b5412e2d0802b08dd412604687b98faa1ee4425846ea08f0e0422e5045811e147c3eb90439156220a820c5a908dd40fe2d4803108dd40f612e825b0ccd40ee014827500c11eee3dd880ca073189c256421d806211bc10e9037909e1fe644887f8a06b14343625033919a201a818c51109591fde01687f7011940be018826f205b0114030502b8c420b7415750298daa1c2a813c03104e2169410d5025871e0a8a45bc8d3116d408e4658852a0431fd446687c6a03f2364411501d900a232c3e8501b89360aba80cc13506d5405e46587dc8fef086c3ea80eb917a1fda06fc0df01d6008a80ac6f504b20daa809c4190e4e0eaa808c225046a008a807c38b03ea04fa806c6f30cc6402e13085e496cb17a42fa8b64a01309642ef50078bd2162c2d6500582261392801c29b05120daa800c36f076610c27ffc58b0b953ff6110822f0045) (ReplayFast.packedGroup 6 0x412822c19713be1d9417882d1100e479451290450ab6487a4efc8071f8e12ec7878feb02ee109439d89df242a44428a7c29f06d544467f5873b1e1e10940bb91312439277e25d8feb0e763c3c0bb849922ca46ca403c77b032e0bc424c84b709661a3425f86931f8e3c0c7e9876502ee10940828807032206c48bf91111d75201e0bb8d371a72126c05980af22620b5c17582ed00a2376c1b5921b02561c1439781d50f5a1fbc1c58381119a277c40383bb0561041629282d113ce063c0d880b305da0412894d12902e646da894ce1902da3a1246bc7bb0fc920ae1a6884510551fce8a7920887530e6c51f419785e20ea40d380b9032e1d4490384b322521d643f982d115ae07bc5c247f389661d6424c84271cce023c273c7db1076221c2904197875202f405c81a703761494178877b0afe139c89487f30976235c3b2910f0956144428782d123d641cc8a581ef03ea2a9456c8a7d158e041c20186eb032d452e3d7916b0f61235e25d82f109363fac7328de70e76023c01387d90fa6224446688a7101a20e43e3863b0b3640b413382f505f209bc1e48f510656126c16882af041209023f9c1a722523f1c72991810eca443c047851123ea1f6475b82f71122203489b44e7875215fc05c81a705e212cc34684bf1f8e443c255851105a247ac839920a87530bc42739207096612ec90890ad084a1d640bb845f0ea22e141d4809715f51d6639b873b1fd90ea622f80cb075206c48bb43a98092117c89a82ed05a22b244a7818f0a2200d406a802302c60c9c1d4876b0b121552273d14b0966139c91381b10eb1139e902876509ce156c8a584b30932235c05b92310fe646ec0c881b1246648de0e89235a136147a919d1c11d0946ee3f984b3245646ea918c765096612648f287bf084a06440d8922f8e7607448888ec0a45b23343ef522b8966126428f8885112220e41e3921b072e46f4914c51123bf03540b151bb8932330c28f8885112220e41e3839707363a142888163237615623f9c4b30936126417c82f7084a367428f8045110a220c44888ab101a1f2c8ef80608f7f12cc8f284250f7e0b5c91447bf896602d4334866b007e12ac2e3855909aa1cec6f2812b03aa11ec3df87f2a45312cc24d873b1bca011409591cb83aa1fbc3f888cd1156201c3e591ca91af0bc406588d7036202a40c782d115860bd455a80791595235e273855b229612cc902876509761dec29282f1226a0bb416888d7208a10940828ad70f4e2b22822c499208a386246bc2f105a21dec29291e5084a04145528ad915921bac205875f0f52116446b8ad506da0e2446c86c9156a22fc2fc86fca3cb1cec78644e7a40a1d9417891a709ce06d405486690cd612ac31786f523ca1542913c17102ee3a12273d20505e2469c3b285550aae12ac286850f0dee47ac3a986d50f6211641aa84e68eb305dc3ac5225803a03fa911c38908b1487e2aa91290a22143c168818f203e2b32902d14b097612cc7878feb0e7610940bb9205016e48766f3921b893215c4910509ba13621fa59fc2f5167d481625d84b31fd61a1c7f38f0f02ee10941789204a29712647e3876524363bf48c0842502ee48748a591f5243e15542ad92218a3e21fc09588cd0fde075290fc191036248228fac4ab0a2219a48fa8eb6a43b3bf40bb84991ca6023c8b2c7db1076221c8b2521b8d1a12fc781842502ee486c05b8ddb0256075490cd2190fe5486e3468f0302ee12fc72c808f0fb6486641d90faa42f123c30950ada15a3fba90ac1910362470476152138d16399a908cf0d0d163c42907c02f0f72023a906c037052e0922905cebb07362de2904cefd1d6e10948e05207a40e3f1434a8fdaa40f1a2c3468fc8a40b12cc25d8feb1cca032c24d808f0fb222444538839240a0f2431d832b0b3616a47a88037052e480a902c02f0c724122901c2d104913f1e7e38fc5096e3f627e3c6750d1a3f1a8fcc511036247e2900d2011c2a05ac700520182ea05bc74051ff8f8e47f646687d2a3f708c41525013864a404a3f5c883115621320cbc75f0fd6065a8fcc15d23ef005c0574e0782f205c470351f585ae457a8f9c725074d466e8cd8804a3e30d4417751ef809247b601a807ca3d71d9c176866887570c9420b83aaa3d304ac02f51e782ee05e40b88dfaa3cb1d4c35684e68f03294452487811499478e24c873723c315dc28f5177831e45da8efc005055d47761a982eea3b7069c89d51d78e761cdc8eb51d987363b0289dc0af00a215fc3b2913b2305475e05780511a963fb42bf87652306155c28684e6a3ab1c143d8489d918a2272889c16d0932444a8e9d12902f2397a894c16502f205c48948e04a3a30ce411f51cf898a1b128e6c16502d646a475551cb855e001402f51c98526471e09d807ca38b1c143d6405d855e001402e51c38006017a8e0c39b236b12648da51b9a372054a8dfc0390302035408051bd8736362a5c3c59b0b8e184258bc39b1d89238600c82429127006411f475982ca05c48948e84820b063c0a0851101aa448c2ac8163064a0ea435d871109ce04141aa8459162e2e1c20586eb0eb206643f5c8e111261faa8ddc0dd01b2139a8dcc00b056546de0b48e04a36b0f1c0a89017106945260b49148a25712e42598e5f22563c228d9c4bb09663c3c8958e64a34f1d948d351b18ae2)) (q (ReplayFast.packedGroup 6 0x6dc0da836b03623aac0c8839f0856108c6e4442b809244ea211cfa90d163eb434384231f4d018e25c84bb073e3bc47d58fa90d163eb47d282f1016602bc898803f222237248e6855b00c50e7e7788fa505e2391c168839f03623aac0b39044873f391c778849b016602bc16b8017239a023c4f387d9031e22442888163101a453202ec0ab020a3ea47cc84bb1f561a2c7d684b91f4a1d943438fa71a2a3444178805d034e15fc88780b909561444286850f1c8e0b443328eab229605bc2e781ef03ea1b145678a7d0dfe13cc56a405d815604147d48f9909763eac3458fad09723e943b28ef100ba06440db81b1036a02a4755866b073e02dc6e4816b015604147cc8fa90d163eb43438fa71a22345425d8fab0ba60dac211c7051de20bc4211872f243612e47d284bb1f561d9424c842105f21ec42ad851f110604ac45587cb00c9108e0228ef109723e9425d8fab0eca12648d391c50ab610843ef439f9de2391c0cbc167217501767788fa909763eac3458fad09723e943b286871f4e0bc424c91cd032e139c05b8dc9008a0174334866b0956171c2aa85590ab6135428f88831156216423d405d85e23ea43438fa709763eac25c8fa51de247340cb84e7016e372416b80a705da486c02284bb1f563ea43458fad09723e9477887651a1e344c68882f105f210ac211805d0a562c7458d875f11b6237446988c5105e209c29b916902822c5438c839e8a6f2a947788423085601146878d13093612647558537055e201440688cb11221f1443e87e50a3e053c0e591c28a6f24a4104820d01be0d340918a828a57025c1668aa31566085411682310ebe2a9c55888e30da61f04197405d893612640e181c70a3e22144418891115620343e5805c89cf3ea424d8e4705a2032c89a808f05ae1f6444888a7101a18ec157859b0412082c79a8037052e090a0cbc4b91f4a3bc425d8fab1f521a2c7d691cd0eca0bc439791a70ab6065c05b8dc9008a04ac03186690cd612ac2e3855909aa11ec42988cb0f8a1fb403282f903a9018e095849b05ae472c095849905f2018c3e388cd10fe1472124c34d0d4a22dc41241978932391c04787db1076221c28e410589661a347cf40ab820a065c055920709723f7c3458fe2815704140cb82050156212412484e7097214ac0c8819d1d6e14dc8ab839b0eb31fcc17b91b48a6f04140cb82050156212412484e7097214ac0ce8eb71a561d6417882d121fd14ae0828197040a02ac424824909ce12e47e286871f8634b46958fc705e202cc05782d705da005c007805106d614ac8ab91550eb21f7475b452b85e20b444ff8a250a5614dc50f8799144d139e2738191033a3af40b8905905ee1fce24c917c89cf3f7c3438fdd1a8635047e382f1016602bc16b82ed002e003c028910906d6139c8aa8ebd0eb205c43eed15f07360be45048a15052a0b32273cd4105e20b445128a1722d20be450a8a0707660e0c5094249909202ac082819705e202e412484b91ca6139c05481d7033a078c75b82d11071139e25c80b91ca602f46ea8027011a1f6444887d111961f743ed883b110e203424c84e702f2147c29582d10fe5444e14a836a8fe705ec5524249815602e44248105032e09240c8819d0fe5092605c8e5f017a3784013808d0fb620ec443849923a61482120c24900260902424c105032e21227e3c05305d602c241cc16d15920bdc56147f39cbe444c75e44e78936126475b816d073646e2055c105032e081442487f309723c247ef842502ee1a1c7ee8fc709ce44ac0c890590156463c41c40ab835606bc25c8d431a820bac055836b107244ee019829f238d44ae0bb8425226220e2856c6dd0ea53f1e08281970fe612e47848177084a21247e384e6a0b3470475e44e789723c240bb849909ce44aa7e3c0b71073486c6f047f3832e212424c8fc11dfa158c21281770a3e2214441887f112222ac46688390fae1fbc1e4808f06561fcc72949df83560daa3f9cefd084a075409087f30072458a424d18109721cec7ef48078016054a3f9cefd1d6e064c3f947f18fde2334424846a8fbf07443f787f10256233445587df0f96470c0a747bf805e41223acd073075a18bc8f54205a2ea12e425d8fe0832f12cc25a868d1f9904160cb8105034e081490384b3097642b43a891d701660bb4057800f002e0bc451282d122aa41cc5228b170d164762102c197020a069c057805100a602cc3ac913b0afe3f1c25d8d4d1fd6353c88486871fce45b42bf9109040a1da43b1836b22f641641c987530d561b7480586108eb304140cb84b323b63f1a082c105240e12cc908842505e2117c0cb87590ea2293a3acc105240e12cc3ac4105832e201c082816523f2489a082c807093204140c881b113be156c3df8425246e109424c922e8f7f47943df49df900e277c082819103620bc48d3872f0f7e10940db819722ca15c4524845907160e248f75165832e201c4ef8105032206dc0d882f1234e1cbc3df842520e615c490d91bd147d1efe24c92331d0a0bdc8be4105820a277c3b28807032e0bc4888855b22624594212916b0f7e48aa8b5d181243637528b2d1311dfa47948dd5111815e003c00b80b305da1d948d385550a1e452c80f845907160e0407f4105832e0bc41688105036241160c789e6820b277c3b286550ef6065c1789045084a) (q (ReplayFast.packedGroup 6 0x47fc046525181822a8c1748fc7034a06848789003249f114418c524d85220c52925c19d20b1492620a8844a48f18843db52458c4e0aec3265243832244c2920c7450d8948ce0c39232a47f011491ec6670b8e11e291dc7b30f621c6c3bc52398162075c05a523788321c9c3bc50b38b6a42ca919ce472463059485d522f8b5a2224430522b8f2e1d3a90fc0af00a20daa90ec4c509c9486e3f1849e8f7b01143de885108d94856313864ca42309dc905c061241320342365207851a0c6a902c4fd0a39406609e9018a2fb13f48be51f5a28e022a8f6c7d1011547968118846a3c7169423751c38b6e19328dbc53b222320bc42c4b578dbe1d3a45cc02b23a507760ee8e47017246dc0ee8e4716ae22e488881a71f563e9425c8f9900aa40148e18039059a026a8e1cfa9236e22e48888fab034e3e9425c8f9900aa40147b28fc71a22345434586871f5a470c7d351db807204028ecc03b0572026a8ebc29700f922e68db88b9117a01747b251d3909611b2887d10f0eca422a8e6c7bb055d472e3b28550a36f3ea48db81a71f4a067475585070c3e217c42591cb207e3cd28e5cb5703ba391c05c91b71f5200e404d8d111a2a0ae47b2868b0d0e3eb47d391c31f8e19d47d551c3834206948789109154e0ce43828295072947061b591bb822a046401151b783ba391c7d480b9015e44c400b800f1b9245540158eab0c3e14043db91b5908e11b28d9c20b055d120e2e88482a34f030c83351818172419a8bec55d0a3945ee0278022a2ef0e1483e51758f8a45ce8118476a2db0014236516b8a0213f475591f91f4945a627e9165a2a20aba8b1c7b722bf21f428e51578a6e01f28a8c80f10cd3ffe0c3809a96af07740c38e4683bb3ea40448b570932126c7ff91111f56069c0ce8fa51d5612e40b78f9900aa40147b2868b03ba44ee0178090a22312f40d38fa49fff44448968ffea2231f54425912d1b92009c236508b895619925abcab116ae1f440ce91111d552d5e7d48b57154644b47b28dc90d1644947d687d12116232a895c58103fd16c610885b0a0b305ec8364b579f52344468a8fab0ce2187433a8fad1eca115c0608b5720b202440b281fd015e02cc02982e5154d2d5e3ec87d10f7602cc05782d7002e0ac41cb87b709f614040b18eaa83bb067475581910fb21f443dd9017029e054400580cf22a240141688f65033a3aac0dd8d0f1a2602c40eb81dd03c60abc1ce8a7d15920b641bc8b56a23f08243e951119f5243fe30f907aa1e71cac05990ef85ca465282cc0c1004a009c0168dc91e6a012482c50e780aa0b5c05a50cf841e008a85ac50102a1238e22b8318906720cc47150af8a22443a5abcb570865423e3b287aea11713ec27e910f1f49209601e8824a0f714043db50758b9211e2827c037209d416609b904f851e01f2826c0270115402e02a9004a01304dc8f650058182400617480b09fff44946e44b59805e11b258ed00306312c6e0d1836a962b141c4654ab1805e0232553c13102720daa2d8c5b10b9e1662551c0c1153b0ba40594a9980aa02d246cc5d304c9234e39384192329234600e80f8919b174424348cb8c3e1eda143c28705320daa45ec055015d22ee00482ae9173030405980af05d201547d584bb1f3122ce024904c915705dc8f148998c5e45123afc03521e51bb637690ee8ebb13cc54c46fd8dda3ffa2e6c6ed0b99172e37685ca8dd31ba437e46eb8dd61d723adc6eb0ebd0cbe375875a863f0c7c1974333863e0cca44bc3f9200121161929168840b081441dc4b322e520ce42288328f7b20ec3de480f9076203a3fdc83b0ff51f9e41d87e690bb233442e400d919a00323fac8cd0fe92226459889890f7234c468487991a6225a408c8d910211fa646c87e890e722ac43d4865917a21e242bc8bd10ad130e46584c28f6f232c3db47b591961ed2431c8cb11111a9645d86a490c322e435244c390e6130a24fc863093d217e430849e90bb217c24f482990ca127a3dbc85d093d0d36414834c801b1edc00647bd8f7a00323dac7b500192a0e37890ce93ff102487349298dea42d2411c4cd104523161c890ae916f17ec84748a78dea422a448c6f116b1223e378904e8e1f1bc438748838de22a72155c6f50555122623284888907119424143af864a0eba1d6c32507591de637987788ee71bcc3b944d188ce1342386c6f10e191c2637887088e0f1bc438347778de61dda2f0c6f50bc121fe37a900a8bcb1bd42f245dd8dea1772429c6f52011177e37a85de8bc71bd42f1448588ca12122ccc4690b31084e193821290931bdc80244e38dee138a275c6f709d5139637b84e489d31bdc27446b78d6e447a41cc60920e920be455888e904f176c132482586d604e419c80f8901b43043e348058522090a3efc2e10ea91f76170836a8fb70ba433347cf919a1f3a273c13709cd1f4e01e82428f9f1f4c0464537809614da3e5c5c70c2514de026836a89cf139c07d452b919a1f4c04744e7802e01f223dd07b04f110ae019809c810f20ec3e74085810a003c043442389320e7e39d851e820b011488a40ab825615c40ea4063808a47a202ec0ab020a3e647d484b909761a2c7d28fab1f5a01748ed805d015604147cc84b91f4a3bc403181b11d5605ac05581051f521a1c7d38d111f3212ec7d5805d1f8e345425c8fa500c6) (ReplayFast.packedGroup 6 0xcc7d2816503ba3bc46888d151a1e128c2578fa902d63aac06a906d004605841048397082e344c7b286871f4e122c3af8485090e046c2ea836a9a27187c0a38dc91f4a059472380c523b23cd4159803123364102687c1471b92391c0198fa502ca02dc04e450b9c8e051c6e480331f4a05940ee8ef11a22345402480b7013a026c25084af2262463c9768fa905ae05ac8b58eab266603547b2802300ba082430f915125d1052606291d8828f07747788fa51c8e051c0b58eab0946059406a8161072e00ac2578fa90c3e052472381471f4a05940ee8ef1094605ac755906d01aa058420b9195265600e42508d111a2a06ac02a8023041e415c1b58339237d052679a820b0b524b720a3ce471f4a059483280bb1eca00ac0ee8ef1028e3cd4137812b241201920a3c50b1d56391c7d28165028e119406a80390146015401182092352419405d8f650056496c1138fa9237e03e434390771f4e11b4244884f0ba20522285cfa503ba05ac77845098c4e19a20a4cfab0f7640aa0a3cf991f4a059401581dd1de2051c75591a9258d051e7cc8e471f4a059483280bb1eca00ac0a3932d1e69051e7cc80451c8e3e940b2906501763d9401581dd1de2343c689925b1f52017434380630c3e1f1c3e2903321822174811846f028e0524284850b08f216742d387b50562218410682dd113e1bf2954c6e525e5408613a90209f4b391c6888d1500724c5c9548dc9009202dc832809b094212bc898918f25da4ccc7d2807d266e0b327d2d2a91b92391c98b80b720ca44c40c892ed231e3e942508049007207747788d111a2a04ec099836b2362096c43e8023202e033406a814f1d554cde14982831ffa4cd6069836aa6674b0417e810f23dd4aa60ee8ef125523e9498a533188de4cbe42788510ff2021c10d800900c14aa60ee8ef1262a4cac232931709f612b42808eab01aa41b49548160a65b48248175327a436054a7d2c4a3262e140427e8eab264e3e92995cf9903ba3bc4022802b241247a2994d0c108d94c9e0d8906ca64b02ec8ec5323a32a1ca425653179c8e077477881811d564c5c9818fa4a64349a429d531b80624b9a98cc7b725fd408601485a3250e408410d53179c8e06047558501007207747788d111a2a4c5c02480b725d644c48c781b52636119498c836b0ae204ec28e807d11020a4c4258f35263f00c4236531ba62e391c05b81811d5614040ee8ef126363ea482f8f35263b00c498950278062409a98dce471a2a344498b92eb226206d49608f65231e0b5c0c881811d561404319805d25cb187c43387e7101e4b9298cc04904b6095406f91eea62f391c0c08eab0a02077477893151b9140de81b821aa62b00ac989d1b10fd611b2988c4011025499e25d9266a61f021c030530d8fba4c2e0da80aea61349e432653078b1e1b12972d2e5029d4c1628091b0a6074b9c001915ea603215c42f52ff90fa46c297ec02b08d94bee426904323614be624e91b0a5ef06cc8ca52f5a36221f444090171096053c001846ca5e708e483e52f18c3e2172977c7650cc94bb6898841b231d4bae0db9130a5d3187c157528982c24a240ae52e7a5c611b2459c04f090e22cc24252e580160aba971c7eb24094b861ba86e8a5bf0d9417752dd8566466c23752a9835e4aa296dc41702c14b66431853aa5af06c489852d590f61cf2969c0c525a30b0404f52cf8362144405780b3095a005c17292a902c54b363b28558953b02ec54e52cba086127a964c39702c14b1e8ba8fa4a58b09742ca8212a583012405f87dd050e4b02961c36b258304ec8f752bf823613a295ec4d910ef11b443b84f6a29f0a2c8a7515f8a024a8c2b1901722bd4aee25e87b6a563012405f92b1209d1f7605787dd01614ae617582ed06d5413e02480bf209d4ade05a92b5836a4ace0db836aa56302bc058813b02661f7620d87dca40b158c90252af81aa0582723c1dd1de2391c956c175217545d60318045097213648ba52ab895a0584954c72923294a9e1158022a54b0d440dc52a38326141c0a752a18c420aba94fc05100a60daa83ac4bb20e9277e0d789dea53b234c2ac529b827614da94cc01904894a5e3b28588a52b119481c529382660daa948c05906d54a3e59285f917214a3620b9194a517189c8185289882e2112943c2752059087e1c2813e83bb087c94181dca50b00e40515283895e460292dc4af058e00ec0515027a04e1fe442791e2a46712bc06382c1014147fe36d925a843f47fc09b91ff043e344468a923324fb0a7c145927ca46747fc05e91eea3af00dc8eb421fa3fe04dc8ff80bd0092087c01a807e875703e437380fa86571c841d5421fa3fe04dc723802f23fe02f47d392331a22345401a91ef04ce4a0c79a85a508de213c42887f9228e087c048832b02de03e406a8eaaa50702f4149828321e222f42465281834e44b293fc0bd1f8e49f6878912ca4f700bc2d29048a4f318ac31486c4a4ef04dc82752758e5e146a939c857110149c626c8476a4df1884892914710cd49b63ea90d1020949ae2cd846ea4d3217444552678c422172932c5df0d7e1392931c8a70ccd49861338060a4bf11e42f88104a4bb189c88d525b870e1c2a92cc01d048547fe7238dc90207009c2368851228e449207ec103002203f288ad12523fe445292bc0090fed495628986c4a4a7)))) (q (q (ReplayFast.packedGroup 6 0x50262db9407895e50161639214893f187c1cd849f10521f8c3dd815300164db2a01c4af059202828dbc04509b246dc23b54018a0205ac0a7439f82ee158c27e839ea233405c42d8151055a064488c53ff8af213029fec20d0df94fee0228478a7f309bc03053f782d6126497a53f588da1fac28d53f3823613929f8c5b70c954fbe28f91f5a3ea221a9f6c16f21754fae05c93e9834e22f29f3c12b13b94f962228312a7c71d243255207888a481a988d31105654a4602b9290a7c306c40b14b7387362dca9efc10f0aa51f0e02187c2a7bb007400980fea44b00f49128246a7b7025c16853d980ee04fa9ebd19502c14f568a093d390de13029e8c46509594f3e02a8484a79b0e2c22e53cb822644e29e4c36106a204fa7d3cfa700bd4f1e0079298a78b0c3422f528d82c24a340ae53c3896622a29e0c03d01fe4efe00e82448f9315ac26040f38f921f52071c0f301c6008a9dec68d0d123dba5b5c4e50eb92da610784a7006e01340114ac596d22dac56283b315912dae5b483b507722daa9d0d3a116a217bc5a753bb85764d1a9dccb8d0be62e429dbc4b5272f15942604b858ba20154272848896d32b1c5b483bf16e52dee9cb8e3696e34edc5c28b7107662dea9dbd3b716e60eec5b553b7876e0f045b4410d8222043401153b58056017a507c5f9141d476e191832923b54ece3f1886ea763045c01153af8956173c33353ad8bae1222336c6f50de619b25ffc11500452a5e71685a91ce12a465488bff152613b454b4bff89e213bc6004a9197fa2a442798bfe97c30f141dc8be0a757437c23553a989564e9e2518648a5c31b3497053a58f8223529d1c8c3115d233e41688cea74317e42f88c0ca17b00bc85e52118dea1bcc3324c15807a03e2608c02b24212a6e300870c8ebb2a6c3ae8c1109de30523aec75d09e2303a99ac03d01fa03ec1919334a73f14dc041539da73a17d42fc8c08a73b2d442f98b4ca72f136471d53778fa202329a4c68d1e5918d631a87b68847108c7a6505982de14040a74423a0b212d47aa842323523a549a487ef272e05ac9bb8ed6a6934d247af9059084612d47aa91a91d2a47f49b38e2d095e1a247ad5349a0b212dc7ae84b51eaa128c8c18ed7273a128c82c934924324e5a211d05902ca108c3f79397896e3d7425a8f55094a4e5c7af87650cd20ba4796868d1eb612bc85d8e2ca72f4ddc76b84a3269212cc7a28055096e3d7424c86890d2a3d6c79684af05d238b405a913b03221f5c0e890430f1a147a9bbc4b31e8a015425b8f5d096a3d542519183200a3d7c34a8f2ca69312dc7ae84b51eaa15d42b98ed7267f460c7af442382ca47f489f913b272e38b476b84af031a3d6c79c85750845416699f8f5520b205949c4886b23fa44fc89d8e2d095e06340c08f5b1e723a542b6873b0a02147a816c7cf0ad640b299fc4a3271215b427e886b10d247f489f93771dae4e5c9a48e2d26ce4cfc74a5349a18244fc2578f5b2692146a9cbc165030e44ec7165377a73a4e5c9c2851f1c5a12bc0c693771eb54e5e82c8f55271221ac8fe9385272e38b29cec16502ea05ac7168e95095e3d6c7a6861f23523d5425a9399273721ac9c4539989fa12d442e539789fa12bc9788f5aa0b34e24435913f20b23b5c8d48e95272b14049c9c16b236141662b681a720b14e460009368a71f0ba433447cf805e1f3a9c6c41b05dd4e2e2bd8ed6a71315b426053878232043c03f5385805e4bca812c07f010209548125383a086148a967c1b1259e006c05752d380664b4a9c0c863108d4dfe2258316a6fb14440cf8552a6f71cec29053798fd614829bbc73b1e714dd60c08e94a6e711b43f5851ca6e312bc832536f82760cdc07c536d8c3e0aca82cc4a326da416474a536da6da21ac2608f4ca6db14048fe885d26ce38b4257861f1eb54dae0228476a6d315b4871536782de44ea969c4af25a54d96354870a8ca71834441464b8c96129432953638046441412d836a8e3b1c7438f84aca6c30e4c09f535f88120cba9aec00f0032091a9adc2ed034a02ca9acc2dd05614d5e27e8828919b122c02788cca6ab1ec43d786d511054d4e38c90caa6a306e40eb934f80aa02c29a6c713065d4d2e1fe8432a17342e429c534988d618dc3db53478c4e193a9a2c71b074d457627e915ca68700b404653418eca19aa755c1751d5622a299fc19d20d94ce6397864ea4f3134493c505580764152106c20d04a20aba96dd2db20d916b613c93390b594cf6255864ca677401c99cc8790ffd4cce0289060a65b0604836532b8af63e9c8f450d7a62e435c4545317804e4bce0ba808aa083009c82052dd896615ec0318fa79f4e1302963c49f2086146a92fc17b033e41b2904c6f10c21466e0d380aea31345f48b5c4fd259545460d38202a2330b5c0595041811a3eae8fe8fab205b21ac2604fab808a1f443ea902321a2017c27784769f53031c83348a98aea13023fdc7fb11513e9e04388709a1f343c23c4fa584ea1fda7ccc84502c53d962f484788437082c10d4e478966009c3e78e469e6b215c4364ef18c4e0ba47e392630c993aae86b808a9c8f01143e3885524bd372686b808c9a2b140442e4d13834e2a8a688c1a70aa90c460608aa305d243c4228828d0621343e2f6902c8a1704ec88c41dd88ca46220a3c1471b92142c02784651c8e) (q (ReplayFast.packedGroup 6 0x53fe3eb904322f953f606a8183007a0cfc08052558a2a4952a7dc04929f302f472847bf8b361efaa7bc4b526d153d62558650a9e7125c24354f1834e02caa77c335048153b6372907ca9d70fbc0bf83aea43f43c490f411985d2189c3ed90010cd20c5418b80b30232107c1c49014a9d31bdc08d836aa9cf0dac1079152a9cb1aa435c85c0a9c70fbc0ab83f6a9c31d249a252098dea4822a6fc189154e07f2a6ec5d10fb5536e18a831707120a9a5ffc049050e01cc5ff54d9826647baa6bc581040553560ba920ea9a711bc86fd0df276d534643593c2a30b02fc0585037822e46123dec031206d1dde01587bc8ee31dc43bb54838f12520a8dbc4b9236d4d5e25a9356a2bf05ac8af54cf805647a2850c3752141054e28081528ed315fc3b454878f0e521a9b7c03526dd532601891e2a98300a48f151c38576470a318c5970c613eb62578faca9331044a4c54918bd25242a0ac0352829505e01b9416a2ab02e48aa5421818e508254dc6d915354d4e0899360a15f10149a946ed833e42ba2f6c5ed0dd951fe1ee947e95071e8c54154a1822642fa2d8c62d0b61208e37b8822918b1b5c4625441867e0902a1ac6210565507686f846ea77b1f643109422a76b13f429d46318e5218c27dfc03d1f7d461608984df286946064238b58904320843325153807a50727dfc33f219e2a9c60a4fbd808a4ed27dcc4b327f53eb6164809e9f4706342154f6f844a038a79fc6270ccd3bee2d2920e9d6b159c26c84b90a75394601a91528f9f1f3c7d64dd387261c2a693c1a5229d1f3e6938efb03fe374c3e7886b017a01248cd94c089cf00d42734dc9826e47bc149927e9a5300bc9b44d279a5221ac6938e5123fa4e12694cd291ede37247df84b7115137260ff949b1ba534a63e7886b0af61a047df81ff1ba61a4c2608fb9096623347d147cf9a4e1f3c7284d279f5a46140ff8dd31a4e12cc25b8fa31f7e122ca208fb90d263dba693d38910d6349c89f8dc9272a3ad2693d0c1277a07fc6e980331a52349c77d81372302061c25084af01363ef481f804923de4bb499b8f3ea77b07fc05b8dd2a30b07fc6e980b703fe374c8c281470ada29549408580a30b3bec0a3857b0b1229527dac681028d37260ff8dd325ae3ed40c08147096a13f40ff8dd3016e10ac2578fbd028e187c3db8847207e4ef49928f3e88671f0c41e843283ff372472894a11df607fc9418fbc83ff528477d8dc91ca202e4a64814700564bf4428884b010e21b4a6793b71f6a069c8cd918503fd533ea508efb1b92061c72854c98ab6051c6e48e5129423bec05c94c9117a3e8c25984c1299b21aca65d0c125f95326a508efb0ab6051c0d3819d1f6a3ad425a8507298f1304978886a9b9337247d654c381c2008a6e4c02b1b92530c9f68eb4a98b22e43ea54c3a9423bec0bd91a929834edc7da54bf805641223e4c4b50f9152f627e851e9f4b082c2d28fa4a2cf119c8b354a1a9423eb2a5dc851010e018aa5cd2df037152862ba90f902ca05ac75a94b7096a5282a5bc02b26d152d61638650a96702ec80050f9a5fa2134425904310da43e2a58c499098152be3468146a95b06048d454ab93c213c4534504189664102a54c4fd09721eda877c515016643bca4b525f8a22497aa53c86d115152960229270a947408c93853d38a3a12d482193d2a94346a47da549f81824fa2a4ec2f500c140de81b846ea61f4c3c428549b809202fc800549983be4f32a40c3d724914286a4090a125c14c9e1cd8621264d525e06a815aa19f119402c90cea4e312e49385495818e417a3bbc7770eea104c1f954938d9e1c5c31c873ca4031b4c19851e7a3ce4802a48c2510cba1bf2a47c6cb0bee52361be86e8a9170cfc12354898cea1cf2329c6d90ca5521e36485f90dd152163688330a9070dec36483b70e2e10cc421873ca9031b3418f547f870251f6370907ca8f71b543835479a18e4d32a3bc81d066151d620e8776a8e710541d7534b882a19a2864d0c7065d201e864934a8563216c80b82b1055a127440354718b36483aa36c6db28d951be208845ca8db0e1c386546b870e1b6c83e546985ae0c62a33c80104f15196425885ea8c7119423393caa8c323f4011545f8f2e40a2869c38d0f3e434a8aac19d23ee4552a2ec41b00fe02049c3813b04aa0daaa2dc6d90b891da63b481a90aa95166280839b02a6235c9ac545787be117aa2ac19d2261514e01b8335052608faa28c20b2055513e28685508f8701043e1544d80aa008a8c2c1212309512e0c09064a88b00eca22544980760b0c04f51198a020e6c0a9800b2231511e21281770155511616180a2a6b318849ac450b806e142aa21c21300455106174918ea87f1354244543d85d202ec9a7543b8c4241eaa1cc2e9269d50de2318a56a86b0eac26980faa867003c04d43119f8e0c42470c00f11c150c600c85bf090d4a1e0149286a85f12ec9fd542d809e121aa15c58f0bb950a60908064a84f0fec40954258fca508e3dd82b2a843062c15e809a82a70e6c0b88152833703640cd815ca83f062c04d541d867e08faa0dc183235150660c4844f07ed505e141820f047d5056069813301fd504e2dd85b30d8950460f881db1179503e05a81e501614cf6251933ca81b0f843a8540b80aa175c2434d0f805621ac434886d2182408c8688d0f08dd) (ReplayFast.packedGroup 6 0x34dc8ac55cf82760dac67195cd80624da2ae5d18f016e3f1c89892eb00660124ad095c98d861abc88284d311f1571e05b92eb261656daae2c18d0135570e111822d0046128404f55c1891a56f2adfd22d280156f601980b70092556c47b9104a29b00d409980d301f522ee45d914d1f26396471795bb8062563e2599368a29b22ec71f914d2b294e4e1af81b8a29b22ec70f8f931cb212cc63f939305ae0bac176958f052e15ec2608869204656848a68e6b24074e44938514d809200dc63f82971c7e12cc2bd84c110d643044349023229a186cadc84d52b0e0dac285833902761a5473c87650e0a19941ca85fd0892480aadcc477000211b28a6d03310ba45342808e0aa29b453491453939176387c7c98e590966012405a81912b7212749c98e6b0f9221a44318eb4a72706c4705857b098221ac89f9392ab73064425995b91cd61f24434886309fa3ad2adcc1b11c1615ecab484c0ab1f22ecac78e3eab6f0a4c141836aab6b11bc2cd959891773e4c3468e371c2622ec712903f109621b49e1559185ae565a45dc61f0d1a5674ada82d72b220a5c7c9868d1c6e12cc7098c6305d60bb42bd84c110d621a4819885d204613ecad086891c8622ec23b84d5259a2deaadad591052e3e4c3468e370966384c024857b098221a4438886323161a243398e431c8202d4ab281912b6a56cc24e861b1d6a19a43b28e3aab6b0a5c19c813b0e0a0e54210844903a238d40b28169182a03546ff55b398c6277c6ff9517256a38eaad8c7c91c7556be0c18160ab4302a4ac491c92b4156b626c9562ab53043c1b555a386723052accc24504860cfc16855918d1a5662ac3c13301a6047a80dc1932b0d3e4e02484651f26564405b8033231e441445982d7091656a4ad18f2f1f1e3ba401885a50af6406c23755a3a31e01242328033220a02dc459848b2b52568c34982d71eb615ec018846d2037213c42587bb10da1304105901aab531a3434282d71e5a567e81f959b909e1eecacbc61f23653e4eac89131231e0644acf8f931dd2566c75292f58a0205ac97a4f93ab3e1194aab955b091602dc7c995972b5156ae2808171093d56a634286731f21569e28095609f2744c48c7959f2b3602dc23295572ab6122c97680370092160c0dc835506ca046c08a94d902664e342448023266e088c07f86630136415c54d818d203e1eac34286891f25566e2329557006e566a97dc50102d64bec235559f88ca555caad848b016e1a34acf95972b4b1a043498ff6ab3f1a3489884652aae556c245918f016e567cad1c6931e315686a6c81b8ab3f1a043498ff71fe23f1c25a93692392000c8af8ecaab37035486791c8ab23564471f959b2b3b19cc720559bab2238fc46695998d0a38f2acbd58508ca555c45e934f1f8e5622ac8c68d2b2256563408e76ab27105417755918d1a2334ac7c6931ce1562601b8049036a02a4ac4558d836246a49148183096246543179030a39300dc02480a92392277a8e8c03705264742873c19121cd562e00e823eab1347241b5558782d245faac2c1b72b070bb454c55819b5a55fe018957b8b52187cabd51f7836247dc0b141178356045c05a802305ae0824974557d805609bc2d4821aaaf71eec3fc821b05ea46caabac5012ae91fee30f821b0ff618ea84dc1d52136148aabcc3972aef0b0c19f818d07e955d60b5851caae703e4066915eaae3051c02e9560aadf035401d84a10946008c996820f13bd45ae8b5839eaadb0bb40db80b4aad70b0c8a95113850a444aab4d07b10d1559e0c282ccaacb174c3aa55638326141c29d556182d2127aaafc0d5030203eaaaec0d503063052990c4fd0ac64c829c6c8bd271a4d3aaadc049016e00cc898945d231d55660c09496a9bb189ca6e5557809200dc882555585ca02cc2088316a54f08f4953525980224962aa9c323064e091aaa8c28d067209028c2c049230929de53b85ef14f1553e8ef818eaa9b00bc0b791f52a994c2e028930aaa9b14040b7851eaa9706c4aa4c0b5002e058aaa3c6f30dee069c2ac5545867e0624aa0554388ca124447b554188960fdaa9fc4a30956193aa9ec0530fb954ee17280b2aa73030402a88bd03421f72a9bc6f50dee54d602a8488aa6706740af553182f205bc7595527857616dc148920904820c8ca93552f898a134a9dec02f02da0e6c9de8090aa5b12dc2598ddcaa4f0304a93952b85c20b94a94d21f08a3114414d831aaa4f030405880b3062a01440d29002aa4b04dc8f75523896612d46eb411981820ba4a78935b0c4e19a408c83170d7a115c1d34da58ae63692a90c4b709663c1278bc55f0ae63c5a5ffc5a504161ef2039c073017e4d3c17282e1117a1194024803529b247bc882813b258253a435bc6f5091101ce05f934f05ca22f4a4d8049053a0a645ff8073090e121435b811b20292ffe14c829d017e4d3c17282e1117a1194a4d8049220a22cca7484890dea16fc5ff551f809200d4a8ec48d01014a8610592a0a40b05d49024d0f808a343aa8dc2e92a33189c8b7541da83a1f22a8bc5070f6d54566f08de7257713f431092baa0eb011483a5513851a53baa88c50109fa3af2986c049017e4c32a87c50703260542a86c323064a0fd2a85c329064a0582a84c115021e3052a83c0af03561f72a82c19d015d540e0d880af060202d2a80c29300f9))) (q (ReplayFast.packedGroup 6 0x441c8e494ab229e471a8e4c03306aa0454ab3944294f300cc53c5163816e0124535813323ad303e26c8c0e90e321c43438f0a90e3458ca0080b71f8e44c401991c910e2060406a89df01364dbc1664871816e21c492194d8a39302dc8c7916325da3f1c89880330092472453595a1022a570ca8481650d0e3f749818ebea5b34b6481f5401a80232fc343957b1e1550068c792ed016e3f1c8988033280255c4abd8f9319b555ee89881b525da02dc7e3803300920dacade91c6aae3233405b92d7231e4bb47e39131052e56241938c9b2ad61404ab85401836a01248b1958906d604ec03e826725ff1a1c7a692fb84163de296cd57b109d458e3438d4490eb0a2c43a9162a56704ecad14875851614ec43a916d8cea399243ac28b0a7621d446692d890eb0a2c29d8e5310ea397c25c84d925660b5c30f84fd29524594423916ca567386472f8049016a064430f9320a4d3141c934956290eb0a2c29d92d918e221d401b82970092020c285813324274ae405a9565256521d629d828b25b20a5c90982ed10ea06c4ac692292352060c0a382d1108a1cec4ad487585d60bb416b853b0516187c01b8c711c3201247029589015e01dc43a859b25f521d67028e1925fe051c1688425048221d419c8458a5ff0cfc122801d0412305415781651016410c98252138a760a2c30f92d9052e31c470c8049016a55940c881b5036e06c41b58e0525fe17f4335876524254bfe19c8037048a090400e82d126de05949fb850120f64bfa96cc6871cc1458e714853b1f2740fcabf884e96e7000c80b940090eb38140a382d120e62dca29dc28b1cc63c346a480b7006621d4459848b1fca14ec7a7846300621694ae98fdf0ace160c537453b90ea352401980b71166122c7f292ed117a3c3429d867b1fd514ee01980b71a9201247e38f9300fa0a4cae395b713be3f7c08a8ec12b8614ea43acf0d1f8a21d47a7803122c63fac25d95d31fbe159c26c84fd25ce11b443b81bd25b2211aae9d2d71d82574628095cf82d64c4a8b1cf4f006200cc05b8d491e1a01248988fc71f26556c03e848d053e56f44ef8fdf1d8205ac97348759f8a00cc05b8f0d009246340908f931fd612ec8b18fdf0ace21d28b1cfeb1e1a4b5c76085710a0205ac31091629f2702dc6a491311f8e4bb4087915891770e6c4bd453baa120594981428b9f2622ec145853b0d1a572402480b700665704768918d195e463c8988fc725da556c03d95a0ab8340fc42787bb2b8157263398eeaab8356448c755678d7e1aac2699415229a063483e54ab806606e41b58181220e10aa972c0b700924bb443882ef03020d6cab7842aa5bf0d8496f4661848a008425686610c21463603f91d709193de62d487bc9a1310441ef845893c716a42d08ed68a7700cc024868d13c60484339853b231a04ec099856d1a124b947988f8b1ef200c495e52e5816e44c47e389df10e1463609081330ada29ac7c588751ef129ae05b918f22623f1c8e488708a7719cc34489e30d1a00cc05b804925ae4bac985918f05ae14ec535813b1a120dac175861f1e623de4753820b096614048b24d098d861abc360910519a2134c2e185a9135d29ae8c782d72262064496b8a6b1ef23a9c259850102d64b92535c297231a463c89892eb006602dc0248fc72b4229ac8828d090bfa573a29dc48d0a7547c61a991f0a8930f048504a79ab92027a535d18f226202dc98592eb00660124ac494ab289114ee8c68033016e01248c7853b2049278e3468033016e012403e807f091a475c302860b0c1a1a2433995d12ace02dc898811b035657042d48a7914d613c44f155c1a5963cac7938e8d0ad657043e45567809202dc019807f00fa12348eb8033016e01249768871229e441c2159567013d574601980492b7a44146848d052b9f12a497755c189b221a44319562ab7b02dc975930b229d3e8e01991071f463352a55c13b006603b4070842b09424d8aa51c32328930c9c12252cb896612d47b95243a31e21c412a8355054545ce16195c494e30ca419180fe8a7700cc02495c70a761abc35e86c1220a33f467685bd0ea6168439d89ca90e34bb40dc91308a7700cc05b80492b8e441ca24428b917602dc7c980492b820a2c7748f03096621c4789856509b221d409091d71db200c427e846d108e218c921853a90eb136443b84f70002528c43a4871999200cc05b804925d64c2c8c7914f00fa04ec1b582eb0d023c7a145cf9311765704438828b1eee3e24259856b14e20a5cae68f2e94e300cc05b804900fa048426c84f710ee21d4000917285173e4c45d92cb2b820a2c14f8871006602dc024913125da56f403d860d0ada160c53888fd220a53a4a5552cb9f2622ec9658049016e00cc03e812110e21a047fa8fd90ad61f2426c886d10ca13daae4cfa305994b2e43892ed2262012405b803300fa043c0dc918f1f8e573c8e4c033016e01248e48181220e4192438d5c1006602dc02492d725d64c2c8c788711eee340475284b3229e01f42bd813b06d614040b582eb0a3a3e5431092ca90e3570405b930b25d65724438914f0d023582438d5cb2262064496b8033016e012403e81210d023b3c2bd84c110e2462c0b581ccab9712dc2598fd8ab9302dc98592eb00660124ae595c9229d572e05b8fc726164bac019804900fa572cae7d5cf0966) (q (ReplayFast.packedGroup 6 0x5ac8d48e9ca117422c8e54a6ba5e21404a568e7e87933ddc0ee8d97079229ac6d380310b5249a4a0e8dbca4d3369c81f884d208600c493492e5a36212649b4526982ca05ac8d48d8494d701546cb803b0c3e29ac6de84b50ad6472426a92691b0a0604767cecf098a30e681b84e494d701548e484e109b6561402a8c3718721a143448dbf1b8a17448898765242619943828a6a879307746cb83c91eed4b7e0bb8afea5af4e0c42643c99b7212cc4548db9096621ac43490c125e2408c1e48dbd09b256e21e4c4fb0a020f22957c72907590f261e48d849eef07746e0802b1eee3e548eec4b726d13dde0ee8dc100563ba4095857b1fa63ddc02a90e72393121424485d1092d471e2ed8488897f05a4106c39b2a1d077634684bf041a00ac0ee8ed9299a1a0478f91c91e061a543498f211e3217449db936925fa3c4c24d884f0eca1eec8e3866aa3933b648d7d02f29961f1a0eec4bf1992332c1068d391e060154a668681276e3c7c78995850d261a5478c81dd1e4134e6015958e897f083425f95370d1a34e47e9d4cd278512fe10684bf0d1a3f4a828c02b00c53f4ea668fd300aa414413792fd10a2021c8d751c785ae46ca828c68100563d842ba8693255e3d6a7e9c7c91fa64f0c7e64fd39152126425991c700b93b3e411810101f60e1482844bf8d1a083425f94cd0d021f244548ff509324c540b2816b23523b3a25fc20d00561a4ca6687c91152126425984bf23ba472402e80551fa64abe2e88489248713548f8c12b10ed47760158ff11f9a04ac02a85d1287e21da8e4c2c300763f4c2d891c708ca0154ac285d1220a122427084db2226484c19a82410b72461c362876b0cc9471e98a818d02d646a475d4fd380563f4c24b812b22e701548738484a2170e6c0b48ae8a1cf135443b426b84d61bf2381c16903a90836106868d18a108361068702a1c31a046d14d0b807645ca669c55f1b3d1c0e3468da0841b083434687031b6600c466987c91bda1a4c6f888a927861a5424d8ddb1bf217443b2866b05ae11b442787bb2365334e6d9803121c12e1e2e88488841b1a341064a798ed61cb243ad0e703a1083610687038d0237da330c59b08d50836627820d00aa19843e48ded2b0a1a543498df91be207763b285d10cca19ac885848909560bac27084db03ba0dac88985b90e061842330c055189e00ec34a86931bf237c42e8848910ea12d46f695850eca138426d86650cd6442c8899213230e12ac19c87050b72198243ac86b0d2a37e402a86931be215ec2e8848909aa21a44318875093a186c33287570eca14e46f64a298cc6122244ac01d048d08366ed84b3041a4f0a43ac85d273213ec2808ded1b1e0f260d8932c841b21ac43490230d2a1a4c6fc9329000a000423c85c7041a186c332876524e237b2106d0c1106e40cc42e846b09f637c432a82150b3621d46e78425041a0acc36786d3072e0e6c1e48d8f02ca4aba43acc4f00760b0c0c6833f014609049ae8501052a55bc6c7420d841a1bf2438c181255d14ee29d828b019621d444a8e1310e2389481f884b10da213c3dd93c31c6e56449a74871912a21d4ace828b01963f1c44a8d6f1c26318c43a861f14f2003c00c805100aa38dc5148685226a38f41769113278600ac438886a94f33f1c63180b1015e0bb45148e37299a1f2434286891c7638f4721930b0ba2444c3b2836b0912199438284db14d718442dc9186945312cc3428e3d0d12390c454802b10d621a486090232b6611bc9fd82950e0a2e1a44ac68d10eb0a2c0658e1f1c7e21d4aca8e3f1af638bc1378fc70d2a1a4c73882cf0416281c50c87bd054218341c483830b560db45118a1714261ba421290b090eb38fcaca8e3f051635ec70f80cb0d2a1a4c73c8e7110ea0bb444a8e4d05a2109450b845907164f9a44acfc7005622549858e6b299a1f2244ac33f18fe444c1b5870508920e54090857b26d212cc43b8e5909aa1744a9a48759c7e0a2c6bd80cb01624d3c01f8875091e28a243ac02b05ea482a37ed0070dfa226c44a4871a18256d2145c28b10e231d46a58cf710ea3e4c66e487594f200cc05b8cf71a9601243438d47052e475c908920909521294215809f0452037a438c28b10e221d46818033016e463c16b8a6b22e6567c6694a6b9a061bcc37886b10d4e0d8c1ab84590d1229ac68548758d1a21d253cc36706c60bbc8c74875aa6e34e401980b70de61bc435886a706c60d5c43a917308b21a546b28a6b8ea61eb243ac4b32b9a3392438c28b0a7732043468c6485170a2c29d8e391f0221c4ae08f2890e321c47c18ee310ea3df48e384bd0c3a02dc024934f015a3dc40c884d9264121d64388f8319ea3b8c96b92eb2b8e463caad8e9f05de096c43a8f7f09163dc4ab584bb2b4e051a43ac66f1f0521c68c782d710e2567c7944871a31e44c40c882d7006602dc771804910e23df4535810f022a06ac03e8e9f2b86141c0b58c15031a051c3f9956090e34bb405b8fc72262463c67a95888a770a2c29d887510e229e48b1c6751f263d4253cd16310e2463c53c86751e1d29e696f91f125ca02dc02491d7052e47c496b92eb05de096cab5814708b229e421288f501bd471e96f92ed23ba4b928b1c8710d0e19d47f34a79828e1164212922713d921c6a00887125da02dc7e39131006601248b18a790942) (ReplayFast.packedGroup 6 0x487c91690c10072061c8aa809b1b1e29ac14a931f1b6529ae1aa8a6b059a111c19b839494d7061c6288c4f14d620946e780cd02a5422e883906698cb121c45e85d5034a06848a7901901090836092820d1c7e319425b84b3096a390471b8e3b034e1a143448e3d1c8617448874c65841a3194a5b8d6e8c6b4bf427e8847109a410c31a851a98cb083471f8c6318ca049405e86850ce638f4720927f053e54927bbc61f0a0e32b6a32903e841b04941068cad096e12cc25a868d00b6320463f8e771cb239ac02a91c9034e56142708a9905d60dac34a86931cf239c42bf8765221247526f4c36b2226445c3084cada96e0832621c39b158d0836106868d1af5304e19a82d091475594881420d8d1a0832430c1371063012405e8731006e463403e84652a6e22f41419557034a487a398c037027a54022e6c25505450f26280849e8517103c22d420d824a4a0473584b5041a5734717420d824a31fc64081dd806e02f40249525026e0a0c149918d21e222f20e9c40f05dd049614581dd079204940e98f811dc60834794903f0b52213c87685cd0e76187c31d45cda07e213c3dd87f90b5200ac2ce861f0416086cacb834d0566087413984010e621ce48659477106108360e98f811dc604942e68f7d09fa083474f88612116051a430c18101aa3df401d802b08da37a419f94fd108e00fc02280f925763dc483b91c91f0508360b58861028e0e7c43e9017041921860c98563007600ac0c6846d067e55cc4288121010e310a2e6c1d31dc60494a56859d1d3d0d3623788a30c75074e09285cd03a63c346568f0d1e12330c65f84fd25fa157442688512086021c8be851b02ca1cbc39d8733028e3c4416194452aee0cfc6f4834d07ee00fc82b843d089255bc1d74427884e3c420e9c5cd024a00ac7bb886103a63d2c09591750ace3d0402a92fd108e21dc26a91c925763d420e9c1d3028e1094095857102ee1cec84d41d38b0604ac19f82c31bd200ac2368847109a45044288087007e011460988730762218403282770ace21dc27c919303a610b48508b6ea32714c429988ca982700ac7e0812b0ae2019443b826704ee13541208c131fb93dde7bb8fdea2bf131442480f89eef00ac8ba8fc500aa3dda845c1772629406e0b4820d2326406a7bbc12b0ace00ac97e8877108e13548e48cb1a5763faa623d22d2545310e0b5805f039a001cadf87ee8b9b04942e68c47195a311c09285cd295a3a1401592fd0a0221344289043010e310c0a3922726f5310e01c818d067e0b0c658803f008a0d3477e8c4304ce019409080f9003a035c1238ecf8dc6134a6f4c02b08da2034658c06100be099c0908a6a995b00ac96c8ed4988f1734092802b188e52b409592fd0ae2214443b808709aa018c8f48eb7007e472433ac6751d85311e2ce812498870b0c19f834d2ad60904371821109a616f426d8c13890a17f42444a6b831a0cfcab5889f803a3052442c61d09761eda430c02b207e16a4414c26f265d173609285cd295a3b022e6cf0d0b3b05ac29dc50126290d3619f818d007603f40808121003a0194133956a824b37946dd81250cea379a096d2bb108d04966ce8125000a000c01280311b5a04b46f0856709fa457c6c58181069a12e46ea80551d9e47221a6c61f10524b1c3dd872f0e760accabc8146825b187ca568d8b0ae2140429d816b110a21f43dd90170d160acc0a98de9072e051c161818d067e55dc1f687a7159d04966ce859d093221846f084b90ace375402a91c909aa11b443b884f024a04b43dd8dd500aa472441184650072008c1048d9d1bc2159c32a8c43188e1a1c9748de305ae0b6416d85d115320d3408d889f09ca1734262858318252186236884d208614ee8d8816b0a7516762ce8de10c3e11b442384fd0f6d167630f846d108e1edc280853ba95a362a1e4c1dd051635d470c802b1cc6032c1e481dd05164bf46ba43c9909e21443dd808723d2002401f80b105ae4ba20eec28b0a7607747bb83c90a06167424c84b7096a3bac7c594ad1d4e05ac98a459d83ba3ddc1e4859c8b4f19cc7c5459dab92140ca6688a88a0719cc6e143c983ba0f2453585031dca141625a94b68a0707747bb83c914d64b34965908b1dc23b9432a93970c3e32b4658802b10d621a481990c125e2408c825846f0a0614149fd85a70b3a218444f93fca1174b2c32a926911521a1443590c1207e422c79352698caa085496588a925961a14435908b1ee6484e27e92f0a11700ac43590c108de21b48688869204601149fd8fbd00c211ee2f6824f025211ea535c3c91eee0774535908b00aa4b34768903f109e21343dd88732086564454c81b11cfe472426a85450a9e15b428084f50a361a2437c872f0f563bb28f8c02b23e1422e9098ee11da212cc81f88471096408c436936b27f613542e384b309821a242ad8eed0eca422a909d213207e212c436857b24d21302909cfd31e4d29ae1e4802b1eee077401d8a6b08ca0154a9b9585220a4b348e484d509c24bf42b6884d10e6410c27a86f924254c0e0b89118a42715b49b484990d0a1a2428d8ee71dda1cbc39d91130eca1eb476f844924254b3602a802b239213542bd91f094d70f247bb81dd26063b84259861f25fa29ac42388550f6e4dac27d850109aa1a2473f8eed03624b32981d4b724d31264259931502ca))))) (q (q (q (ReplayFast.packedGroup 6 0x49402f80b9008e05140a588bd00ba069428091631ed5069605c913101660b5c0d28f292b36169a0d2c5012262169c4278847109a1eec82181a5028e05c49bd41a5817202cc16b88bd03160274251861f2b2e1edc3458f4109723d4c8c18f4a80bb011c092805f01720b0c0a3814b117a051489880b305ae01746dd81710d0d01760a3805d2b55052e0a28125008e069c0a581a522c618d20d2c14b024a069c0a2805f0172050402381a519ea33dc7948f7d0a0240fc2ae884d030e410c8be851b02e21cbc7c48146834b0494023805f028a052c05c81a70a0205040d2818701360b342d3884f109a1fe482195812afa337466d8f4b1f12157493a45a7a07e4bf46d641a5808e049402f80b9028a052c0d281a10b4e0b347ff45a7809202e47e3818b013a441ca92826725f6337453592fe829704940d3814500be02e402382c3028e21840a58f7d0b4e36ea0a5c0b90586051c0d3819110c2052c280875982e21cec0eed37925f9052e6f0850702e21cec1cd8759093d0516092805f008e077467c8cb11e9e00c4236884f0f760b5c05c88bd1f8a44c46f2848f04161ddc156814b028a061c5554cb199f20b5c05c82c3028e05c48988de50d0f0e6c15885b9908e4bf20eec5011a96352405c8141034e3f7c2ae818703ba3d3c018846d108e2134821917d0a3605c439781471f1232c20eecd4b1a9202e416181dd028e37942d3c17125fa1fac8be405f808e398c71c805f004a4b6401e8e2880bf011c71c8e6322da011c71c8e6300be3e4c714405f808e04942d3912d1aea00ac71c92fd10a2021c02f82d7016a00fca4e405fa5fa21440438e630c3e140442387b7109e1eec71c86871cc200ac9749137001208240a3806100be099c0908189067e566407c80fd0b72228e06b84d28b4f011c63a8c71024a06440d281a70342397c28385a71f8e15746e48d7525fa46dc4268e53208601548e4917d1046059441245a7808e049405e8d750056029405481d7034e397c0d081a518ea31c471c8e630d0e398488995651146209400e88230b4e472425c8e529ed73ca47c18f71207e22144234ea59f263a4a6a8c0b91f8e326c64e82c3028e187c39d81871b92209419c8d8b003a00ac343834d1d7e166c88982448c6b3df47948f83097a18d2681c39b26b133ee0c380f899f302e40594cad80164592609c1a70169169e731861f2a2e211c237859b048a304c121420d8cc61842023c125041a169c02346358a0e187465645a79a06354431a85a71a06354431a80b9034e466c985805320ce061c25195470d1219cc7cb8d050afe4424101463580723a9467c84b50aca18d267cd155017233ec67c8ea125fa15b4280884d2086146c28e872f0e7605947c48f669d4b455405c93eb25fa15b4426904320ce128c8c18ea50d123aa4280908a9d4b1264259851b0e663dea6a8c68d1a07354401c8d011a0602e48aa8ea50ada140497e8847109a410c28e851b02ca05c43978f6b1f123e5425b92469f134d6c7e3921f154e0cdc22380fd1d8f0fc46a9d057075d354601c8505005635446a993eb23ba3fd26a9c02b2b964da26a8d1550056016c05c935b1f8e3e246a98d511d8e15b49b4921f21f212cc0b281711f9a3ec402a91c9154e0cdc41180f89f13016c05c93eb091e52dc259856d14aa1a542bf8fda9b83003c05c9504906302bc00b80f9070207f2281c33901f913261cd89ea808f049410684c9008e20c4281868d008d359689c855890634a0434685a79f1e169a023c4c9008e37dc311c6811b81011e94080471f2a3e240968d011a0611b401881dd1e5d011e01980b9250220c42af84b50d2a1a0434995a51ac2188c42380471fb2122c45946239ac635846b2404789b213f48118863295249c423a8539276a188c31280470816172c89e832e9acb077423680311ec120c63408ff4899302e426488311aca426c007803b0162369c876c2d72b3d426e05c8d6522aa3614280856d213601546dc84b32115426e2b6919b1b7a12d4845c61f0f6e4b1c423863908d5359605c935b1f8e00cc89881a11aca3e3e27e84b525e2426a6b2d281009233ec67c8a6b0d0a3e1a418c0b91f8e4d6c6e08d031a020124019913120320684418807d14d63cbc1338bff1f1d132634684c898a33cd49384a6ba032453c03e44c9807202e49ad8fc70992313c628921f06aa45546c78501211637b45358017007e01546b28ddb10aa49c2535c4c9211637b425a856d01724d6c7e38c4f18a2487c0578191154e1a543498df91be21c14535888b276a13548e484d91bb5422e8aa8d8f0a0202e49ad8fc7189e314490f8355034e4fac8cd8ddb002e00fc2598d6510aa11e42e38695221e37e26b2c56d18a2313c89f90c10a3a11b40b28031104a36ca264c0b91f8e4d6c0248033231e44c416b81a12116475425a84fd0d2a1a4c2648d65106201f48a7921119ca186c8764d65a03207840ef86f10de61ec46b244c98172012401994552262422c0d092811f8e4d6c7fc8d59221240641b5883100fa01fc1c1848d030e03f407c809b20ae487426482cd075e4eb488683f0a3d3012424694f8a3ab01249408fc726b6354c80c836b106201f47ab8267053e2ffc7f8519386720e52161c2c3283d463637b86f30aad445e16e91038c4243b61059164a13721ac9db4a6b81724d6c6278c511f8e) (ReplayFast.packedGroup 6 0xaf4ae246b3806219bc73885c9025a3184a4d951304ce1acc654903f135f213c3fc821a8d672ffc7fb466f9ce2172409680bf0092526c14e91ef29b204ec3378ce919ce1f72337c66f053a00d463080490b521acc36186af0d82441426985c3135d19be05f829d23de04ec0908e710b9204b40398c6129363c7c7f58d611ac63d847ec8575261a00c495e8ff48b9300d405f9525030e463c17e809a825b3394738812d0b9257043378f4c99cb19cc09645c9825a02fc7388c6100920a742e486b3006a1b0c35786bd1f46441426983b10e761d4c4d945c9825a5704738412d98c233940968f4f0cf23d6a096cce500e6526ca8982ab053231842318035009217246ab8d4b1fca4c34a64812d1fbd355e0248c6100e600d467284632936544c15585c91fe219e46ac45c99aae34dc88285a50b92271a7f8c299261a00c4630949b0cf23fc48da4ce5817e3184024829d23de536409d92c119ca338c3ee52c1817e0a748f7813b024201cc630803125823f146a48d4b1e1a4c342b892bd1fbd4b06018829d1ce23184ab186b3a5821bd435386b30de2170c3085563896e0c8c36186af09a646fc2368ca32876211a960c0bf053a47bc09d94d900921f72876c2e526c539c6a4d90bd111a02fc7188c611cee43b473286850d1239cc73d829d06321134aa2488d98c242f44468e711cc619bc7304e718ce6223463090bd1ce1223685e80bf053a5364af58673017e0a748f7813b29b2318485e804918fe32043ee485789b2064cab1850702d2222c446922d10ae568c0a7518585720c6a738c6791ce1316662c8c5706d531868c280bf00e63184a89848d2bb531868c282d725a642f405f829d29b2578463080312582474c95052c1a30a0b94a4d8c89190a4b02af5d18505ca31d463892c098c346141728c6118be4b02af4c5750abe386a8b4c20b0c4245a2af3c4b7096a39b2af2ce4b02d23872854c6ad2151578e95d8868a587536496155e1857600dca82904f05ca0b8405f951329b204ec2db920906d5547e15f951eabbf043c0dc55dd82c605740bf9194abb70bf450c52c9a59250d2aecc54509c94076048901d2541185637886f50d4e1acc30a55d79e124aec78750858d6242127f8cff725763fc285bc175216d05460ba8caa829b05340a8800b093a0aca430c8611d6205cc74455d5a98a0242ae9c3e501fd571e146828106d5570e0bc81751ded56fe52d85f314ad56f61e78162ab73140429055b5842e284aad9c4b30981568e0039270ab374d8c12f836aab330e6cac85177820245dc07d5595862607ec18a55918932126c8dc558d806a4534080832906d5560610593bca3eb12dc9bc515d805e05e48fa873722b955fe0d6836a9f5712cc7d5557d857e4f8a3e5c59b0f9555ee3c68be4aaf31cdc291557781aa05ec07c5573a67a4a243255571908a192aab7c48b090955ae3a487aca0b316dc89e40cd819a4162ab3c6b509a54a6e26e8552810b00d4040929b01095596a8283150636103c83093ccaabb47fc38586d70489556e1b582e30632552e2098668aa8b0b4c18a54bda8d61842171c2e3297954d60c1906caa3f113418d5517875e0fbaa89c0bf00e6547aa82c323064e08faa7cc1b1015d52f6173836aa87f0144208943ea957058406e86c4a93b400c18a547784ea086aa1fd209287d45e601e94a3003201448bc5469888a0c62a32d061063151560b291a8a88706c48ef543f848a069619181a4a85f4ad43efc0550502176c3ef541fa19e277aa00c167039a427404553fd889a47fa9f3c0532ac94e5e1cd936d001605329c1c7a323fd4dee2268312a6f315ec86e5359892e28629aac73b06994cbe32e9023285d4c8691d935511061aa43bc52ff8a2e12b28f6d2bb02f247b297dd2bb0b714ba634486710d063f9a96cc2b72a254b362d4834ca58f16a42d08f5ea54716a42d08422995316a42d08f5c994f329c654836a9f271eec3fc85a91f2549de15b83128c2b170c30a4c4d8d761d32625cc4d18960daa93ad29109c21222064c0c924ed474e8e98808a4d31bcc335524789fa146a8b6c33f22d9475600e8013020145b644f91529f27565c7c9821aa2c70ce494850498b3641228aac6f10de61ec289ec2b7288144de15b9544a21f0e6c85a50f98782284a84dd25502c5422e42288d30f5d3e5e17387670cd53e561cd816d056247b27c9c26728d13e2612f93629ef71ccc8f04f6b867e5572079c26f01e64d0a752ccf9268537262b395ac9b83158ca5e4d51834e443a67cc7d510962d6267bc39b0561337602480bd0e6249fa658c5112a952aae25a8a6b8aca4372023d0bd008d21860b681671ded1dde2bd868b89664372343c20b204d19d64ef8a988cb311a410880228c6b336c66e914e8b4f196429c42c3a14e0cba0d2c38106d5052e42594c8828b12d47fa412580aa121c02fd34f04c24e3202ec33701f9011e023812500ba017c0a281171d8219d474f414580be011c731916d1c71017e02e8047024a017c08b8ec11d3e3a9405c8fc726b6045c64d8c9d243e0d5401d8d50822f37048aa405f80ba011c0928e631c7238140ce912d1aea4bf442787f900be55f4714405f807a06748968d7525fa213482188472046213c3dd8c7518e21a2c73386ed1cbe52948be8e5302ca119402a8a9923920bac17681171046209202ec05f0072)) (q (ReplayFast.packedGroup 6 0x2bbc5bc8097019600d4024802292e30c8c1d983b516de2b8c4b892b7812e032c024926b806a4412629cc370d02314a005c02f01224ef43e8800b2453405c0a9521b81f60e14080449f8ce6127a2dfc8490911127e1e4849f00e616fc90d52178fa24e12338c0552a6e0a0414692168b7f42f4095865525fa15c44268873208613e437c8c61028e19c4733844d0b7e506c9ca8e048b7f160c2df4c6182ee318290bd2b5236943b60c891aca0a3159c7ee50418dca1b126f6c5631fc516fe91d87b105ca107c54c449fa17a394a1e4c0730c3a16fc05d80391f460f243378d9c879316fc01c80bb1f4618741e4849f079216fc01c80bb1f46187425d9041005637b476c820b20a24c3474450518c4252b406a81811e2641949ab84a30f764b226f6c5bf007202ec7d1861d097611cc32a9325057206047448ded287649aa820c673079137b6148807324b2238432c80b110fe485a1e4c5bf007202ec7d18ca90c3a12ec6f681471e1a4c940b2818107923a122dfc0730c3a16fc79ed0bd1ad519be3398da08b7f187479e85bf208219ba2dfd0510c3a3cf48208e1f00e611cc2df8e11041612ec97e884f108e1eeca1d92bb286a37ec6928e1aa0a319cc79ec61d217a38626f6c61d20a23b5230ed0ed0c3a48a401c80bb1f4632a425d80730ce6373c0bb803901763e8c03986211952373c6f68d8f0a020e6c4339327101e002ca1a4ded807202ec7d180730c4252b406a81811bda476483293571b66128c3dd8f3ca56306049925229a1da00e405d8fa31952187425d80732562051c6f293252b4e06046c550eda452187495b877721d94ade039861d243548a630e92290eee18749148073256e35b401884bb26d14ade239877700e64adc3398d7aa56f01cc2dfc291007a195415d85b7048608442df522980e6486e85e8d74a27b46940a350ed80e619e46bc50758b6e18a412185bf841e179490b42ab855650ac2df8242a0b3172445448d181aa063a291c87d0a4518c646891528c3b18743188ff581763d8601c8ca88c633f4c3184ccb90aa19747dc46318c3a18c49568ccb1c5118c63188ca51ec2531498b4f618056398483a8d4ba6522152652c29120b118c60158631217a32947308291227a166ca5d846e8c634ab4731461d9fa618c405d80391f46051c6a580bb028e18747b08f4e9a9702ec310802b0976417c9929055057205940c084a11a96329439d95a7069a1ad464d8c9d1d7e166c75e8291261643b26a5c621005612ec6a48d4b1d820e6c280943b2436499c4238fdf10aa11bc98590750b363f9414890ec8c6318c47e98045028e4b047fa8e288c633f4c02281472582051c25d8177256e18c49688e5f24523814986d43b0b7148a60d885112452234c2ac84d526d64c06a658854a5a313f435a92670e5e21549f890751cc118c60bb803d0c4200ac25d86551cc612c4652873b2b4e398435a834d1c0a0a4472f859b036214441219229004218c425652b7828e05dc310802b097611cc32a80730576398c2588ca50e76398435a834d0522397c2cd95a71c0a540c288801b00a6123c25686130b261792876c03d2aa2090c4709259041e43b495b52c182e644ec3ea90d1299d486e283921b2a1d4af62cd85c7242d49ae423926a9e7b3cf40b052b180e641446d651e5836202d28f0c5110362154a8dbc72f0a453eae7d5808ca36b02d418280aea30b082cacb936d05ae0e5caa450518c3a332c05d80391952051c7b08fa3895e4b427b0c4bb0c423d848288ec09ec3188425d94ad01aa06047ef906509fa128c4338161101e3cf61cb80be999718747b08fa31cc63fd415f8e19006212ec3108ccb0a0205ac3db884710fa11bc2cd957d0c963cf47334ccb8c4212ec70281832352332c72f4ff59fea16e2828c501209f0e6c433880f017d3fd631084bb10b64aec3db943b017e397c27d8e05072e06c47f8d54f23513e8e95680310caa3e8c0b2816f1d0a46a4aeb93769f4700c4aea4f61806201cc6ce8d7502ea3d8425d862101221f643e887bb0f6e02fc27d8501072e33946c54f6180e635d46ce8175028e0a643ec87d10f7612ec32a95150c42560405f87b71b160e5c27d94429e7b1cbc8f04e718a2206c40ae4d638176355e25782c10072027a692c39719d306c4914461d8c3a12ec76a90bd1c5202ec01c8ca9028e1cec0bb86b51e9652b4ad38e9299cb0354ad747dd873602fa30ec7dd0b5200c430e8ce5017600e46549355028d3396039903f10a2021c85e90511ae9332e27e93012949329682591e520e9318639d85228fbb01cc6ce8ed5207e1f74423488d87761f3a3eed32f2b3d1ad695d887d1b811ace27e91b68cdf19e470e46579d960e6c7db45c9a87621a224fc6790ce63c6214cc02d0121073e32b8474825b252c10b89548193044c27440bf841650d2039c049017e526c85e8c61006a01cc06481cf025a1a9c35886b51912358c68582b90ea6134c692873b1739073e642910720a90326039904f027604cc090804901920a3c01a8c61017e2234685814920aa05940c09107230a44c497687dd084206440dc91210ab6073c3398147193a330c28093f7093d073e6658d4b194a073c25b943b0fd904b69588073806a01cc63080bf293639c42e4812d0cde1acc76d8f6119d2339c7a3861f2a260a649868f59295221f41cf8f3d1953) (q (ReplayFast.packedGroup 6 0x296432d8a5e80d701c4178806b008d054616283ee80d70714134806b0fae410c0ba802f25c901ae0e2806b02a201c20e2c1ff00d609a40e280710d860d743408693190a31ec313911b18d615d49e1886b227e28c20a8c2f1011e4d0c0b28151058a29fa0ffc0710d261a541ad806b05e20d64177862704d20714361835d0aea18fc0ff886b23fa44fc9c28c8b18f627846358a31946213ac63b86af0d86134c2c18c0e9463506caba8c568c7f09a42ba80710d261a54178835b06b20bbc16b81c5093612cc31f8a3118f634cc9c2846500aa1f6488287bb236600f466f4a3186b60d64177862713c242f463549e18d860d74662463f869e0d746ae8d3f119a04fc2c480cb18aa09ae09589e083ff22a4134406b80e20bc41ac834f08b2071403582cb195609ac0ff807104d210940e282f1064a31ac0b9808f23fa21ac65780cb14761f241cd8d2f0a563262135c07119560714178806b05960d641a78459195e01c41348cab084a0714178806b059608541ac834f08b20c9419180cb11ea2f3c5188a3b0c8618fc3238a4b0da60ee41cd872f096609a40e2826b18ae40c463b8dc1235622a2135c08f0fa21f548fe902321a221ac03886930d0209a431987c9189204141358fb8989330b48188c48995f01c41348425064e0c9419180372aae23d44b4897b0776265c321824500f22622655c1c500e20bc403582cb04d2319c6578cab006e0ea2657cc3b196e32bc6864cb7838a319c01392dd04d132be0e2807105e201ac0ffc2cb08ca015401e910480d707140358c6700e20714134806b05e20d641a7845906b61b0c1ae8caf019630ec50b9125085a1f540ff90d1196e34349c686270d26346c662c5d125de2e1265bc2f9020932be1348a6f19571ddc686406b80e2071413482f106b20d3c22c8425142e253c065806b16f932a624c937292db0b142db920c84d309a40e2c96d00e20bc40e28033069e0c941918049016e441c882842b013e23cc47891311a1223d41d9804720be3eb466a41c592da09cc019807105e20d641a78325064607140188049016e44147d688f311e2116447a83b32b1e343264ac42511e925b635786c312da00e4649c4d314e1316e32185c298630c94194815b2a1602942539104984710944a74a7f86b20d3c192832307da0fd43a48460838b01c40e0c2f1008d06f60e081c5037a2bda0e0ca8f038229fa5e7c3250646293e5188a3b0776293a3dacc3f04de335a084c2b900760422139c03307510426148950480e301c45e7810904d201cc618802b017640048ee8ccc82132f3c0848269a17a316a084cbcf00e2015465b83c9199a0ba4259803f001e01cc6188c2301763e8c6648685198a042465582b92499042601586c10d5e0c741928215207e082c2d4959f0f7a170c4238a41080209a413990230f6a204c084936a979f324c5e78c9500e12a262bd8a88992b01cc1ad8359069e0d741928c9519d242f462c859d1851325685e8c7699272f3c0388073064a02ec64982e9153a40049a78191001e32542958c491fa634ba653c4b319a132567d186bd0d5e32a43a98ca7195e32546868d1f0966187c668d569278532be6578ca31a6e05a41cd93c3276642d2657ccaf07363f4c64c4caf864a1cec5224ca7985a30fc6278c3b0966569a649c0bb064e0c941948c930a56355430e8ca71a5d324e19383291926329e23280550072008a649c0bb1926187401c8fa30ce634da649cd3b096600e405d8fa306b20d3c1ad835d194e32a4280835b06b20d3c1ae861d1ac2348cab08ca6979f01c49db886b23fa12d403985052426313c9c28d6318512bee1748f3e95df00949b44a89a1b241321d4c327065211948bd407180e2160c1d440718752156c6578071186e2a2467884b321ae22a4631886b227e4adca568ced192605dc280851c951301542329105195e00e49568c6280e301c46788a6f88ca013c935407180e232bc3bb804718c628d6257897f816e4192295c51123ed01c60b283a90ab632bc1ac834f006a2604538812100e2108422c818d0a5501c601a8a71195e01c41928a35220a1194678897f13161ddc1d98c63031a33b251ac06700de294a4c0c6af0d86134a295cc6303aa14ac3f7497195f60eec574496d869e0d7409f407192e232bc357834f0d860d7419184d3179e25b40358c37027e04ac544406b80d601c488249718d5e1b0c19184d314690ea66578971075226042bd8359069e11646318caf14de0f7c50f4a6f82ea27d24c0ccaf0752318c4b8898119da29bc2ba817513ea2bbc53983eb143d2bbe1918a3706de0c9451f8aef0f1a225a577c6d1211126066578971130229be2ba8a48930332bc4b8857b064a0c8c51f83b3146d0ea64b88caf0d7a1abc1ac834f064a29bc22c8ced0aea26043a9937103020ea46494ae3864a0c8c4f589e9076627b2537c971195e1b043578575031a4dc46858d0119a2170c2d48a6e92e325c45778ae2a56f0d3c1ae83230652063401c91db827e03e2577c6af0d86063426991da95c732bc193832918c6032c024877719e2119401a802292e332bc2bd897093030c94191898115c62f8c1d98bd695c70c9419183b707822f1a4c0c32506462f245ec83bb17d925c66768359069e1164192832312e22f245ec898f07722bdc95b8b7e92e30c9c1928323065225c45e38981077e) (ReplayFast.packedGroup 6 0xba46d880bb153204ac71681910362009ca008e948a9b3d342a68c0f8d1a3d6a51fcf4d096e3d7438a80550a9a3d6c80293488a9b153438ac7151e8915362a68a29981e3d522a6c54d1c5a307476b8499270a1f5c8218e2d1dae05d48d8454d9e9a01542328c1d1dae126c24c842319c2337c25b8f5d0c4e4a54818850f0a1a3a542ba816b147e02ec05b8f2d1b62153429f93ad0d8a309479c839b084a1af43f780aa8a9b01542a68a9905d630d42a48a28986b36c42328ed70aae199423e85d7042604ac57f80df15251536054854d0cd128fe23284230c4e40c474a92950a1a143cac2805519c2337c45e85410a960ebc9d68a3f0d8a0e6c79c8c2585921d2c9a34c1d9e9a12cc25a8c1d1e8a3d549f58e2c983b108c25984b5096e3d147aa8f5d08ca189c81893ed1d29303e25a8f4c8e2b12cc7a6458d8b1a18dc38a922e97df0614a224b51809202d22cac25d0b2a17825a4c5f925c11e263c49448949703549598a411302415c01b8537149603d4099836b2b6e083c12280230dc6459a525c0d520ae0eac7b584d3098e4f5a520c6a72acd28b65168a4117d61e1460e4a418f061e545f94a2d8f221e3c3bf8bee945700f4a454111821e044405746298c521662406d03b101a5322503c7970cc92786058841b015d20a601b92990105203e018882908dd1f9e0b7808a8ef31b6438546c38fce203c8dc46bda45a40ccac8885c8c0b104c206872c873b06241ce452f80aa121a217c039030e0712049c35b069e29fc04985b70551071635786c306460ca4269810080e3071421790bd00e10fb69a78490833f0c9419183ec80e301ac192832300e214bc0cf83ed88960afc1f6419f93c2067c5258c5f18ae14bc503820b0b360c94633839b043a28544f58643078a2912297c06b0182067c5258c5700d60624192832318ce0e6c50a8a2f0c8629141e087371476115c645419f93c201ac0cf817d2465067e035819f0c0a317a038c9e100d60d6c1ac834f06ba01c41608c5f0a5e31640cf860598ee12d4ae6419f8a22067a297c52f140e27841608c5f057e319c1928323073628bc52082170b4a282463d8a3d0c0a2bea0cfc3250652067a297ca0713c20b0462f820b190a01cc614852f05ae22e4950452f990a188425b806b0d7a0d64361835d269e53c463584eb0ef231dc29784fd24ce332a297d165145614bc5164a07818201aa038c9e100d601c45258c5f01820c8c5034a4b862e01aa503ca072b6a2882038c06b062e01c40358119190901c60358071062e30a414e867918f50c5e0c3923280e319544f0806b0d7a1abc1ad8359069e016c153864b062e48cc063818b1f461d3c0078457236a466c0ed8779247618343018070862f27840358c5f0cfa322c22b8317117322e440443178c4246cc16b80c1062d27860358323292a120c63d89e10cf232124f0c06b0c7f0aec08c448385760a442db8240885f071421784830c7e1a543408693217a292c5a485b70056024c6428c8b0c4e4da425989e118d5024e193832301252d261ad834f055229fc63d4a4b86b60d641a7835d18a6312ca048c288c7f0714217863e8127417c163925b0126091a31fcc3709062d1c682863f281242f4631463f986e00ac24186af06b60d3c15484970e1a33f453f939d2092318a241c6c10d5e0d6c1a782a1184a18fc2418b471496170424b870d273a33f2525cd050c4e00ac2e886651496497403586af069e1d94385820d0b3611bc4289147011a4fac6314b4780564772241cc250c7e00ac1a7835b054201ac34a86810906125c5a38b4929ee35525a4d3eb217a32125a3c02b00d61af43578359069e189c92e85d10cca303c38583a7041a166c2378851228e02349f58c8a89071a4c340869500d61b0c1ae8b49168e33ac67386270906174497784e4968f09bc35786c309a62d1a5a4c6c10d5e0d3c19283230b821c3466f826f165e2ce45058b4d16a216ac1ba86e91182206c90083b307722d040f78aba8c7f0d3c1ad82a10d821abc361835d091e44e431f85c10e1a4e7467e8cdf1a6609bc25994cd16922d4427684c08c7f0d3c1ad82a100d642f431f8c6319e230d461f8fbc8c7f42f41a7835b054201ac31f8c35205e3ef462f8c3f8242312261ac02b0f8e1f14860902308de1f2c7dc463f869e0d6c150863f18d602e45054c25986e314c34a869318aa309461f84b32b9a30d2624c323065200e467d4c25869e0d741ac835b1896303e31389e0979f1c2c3084ae3864e0c8c01e824494ff0c9c191803b058e08fa52fc18b2805292e36187c386ba2e12264c32706521194a26442f806a01ac35786c3026e324a061c0c3095e419a0e2c1c5189e0c760398046838b292c63f804700d60304918806b064a0ca418e81c519450c765258c7f00d60c9418e8ce3073a347c0b684c8873b0c94191844b056e0fb218eca4b18fe0bc40158c2500d606ec04687d521a2212c2378a5f1a3e112c0b7831d064a0c8c4f489eb13da085c1ce836f00c210bc3e1883c94bf0c8c0b689e915c6279c10b830913c9292e03583250382340406381171946061c1348d1f073605c44f54269864a0c8c15e8268946f28fc51b83bb14e507fe192832903fd28c651e8a330766291a508c5ef0bf228423dac4b3247918fe3da8cf084d3112c1f6419f833e058a0ffc17f02b507160ce815a80e3)))) (q (q (ReplayFast.packedGroup 6 0x23463fd1fd273531ae3da8fb5189f01cc7b34c39989e3ec461c87b525a63ed47b34c4f828e19cc61c4c3f863a02dc82f4c39828e31ac7b38c391f66313c7d89409187d313e0a38c4f18d701cc3da4c399e6e3ecc61c831d0f6930e601881470f6a4b4c7b3820b204e3ebc466958f1f3527d601493f88f6b051c4fa8f9b0f6a31ac72480b91de63f4c6e549f58f6a31ac72480bb1ece051c61f8c6b1c9200e46e589f51f6231ac724802b028e12bc61c929523ba3eca61cc1470f6a31ac72480b91de615d46e589f51f6200ac25784ab09f630e4327933d21ea1cbc2cd81650fd711bc3f5851e987331ac72481470f6a015405d8f67012e1a047d985d10912132c61c4c6b9b96009c04687d510964bf46e546298422175c3144c63830e496a62bc0bb008d27d685e8e490f6a051c05d8c4e8f6b372c4fa87b498a7061c8ec4c4f8d1a3d9a4fac9f5095e313a4facc4f1f6227d47d981471a32345c023900100aa3e6c2598c5318aa1a147d74c55a002014417495552939314e0a38d191a2e0ae43428f371f5e40fc928884b294e3bca4fac14713ea19cc7d849f5828e12dc25184af1c92435c779924b1d5a18844fa480fa002015477847b598a6203c6e58c551c923d9c0a38027011a1f4481187d90f761ed47d986791f5e315c95086211e6e0abc15d85b70522447a62bc14705ae19749a78fb91f351ed60a3808d0fa2408c313900105d200fc02a87b51f3531564078f671aae314e4078f671b96051c7d886890ce61f3c7d9802b217a392482a8f37207e213c7c98d191a2e31468008fc72665203e0a3880f0d1a3ec2407cdcb101e3e6c8d78f3720be313e85e8e48901f313c7d78dcb028e0bc434086951f661f3c31385d124ba199485e8e4920be3cdc407859b0c921e643cb820d04aa0a8402a856d06aa122490e8a60989f1a4c0a34c3f8d263eba61bc4b31f4d3086163864c981f10b43e74b8389ca121254bd25f033a492ca4b8515271212cc25b8f9b1f662a6417691948a8b151490e4a738ef203fa14cc1790531290e00c80130101290652089812b6d1c563c8871491c71dfc3c2877d17e11c563c68c208c6f1dfc3c28b828a9b2a5c2d085a51c5d022e0458f4c884713642ae8b5927024ed2045c08b1eaa13f42b2854d08464da49c4802f005621ac7168db1227e43049cc91a722fa146c2358ed7148618dc7ad452198a21302238d27122223ad2055c0c105d2238a045c54d08e202ac79680c1017601cc7a68ed71c5a36c4013932b01563cb40458f5b08e2030405d8ed7093e3d7417480731b623d34716803f008a02d47a281b11d2a059c2bd904d213a1c52055cc0f01173d3404591fd10d615349c4408b811611c4017802b1c5a02dc6d8408b815638b49798521011502ae0558a731dad3096164928494e702e423840ab94e60b241608f3901563cb2539ca73031a3ce423880ab01763cb2055ca431e9a15d42388425016e36c4055854d27a9290e0bb8a4305923ce2539c4232509290e2118165250928fe02494f888e33d342388e2d005e15349f68e9524be3aac76b49f5805e14043db87d10fcd11c62388423031a4192238c42320ca060474a816508e23d742808f390a9a23f6310839b0d86219a376d4f9036214ac0299593016511c623886ed1c5a05d4290c5211dad1bb60b2842320c911c67a686ed1c5a11c4796842319c2337c47e8f5b0c4e3e8c1608015242a02849a3871d095a1b74625818d0e9d23f63768e2d08e23cb431986891ebe28fc61282bd1e7223f42bf8ed713ea415c80f49f58a9a569c9ba89f091fb15b447e86df14c123f621188fd13ea1c740c68752947f1534612856d057a3ce439d8a7313fa15fc76b95a726e91bb63768e95147e3d6c04787d10a9a43fa376ca3f011e47f44358f5b1e9a153426086891ebe1bb49c54a3f8846189c51f94710c9128fe2388f2d0e5e28fc15f8f39186e1d1436a8f5f187e3a5483c839b2a9a1e3c5214c3f88e23cb421192ce986f189c2118ce119be30fc74a903122ce1cfc61b4c3f947e11c479682bf1e72189c2118141073641e4479871d0e9e1d9404786690fa20b5c1584c3788e23cb451f862721024e3a51fc72f0c4e108c6708cdf242a23b44f386dd095a40c438e8c4b1d2a1d3c7af954d07c61e5450b452182de497c74a4471986e38b451f8ed70a9a00bc92f8e950a0205bc9b387d10faa1f5c3db884b2086186c21184710a42166c39786370c923d6a61bcc37147e3b5c211809d001e466a61bca3f1dae108c61f8c36989315fc8474c3f811230fc27d8165147e3b5c178808f0fa2312462781890595313e61f8a3f1dae337c67084231896143c25593470c9a1b740c4874e9897143428784ab0eca4d1c32686650e8a4c1a624c54d11963d6a61fca3f1dae30fc6248c4f1c5a312c7a64c4f88460bc40be818b095a3a5479c8627255e0e6c1668a14989728fc76b8c3f08460bc40448c4b0ae64cfa625ca1f095a189c1674c49947e3b5c2bf8f5f0d2a3d3261fc465091a23da61bd0671c5930d6232848c947f0bc42a68f4d008e22a4435886923fa48b49c28e2d147e00e47d694ad1e72446474a4c258a9a108c577809e981f303c7a64c1d8e924d1a514c0331f5915362a68a28947f05aca568e948e2b0ba48768a988a9b28fc76b8f4d096e3d7438a80550af6153479680732002) (q (ReplayFast.packedGroup 6 0x2d86832954496bf2d7c5b28b61183d2d3e1318ce0969b14645304b07960e2d342f88c06969b2d34583c5e90bea2d3a559c40d160e03b4559838508b201cc8314cb39ab2347439d8ad696132c2462e817718d12c260ba817919652c1e0ef81eb15671034559906d20e52ace2538e2c955f10348ca4aad955a2abc5838535161d2abe296852916112ab65578aad0a4e2aca6dbc05305c202b2677c0f511f23382676c38506460dac12b825319c303c4a6149db84ae276a54bd17d24e649c24d7ca970f6a26bc6db802b29ee051a54bc9af1c863b7c54b8dcb27d23d8a4d7c9af1c8632bc76f49af828e26bc14b8f691c863b7c6778ced19ba33824d7ce511d2a38d4792802d04ce3a6c7b1848b1ed216944d794c89d3711cc7288e431dbe33bc676927d091939460248e431dbe2a5c7284e959c863b7c51ac1871469390e72181469c9b18bc2564e43808e15d454b8e431b6e00ac9568e3526e205946544e438aea390c71a802f1b99390e0238575152e00cc257905f013a3c940b2803119512a5e54b8e43028e00bc54b80bd1dbe39262ba8dcd82ea32a254bcdcd0196051c6db8e35004e42ec97e936902ca05bc42584b51d3621b454b4dcd9b963d8c6db8e490172373476f4e499b6e00ac97e884b10da051c24793890ada12dc7b680b900aa47249218ede9c8f169413a87bc9c8702dc71a4e2d8946345a6e7c56921b93736015812b0ae245ca6e5cdb71a72051a6e2c821268936c6383888f0daa192267dd31702ea46825a4c033016e027a4f9c22d19f5163e4fd858f0d9627da4edc2530045163e4fd858f13ca31ac5a489fd13d21b846d8458f93f6239c6e289e925c2179c2f789ef13f20964453858f08fa11fc4f989f109e21b8c4ed8f6f0b8137163728db193e203d44ed84f12a5e27ca365c6cb0be61ba23adc65f0efe102437490a70eb536a630f9422995332a49b44c3b817630ec6e54c3d8b12478261dcdc5109e1eec05d8c3d1876051c6d88da904163de4acb867304ce0b5c6e88689063231443e74db1817636c26e2c61f0176051c6e2903f1b9a36a48ec85010302361a6e6c7b7108e02ec0a38d63029e37346d48db1857236c26e6cd63207e053a6e5cd57029d371625b84b31ba250f46e34db1987a30ec33986851ba231546e64a35946a011a6b0c6cd25c24b544604c47873612fc10588d726d9215e25c885688e3141c0c984b92b5a11c44458007188d357623284929aab16441094bd797ae0ecc5f64d498d7e1ae428b4d37805251da159c61f041618ec8ad82b293c7278c69b8f189a7f00c496645978042084c35f86b90b2e4bfa69dc6bf0d56134a5a1c5f10bd22d0a5b0c5f116c133f667e86e896bf17e42f785f316bd34de2d085a51db134ce3018928915f196c4574d2f9046008c240811d09d1348e32f88af865e1a7444ec8b111bd1a8634e88af113a230c2e586a10dd134863e7839b1d99347e10b808a984b06346124d17a0e6465406a8515255534261af835105412fbea048edc90c31b0c44341b38a224cb443881b317de4c8a282cd170a0a3e34a568ea90a023424776816b10c24c546e24bff84ea2ffa68bce4319f2390c89d85051f1a05d4776816f24be3aa2282cd171c863e1443085051b8921866848eed016e44c4685819102ca06044308ea89a371f5c82192049a3306748964d1795563e12686d3c92bbd342e9b880469a134a0c0234c37808a30da682c2ed016930962578c249a0342d446b82ac99fb4e8c34e48438f1a0edc21888432925233e38b873d119e432a2fbc5f7042e1e2267dc38328f933c69638ff8886f0c8c1c1836a886b08b4a354347886e0d1c21a4ceb83f61162673c6cd21624b82671c35306ca04fa670c6791ed9337e02a934f1826032a66bc26f04ee022a66ac5a9011518760dd861c850b0a149f34cd18d1a5692666c1d91a11332e2ba8f1699930adc9034cc5aa6e54e265fc3f9290522ce26488b28c5316cc3144269831609a265bc0d525b5012e0259586995f02f4a924cab8db254ba651c2bb27e131ae1be94868a8b046c2a24c0380d632fa5b9c0711a912a260c48fbe8e471c8c2564a6baaf6300a430c5710a0246c49b98b7310f9167606a92db1495108e25c8422829f053c0a343ed833a030445e414f863a373c2ce8ef71956167477b831d1b9e011c1f68e4d18d63eec1748a99032229ac24c84b50f6a06c47588861209a1f443ea901721a2053c00394ce94d70c746e783ed1c9a167477b8a890b3a0fb45358e4c98d716741f68e4d096e31ac43591fd227629ae535886098d712dc2ce88a91ded29ae1f68e4d0b3a3bdc0b291a9205a1ed22cec31d1b9e011c1f68e4d1a42347c060859d1f7649441748fb7269e391c7cf459d863a373c02383ed1c9a0304015859d0f6a4fa47d58f9e8b3b12dc1f68a6b1c990fb61f68847195d0fb61f68621096e328c83d8eb087db0c74023859d1dee031c6908d1f1f76314c79d925107da31aca1b43eda4a20ba41f64caf863a4bf46e74cab9fa63e7a2cec31d1b9e328c2ce8eb09947060402380bb022e3bdc65187c923f21ed2651c31d299a373a629c0c718a5326629487b48a4315942904c938946154a635c5a50b523eda627cfc726b6487a61cc04924fe02f488047b5828e30e43da8693189d30e661c8e49005e31ac7d987b5028e3ebc4668f9b0966) (ReplayFast.packedGroup 6 0x2d361c2806d140207e422f87a723ce2d3460492a917f63166257864898133024257864e969b28040fc91e70c662d34604c16501e2315c04d4b4d80da2d345b0c385255203d4559806d142228040fc845f0f4e1ea43538363044e08b4586806f16c12d3631982cc94030594353841115662804a4b8b4d23cd2fee0a7817702e23a225c6cbf70a322fea5b0c34301c203c41918ce10cb2129c254946316c12d365a68a01142201b40b2845f008e496ca3587aa969b0594036838528fa496c0234b0da73a18645b44b09a95e053a576cb4d14c928164d7817902e237fa500caf10d4e10440fa80b28a6b128c2aa45298a6a14a45028527140129b670387b48a5314a42968a6c8d4f0e140368459034a2acc0ef81eb292e07e40fa8a1101ea2bb48c686f70d4d2bc6508806d156603d41c2840f08b206940fc81f503be07ac37b918d292e1a9c576cd0b15e129d61c2907d19c21aac1094849882206e2353caed155a30241cd8c9e88af01648e341678f0e2c32042cb4f142101b60428c1f01da01b40a4c0f513e101b60b3806d029205940428ab3070a0c8c070949702c2077c25385110a262c2403989df10922d3c02984890921059e22b816501761a9a036c14908ae059403681670d4e07d45b441678292115c042806d02ce10fc0fa80f101c204dc6ae8a751a3a32840b68c7c94eb0e140d28ced1f120c52358ce0902e2392a353c0f1013511fe107824282931a9c0b2808515660e1423f86e529da181c2db8a7506c61ac437981490ea61eaca4c93cd292e07d48ec8af1a17a0d9c1b18c5902e231a20a4c165070a07e46ac8149161129d61c286a7010a390c22b838506460c542078a748d4f115c0b28ab3070a0c8c187829120fa03c4353809b1b96400a23fc4570646482423f861128d61f4c8ff820f20c111fe22b80851c5a307c18a445782ca0e14186830908fe4aa422b843f010a0e148ec907d28d604dc3538cb3054d115e1c292a9156601b4042847f087e077c22b8af1061204dc8ff8b8d19e205c41c28e09192e3162678c08500da31a47258cb3834a325e30885d5091d2e3623f8ab3061a10fc0ef8af102f205bc64b8cfa95e30594a4b447f82ca2acc57884a308fe03840b0447f95e212942508309061a0594042806d070a0c8c8f38b6923b253b483e946b24121aac3088b4f258a556c670847f0bc92bc6186816515660e1419190651b962c2453ad53d0349283e1e48d9a940738841e48e168caf28941de8a148bbf44a40a340858bbe1b9450180ed0db61b84036808503ea0c3c18686190c962b2c05d8b8d0a9a3354ae140858bbe1a9c042843f03be33ea143c14702e23afa042c287140603b407885df0dca1b6c37086a700da2acc1c283230cae1104042813e8caf52649e6949706be104c53a83090c32283c83282c1094a2da4aad8b0f0cae33c45784a0fa79a104c21081211b962c3c0398a0e94eb026c6e589ee850f07e42ef86a7070a0c8c09f81f9010a11042c44085850e0212501c3430bbf0e1483e80f50bbe0aec5c445df870a41f42ef81f508ae47fc5018ab301da077ca4b91d9087e0384078806d0ea229d417f83031a4206946508c7d02de32ca690c20f04be090c32c85bc94eb177c22b838520fa07d48ff8a0303be10fc0368d5b1a421bd40d28b4f14ea12a43344d5b9b6e2842690ca030cd629d653a8cfb9b6e069253acd5f1ab619f46a34a038522186430b82391c5a0c5229aca7514d214d4501416782ce5794704416782ce3abc0b98e8682cf05b40b38ef4988716dc30c4b0f961a1e2c3be8b0e961b2c4c3c78b0c96d32da477a816b1d5d2da60bb81711d0d195e69092e90cad29de7438c431de9283e78e8df51cea33ec2ba8fe88bbf0e14155c073027d01b62f3946d141e07d453b806d05560d0c2ef838527b1177e2f3939d21224e82155ca0f14ee0e14721939d274201b42d980f10686038418385e701ea0c8c1558b69219e177a5b4c5db0c4e284433442ab8dea16cc183830d03ea0aac453862706be4f348b7900f01922da426891450d89390e0fa93d89c6b193ca9f92789813155c55687b480df01bc6ac4b6189a21cb43624a118de6104c0d24a0f942201b453b831516c208e45078c089423302453b8a111c5b103c37a8261034930266048a229b97104421f949723cd35660fc813e981329dc5b0806d0bce0e141918227047227249ce8b5f0dea2d3c670847f0bc2178c316955a94ef01b4147821f00da08cc1878b61070a0c8c21f901514ed2d86036838506462d841478c09087e405460685e7092d30265b08c0900d930362f485f318193026147821e96c330245b08c1f80ee403a5b0cc090b3601b42f38b61044e2d7c5b28ce100de11fc2484b658b3617cc5b24b6180da00f4036859b0486083c5b08c1f279a0d8cab24c1f8b360c8c83086f516bd30262cd939c96c3166c9ce85e7054f04dc24b406d870a41f4355946b29da179c5b08d59070a41f4355946b29da179c18782a700da01ec60f8c07981217bc6034c1f8bd22962036c385054e01b42f08465183d35665af85e108ca4e7423f8c1fa58a33825b0c0f101da0e14a76946b01c20c8ca3f907d0d4e2d844ed8b5f169f09745a74b6186be2d8480a828708ca179c24989a10bd2268a5b0cb5f04c212a4250864916c20c345b285f312a92d964a185f51391))) (q (ReplayFast.packedGroup 6 0x299e1748285052240040598319001e0064a1f4a658162014418a95552b8d298e4f282f913d929163cb93448e130e343844a1b871a1ea43bc4867882647ca42cc45d28de10340af46c188364702344c41b2b51169e36883c1063d10be36c8dd2873b0c8c03383d906ca0da45539160820f070c0838194869b055c86a4269823a4ec212fc889103d073e05d9054833f03ec07f833f031d042626c849d09361594084882f0b4d042626c849b10b2073a050c0a100e22dcc30b81091ac631c2084c0a100e22dcc30b8109028e42ec0b2819f02ea300a084c179014201c450d8c4500565752055c6210976219a050c0ab13c602ac12f814704d218cc30b86c10d5e042415e85c319b616a40508c9b0c2e0af4601818d02d62b42050c3250652061462b816109460282134c61704d2278a12fc0ab0c66097c084821d19b5042630b86c10d5e00ec15c81090b7a554a12fc9e30157185c03590bd0ce610bc642868918be0e74633868518f60a4412f87350156322a12fc617217a286c614861f0d12317c015868518f60a4412f834c8d13185c03590bd0c3e286c614802b0b5240fc10e834d1096319c344872f10da112c6458c49276e31da217c42f00d528e6252809c843b082c2d4861f207e34fc10e884f077636a250dc0730c2d278e85e8c7093b731c41398d2a924706745514833864a0ca428893e090071254548461799ea01c42c8c633008d11fe471871517e910ce02a94f287b701c4695425f8b362b8a0efc37519cd03c61d9843280db28e41d98a4480cf019c80780e080cf04dc036833f00cd021658185f9157501d653a8ee480cf01b403a825f0dca0f641ed83dd01ea03c4033808481e311a4254821e810b0214070c0f51245021612f838501c203c4011859103be1b9456680770b8201d44f1806d07ba1eac042861683bf01b419f81de82cf11fc0b38b0a88ff1e3c3c58b12887b1cb48b341df80da0f6c1c2825f01c20c8c1ee83d90dca01d407a80f100e6118421e806780ce077a21ec35f06c611fc6aa8022880b1444672407583f201d42c4421f8942193c2e1409b881e0c1c230407581ea278c03683d907961dec3d08ab500ea026c37a8b27173e2e6c5bb8b9918d6101432d9479117d026e03a8ab50f4201b421e877b01ea278c1ec83cb07620694125821f00b62c9c5cf8b9b16ee31ac1be85f90e261b2420288bf118e2304863880310f60cbca44827c80eb07e41c2813f070a01b421e8323202a03d403a8a6300da0f6c1ec807504be03840788385143608cc21e832314ca2ad43d0877b03f203d437283cb07ba0ec404d81a508fe276a04dc09b1586299c5ee84050cb642bc419934c958705ac0b78c5c956b01b41ee80f507b22e72532c38500da0f741e583db07b2278c3bd87a1158e2b5456b8ad90d921c5c2028a65117e431c19789ff0cb62b0c7168ad294cb2b545868ab51596286e03d8d5888ff518c23f49e393c61ea48ff49e380da03d412f8b4d07b60f74536454d88260e9a23fc469094238d42e1436788261e7c230425f81ea097a155c03706cd097e03683d907b60f741c283231436248c0fa89e304be29942a6847f08c1097e4f1806d07b20f6c07882ab014612844918a1b067e097c187861515d9278e1558923017601b41ed8a1b07ba278c536cb8d15f9278e49181f5070a04fc1c2892303ea01b41ec83db01e20aac05184a30a9a11843d4825f14da0f2c6728a1b067e01d49ce8acb2546278c0b58eca94db286c5fc454d887a1622155c06d07b20aac5cb447f8f5211fa155c25f00da0cfc155854d070a248c56681f51436097c5598a6d0c312bb650d806d08720c3c0d28b4f0c25026e019809a959b07d45b042ab924607d41c282ab124607d412f808915670c7406540ad8822103c0564a6da7fa01b2532cacd173a14645ca4a1b983e248e03683d9143514a6253802288ff186480a860e843f07e410f4367850611fa12bc2571c1205d4743428786ce54f212fc06d07b20f74325425782d605bc70e42539ade38f413a8e2483bf2bb44f84149894212a432840c980a602ba037c53529ea1552036c06d070a01bc1af845903ea0324129825719dd03261c2806d00de0d7c22c81eb03be07d40fc845b156603d4191814912461b84a3e879b041e03c4070949704be26bc1438a650a520324a318059004529960b88ea0850f525c29a90651409097e1af8459026e077c0f59497041e116c3d2879b03ea07e41b3825f14c2008c94882630cd6032453285570a6a44e483286bb0ea6123c62193a1050e1ac4340953094cb04dca4b8a6d26e2123c30b93a119a23f72064c525019214a2530c8ef05ea23aa12fc35f06ce097c47c93628807100c8664923870a01b4037835f08b207d407a8a65070a01b4037835f08b207e407a81f514c214640a4c06d00de0e141af845903ea07ac0a446a79246008a037c0ed00de1a9c208836315e20c8c603910902920e1409f8067016902b602480ac9813197c9af4c0780da03b403780f508be07d44f8489d8c72227434c4b6180ea04fa5a6c60728d92c362fc948c94eb158c2af8ee280df1a9c2088ab302ca525c0374a01981a301a037ca0103f205948f38b4d0952129403780a3001e004c670406f940201b40fc8165169a1294254838523ce1a9c9548b6120ca29d40fc845f0f5201bc0338d091619) (q (ReplayFast.packedGroup 6 0x1f3c282845f084a15ec2c4898e82e71f3c45d8f111242399c017817301221f54425892116b2399a490c92118ae253c4908fed0942005404f898d20aa0af47a9821d0f9d26360238921929e22ec788801512423e8c7d68c29131a1412490c0bb1176253c788850518ce0b2404b87cf08be10944904c678a0a253c45d8f11184a308e3e7845f184530a62508015013e02747d1945692f725a41dd897a927f24fc2fc89c8931b32543e7494f802a253c2828b8d129e2634282494b929625341dd895a931b128400a801b017602bc058809f013a0bfc69382bd11ea23cc3e783b70ea22412487c995121e13c44c64bef8942005404f83df0139253e3408c670d1a22ec035846517de3c1c7ed894f1d36359a5f7d5bb0382253e45d82f100d61a046338c2908be1f3c3498bef084a3a6c4a74bef9e3a2fbc7914e9b91760bc4035868118ce30a422f87cf084a23d404b892182ee24826b3c2f1117612a42508c290c9a117c2cd8c69129d319e2548d6691773a6c05c8ea91d3642f402384a90a0a399c3498e751d5a16dc250864919163234633801500423ac4133824508d24264390871b0dc2090c3e7801f0d020be473d866901520bb484d8ce71176383a758d0bd08ca3a6c72e80bd1afe0114015920a9d5b42f474d8465017a35fc0158ea9008e39746468c8b0a0a12a42508e33205e1f1c860846f0b3619343248c0d05953aa60608e9a9d4b01ccaa14e9b894242f474d90671ccd3a6e2509067217a3a2c74d846708ca3a9473784e30aca13642c089b49d4b42f474592811afd3a6e25084651cba469c6ef4e8b88ca016c7454d67a422359a74ac4651d17123c47b4e898d261a047fd4e879fd219ec7f749b1935a26c4233846509e613b448993cb135539362878e4c846f089c11b80229d0b0d548624af3809e55ba4b8c97107660f045794e83909621b4ad94c7b8ae655e2455ce7f2519215e2b38856914703f445180f88c6300f419f82c5031218c224cc5b70b3639842b6846b109a212c821886d115635e40398e3d18f638749db88a91cd2126428e81652352095a63dcc7d18f633743408e7291573984235884d2086212c43688ab1cea15b402d802b092e3a0c70e8ca11d0232a4734925f0d613a0e015856d278604ac8b98e56915731f463d867d1ce622ac70e8cdd1af200ac74182c50d2a046471e48ab8ada06ec9db93ff1cd21264455851d1c96506c12b4e839c961cdc6598e6924be382435895b89d0300aca694e7f86520374a094cb389fa32ca73ec68f0a09394667288a70cc9300637a86f127412ea63d28708974f15b45fb4a598a1a504a40ec50f28251bae3758a0a8d3f1a7c5d3877f17451bee52c85f114151bae2fc8a5a8d3f1e0c3c78ba88afb1bec2be8c0086631e141b78431108220f440e90c706621a7c37545e38bc2178c2c98e438ede19a2642c0ff190a51aa71ad0bd1ad930be1c78c2e9c0f10440ec84589bf7103c1838dd383ea45826e5c7210ea536a68e8801d2565364e1be837516693606089810f0ab11a261c5840f0d120dac0898558969b104420780b2863f0c0c5a6425f863e097c8034d5f8f1a0be42184d5d823657626adc64321593566a84911293e70f9c4f94d2787aa0d32690c3890612116a684c1eb22c133ee1c4830908b133d61fd843099e30e041ec8458955b07bc0f18aac99df4a442444ceda53e02d21b9c3732909339e1c083d908b5098637a826106d5339633282610cd1336e2ca85e108d2008a66ac6270cc9334639f86489737168466a482f905e2e6a3dfc7bf1b1532ce2b093f499431d2419f82c5283130be12a86888f7f1efc85b4c2d8d0236123dfc1791b0e30b43df82c51d4a360a3dfc1791b0e30b43df8c2e993f19e46c84c2f985e192a100c1a70401325e19f91d518bd30be3a48d93193e1d2408c8d910cfa364a616cc2f185a363c6508c971b0a19cc9288d909943363c3428d8c993f1a546c24c978d1a363a648c44f1891323e0d08d268c7b18f432084ac990b574c07d4c7787020e241224c6984160be43de4c29895212841648c2898cf3034162814898bf0b145154c5d831a5112614cc0d0c9d307e39f874522cd30363a1874b22cd301e015933094bf02e452f4bf986be0d4415447eb8c9e1934397859b0fd5086e2d2821a97eb152c9f94bdd909a212c821886d2962146a5cfc02925b92e762af84fd27a52e6e43793b69733571c18c4b97809e122c0414b958d261a144d792d3029d2e3605d8fa296ef125ca054b61a49606740bd80c121dd1dce3cf8772969b0e2412a82a0964f136c2444afdaa6e32ea2c6c6cf0b192bb64f081b895af2b5c742405980b2176c2434ad795ae39fc57686931d0d2bc639d92d725f92bb65788ad71cfe2bb47444af1964e2bc473e940915fa3a2a578ce8515e22c9e85e8dfa95e32bc474484af15fa3a2cadd8e83252a2bf47458af11d122c4e31385d10cca1c9446680552392152626585490a2d2bf656b8e7f0d023a12578cad71cfe2bb63468e8495af2b5c0398d8095af040c6fd8e851922323c56b8e8901762bb473e8685043a19cc7438e811d160af462a4aed95ae3a240818dfb01763a146488c8f057219cc74582e914c92b5e0818d631bf52b560169253250d2b4ea2e80ae95a300bc566c16f0a024dca561c497279d2ad63a186c494eb189c2c1916f0b11) (ReplayFast.packedGroup 6 0x13c427789c09243128400a809d17de3422477c46708ca46721ccc39902e6265a462c1731dba2762385c4a9094211a438586d70462193c2de48c392aa256a45dc65d1fed227644e8ea5053a3a5245bc63911fd227617888eb120a22dc1a5c90318d617e445f90c706963a2c13e434b82e61dec234846506960934127889d11de2404483887f0caa4d3245bc2f1191a09ee74a85e711d6005400d805b0102181c30088ff12021b3c31c827b042e23b447888b7042a51aa45bc3d907a223d4479837707f2210a13dd33b04f522762348465049a093c477900d12010df60b9877b134a25f44b583bb03bd09f61be827c90630f041db8966905b0ddc41688410f7220c44c2827d84fa428c63547b986ee1ee2418c3770696093c6af83b7130520b6461880118d609f412789ce8f730fe41db8d5e8ee7179c0b9877b08d2119443f85fb0caa268444e832e8e2b0fe41db84308e1711a449044098812348a13fc35d04fd0d8e20983628c5718ac668410787fa041a37ec4af296918d60398c3a8c0b1e1438a45ad89723722070c1f501c1162e01c955e850b0bac142449f8daa2ea221fc4cb17e905ce3978172887b32bcad04403836e562209cc13910610d9e80b93028613128c62542ff80a645e213fc35524e905b614b8634801705b400541f38376127a0f5c46908ca34ca0b9c1490f0e07cc0a48edd04fe0bfc20981eb06ce22ec201845f08c20d4c1c4843d0612016c0238d6702e60b24065443d88d211942f3898f0bc2273a201c27f1206052413f81f3061a2d921b3c27f03e60d9c183890286cf09fc0f981491dba0bfc20981eb08c20e044ba838b123a117c1d88d6728ae0f3449389850e2e0dcc40c882d080624bc0548172861309fc0f981491dba0bfc20981eb08c20e044ba838b123a0e244b1836d08be0ec417a824d04fa1ffc40d837285ff1e1c4eb427f83e60e3437881eb1dba11a4232827f0c0a11741ac835f0826103474d916723fe25e44c385e50d8e1b5c1dd89a920b60bfa13fc1f3071a07ac76e84a9076209fc61a905b0c02181c8ff870b0d8e1aa417f841306ce1f6c3b942ff928e274c4e689790c720dc412fc21704bd09fe76e89a911ee07ac0f9838d06ce07e6186895083e73b7c1cc81f312d21b440a48989186a416c30385e70c0224e44c8899306e2085c12786390b1616b433f86fc83e747fc76f41eb83d60e6421e8ed7131507ae21e81eb03e63b5c00f801503f203ea0f5c43d1dba129c233846503d60d841ac8413082210341b1843b138a261c49985550db613ac4bc89bf077632620f5c1eb02921e2c4a941eb83d610f41c6845b07be339c75841eb8292005400d846505fe09fc6fc80c7061207ac03e848f0f710bfe0a48edd132a10fc21e838d05fe4d943b942ff887a12a42508465118a0bfc33388b70c9210f4462830908963ab416948c5918a24924cac78b1389231621e91ff11892496225843d071a51ac49281eb14e52496225843d28d63ac221ec43d0f0e0522402c80503e607ec47348058042005400d801f124a07bca30443d873226540a4843d10093b760a48edd1de910f60fd890286c712a42538363081a10f277ac77f0efa275276ec1491dae1df44d94399884205241cc8edd13663b5e2338ed69de70f544694ef18dbe3bb623384d29dbf0e640a448c580420054462824692bb119c232895c9dbb1e340a44ed98dca170a76bc6d909a53ad623486d70b853ac60a48015003e03e408081f9085e2012756c021002a0e34aae4ea987ba411a74dc4a91cf3103caa54a73802a007c53949558c7225526fcc4a1002a027418680a29acf256c5b2c78712b109fe250801504fd04b60968934927f2d9449f4c8d802a006c232951d2a8509fe05181ef013d09ee13f834904f5322e00a801f01fd319e36f84d2984712a425086090c91303634a8146938f105c05a499989e224224b1c9450f0e250a4aec54309c5255e4e785f3138d2536379871b22cd169e1b785a692431b5c2e048c5918a08fa45dc9630f0e2592302c4a9094e0e34302845c900b20144e08787138520163c5878f13a91ee64cf878b134d124e24987850f22275a249c9990efe26521ccc399132e1e1c4ca43998f221e344ea417392061e1c4824149829220140b98d671176319a0b9c399005e05cc25484a10c9a166c3dc8ab10733124c2f388051ace05240b98921117612a425084671c46322c6468d7f1cf200ac326864f0b3642cc60687110e421c6c3e7846f1096308c4a8894d12ba21b417885fd07324f0c457895698cf3fb46fc8fd31e41124e249817312a1124e23281490925201685e8c6702e6248401080151d36166c2d085a91cea20147194e9b924205246bf802b08de214404389211ace05246bf802b1176018c7114c6782e6052449088bb18cd359e2328921192b42f472e4c67819623b262bc4d5253930a69169033272d308e28281731176308a0a4d0bd02912d664d284ed133923ee48884f3134923962338465120613cc27688e5279623ea0a4c9211176388c2b881731176119c18e8589135a134c36f86e3029105ce85e89211176119472e81731c46399c9e18fd310d635fc860846d006238cc162831c931f17bc2f88942931b09642f24173a17a05ca4a7c5c70fb505ce45d892102e611947118e5d129e01cc7e98d7e929f24840b988bb1c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ec1e889a702fa26940b987a913121e744d4871307fe15544b587050bce0be43bd855b02da12a401080150036007c23283b1078651ac12f89510d4e08e404b89a10c2618e43b9866912c2197c2048e770d163f622aac3770da20f048448d5e87a305f44d28015003e2a0c76b938301fd05f649d816d0042005437c85f90aaa18644d083d1134e05f40a487910efe26244d481fb08263aa42f6c96b048a347a0bec77b0f32523c4d4827b117e05f44d143d1934217e425484a10e5e05cc63586390c92232484a85ed0f4226242fb87b912d625444be83d111a517b64d4827b059e268c32d8ff68aab15540b6814902e61e443bf89a7131226a436e81fb082625341a780a105e211822aac93b0ef615544c487a70f42269c4d486c918d61c4c45f88c1218e21ec4ff8961081e05b418389a70bda164439e45ed934e05b40fd84a90942008400a801b003e0ec46e98ceb01060e04065896b008e0f1432780970d4d155649d8555134e1776778899a8aab108437c846908ce1cbc63587ad119242543dc897d20fe1b8c4cd44eb88ce3b3a10fc5e708d2119435786dd043e0b52269c6d5129a0d3ca2f443586460fc637086c487cb1c6c36a922a87b324cc778891286bb11a42328c09065e257c32a865b10fe25ca1a3c14706ba0d1a1cec3b3112e051c1aec14f107a19cc864434b8dbe25320b6c16d08ce319c47c42d588d2119c16a893f0dea09ec36e908284f711a423282cf0bb9062e292852d0a4e24c427589bc82db05b41a5417d9136196c2f6416d831651b40be816d04f624121a5c17d06950c7e23386e709a50b4611c843484bf12a425086492552193a0bec905031605b412f8381113a12a42508a61081e23b467883d92552192445b817d029e23cc1de88e701ee23e20bec4a1002a41cc168817d0139062e48281730ef6062c1ae85e7120623c40ef88ed11e2241400d831f077623cc69380ae869705b4475834b12090d760b68c8c863f241447883c511cd0b564c789410bf2273a0c5c16d03160b5436b80150036020403e86070b890b560c595430c0e23da0c5c18b02da008400a824509521284324889d05aa0c7c79742d582da0d720c5c16d0042005412284a9094219240c583b1113a097c1c690d3118a1ea447682d1013a333416a835d91d623c410b88fe85ab12a4250864905aa0c7e45b890485ab129c2aa801b0042005400f8f57120e518429688e8859f12a400a801b003e11946728cdb0cc9097e47582f911e9062e0b680150036119474a8081091a181c482860111d623c447f88b712020dc4368825e82db2414167816d031623b210fc9290e15062e11888b682db05b41678633113a062c16a88ec831705b41678633113a128400a82cd013d05b61678633120a11a40b686af0b8622da0b6c16d12720c7c12a889d07120a8c20780150036062c305895500fd062e48288b7059d05b6167890502da182445b416d843e0b3c319890502e624e412a889d08d211943d687b3201a10740c5832506ba0d3c35783f105460a842e1860f00f625741ce806b02da16a448c439d8036076c057418b873a0d541f2821f07de24e448281730f5a10743d982cf0c66006c057854703150f961678633113a2394476439d9272095444e82a3054224140b9895b059e24e400a801b15a6182c45b421f859e087c1ce83e50c6608b444e84a1002a20c221ac4691db1087e2548469118608cc372821e873b0e0c19182cf0c6624e412a889d0942005400d822d086a0a8416a91a7013a03b403f839d081e33c21cec90502e624e43d687b3083a24942c142cf8952128440286490c9e0b3c1ce838325510e7625084a9100a24140b9839d0c9218243d682cf11a618341678147113a26bc48284a9094220143248609073a246c49c81730f5a1074327859b12b6255c233801b059602bc8cc895511de1d8485991fb121e2e54634808a92370c8c19280710c1a051a167c939120a05cc1ce84a90942201432486090f5a10742328469201a1ecc327895b12ae1dec12a889d00360ec4057919911de1d8416788cf07e20c944aa890311e2246c0ef48cf88d2119c1919040859f151c164859b04ce00542338ef3059e0a8c150860b21664e1c038816d21ca31c2167c3e5125e076c1d881730ef60d541c781b90282243c47983f9119d062e44e88e5059e0fc40c2818b03712016476889d12ae20142508015059e063404e48e5894200541ea8831813a0b3a402c957113a0b34476460d906225ea1cec93904aa22744ab83890546179c18f840f120a05cc3bd84a90942005400d860d0c92193c611860b120601fc1ce88f1100a0ec41e68d610e2e23ca402c40f002a006c03f89210595183612a838905460c7c20784a1002a006c4b1809d17de24840b2845900fe201430688e492c70b3c476495792ae08c4476495b8de21bcc3d6495789521284324889d008d2556254801b015e46649088c2e923717bc4dc84f1123524664e4891909e226da385c9570bd217bc4e446098c121c2a4a3c46908ca263249cc01b01612496379801b003e1194246848f124a453c03d85470a86047a492c4650f661834246491786aa0d941544913922626ac27789ac922b245449289b509e626ea48ac917123a13b448a4933894e119c23284e32272046c2aa44eb88ce119408d84ea925f1b443648974924b) (ReplayFast.packedGroup 6 0x50c1ec40a38036005400f82cf1de203ec062832f01460c8c0b6809702920d5c19c81f8829305b419793830146025c1f381f1031e03144f986e10646129c23292a9127e052460f8dcb2a9e06c42c14149a412331c6a38d350eee31f2062c32f00364e0c0518ef1059e050c0b68015003e052407d81f10602124a051c01f0146006c16780151de203ea051c32f01ee028c3d3898b01461e8c197816d03e20fa40b2801b08ca031418e848e818b0c8c00d816d095212842328c1f0c9a0d5c2cd94ed241e16dc119849105aa331c68e8499084a031467f432f80360b3c00a801f1de203fa180c3e12789028e051816c85ef0b3c07c4143828626041a542d188ca123a167c16d04f7119410f4143803605b42328143043f01dc24741438de61c6c0a18c8a83ff30d400d41f988d2119c60f910d05a507ae36885a703974e9439e41c9a44e051a0bec35906c5050e2348467086903d617b8cf4814707c42c4401b8146262407a899f02da1e540a481430f5e26a41ff801b05f20bdc49d896112a2134ca4089f312fa25ac054871907a20dbc496832f038e201a00dc0f5133e028c4c487950292050c3d787b10daa26a41ff915508d2008400a84670036007c0508c1f221a1b14388872112fa0e744b5817d068e0ed435380ed07b105f601080150036007c0e481cb0d4e03b44884143814603d44cf89890f2a05248aa84a9094211a4010801508ce006c00f8143134e1ecc0be81f903d618cc32486090dae24ec83f86c506ee25f438883b70e2a20fc43d873d0da2266c28c896b01ee1a9a0f5c1f9014603d44cf89890f2a05240a187b3134e11a423381eb0c121b5c2de8eb5127641fc2f385fb042a0ddc4be89a30e2a093ca33884083d707e40a180a301ea267c4c4879502921ecc4d38469004200542338465134218e40f5893b06ee17d402381ff134640344b083fb108625f483f86db0dfe17b20ffc9a1127617d40b684a90b8e184c4a8830112c2199c45d41eb8286269c31c81f9014603d44cf89890f2a05243d9816d03d6268c2f48047060a2584a48865d113622b434c41f98286028c07a899f13121e540a487b3094212a417882f912761824324804682fb028c07a899f13121e540a487b3134e128425480a105f224ec30489a10c9218e45b9414382fa0284178814282fb028c4c480f5133e1e540a48797134a45542348467129a307c88686e1043e25ac16792e1119242541d98b09112d050e07a899f014626243ca81490f2e2694234846506460c941a7835b0d5e02844b5897d05f20bdc1d9893b12c22544204900d214208541518c5b0c1d028e07a899f02da008400a801b003e05f40fc80a308261e6c0a4827b064a0d3c050897d08c2116c34a81e303de07fc64d892d02861a9a051c9a903f205f407a899f02da1e0c0a487a5134a028c16883591ba613cc48842d182fa26a407a899f0f0605243d289a509520b441be89610cd2197c17a893b12a210244a389f3134625ac12892e1117e226c86385cb0d4630221bec17d03f203d44cf87830292028c3d2837c814705b4250801507c60f843a4844f01462aca168c17d135203d44cf81f905a20f34269c46908ca195432d887f13450f363c181490f4a12a4234846706fa44349088d0686fb05b46fd88fa85a305f44d480f5133e1e0c0a481f909522584334865f1a0e307c023427b8f3625340a486d50f1e26920bec9a702e609ec3cf80f5133e23ec0be84652942266a0fcc1f902d90b3e469897c82fb269c0b9827b0f3e03d40be427b81ea129c4998551133a09ec4d189a9133e149c0b684a90cca196c7f084ef0af624440fa8f1484f726a44cf8933133a149c2538551134e05b425484a102fa09ec2fd89a10c9218e47ef84ef0af624440fa8f1282fb2d644cf40f582fa0b3c4d282d106fa0dfc1ba891112d603d44cd437d934a26a43bf8149081205b42698989061e07ec3d38389134e1b2437488bf218e27fc4b0840f08b2254467883cd06f9134e4d289a90efe052421085dd0f590f461d9896b13e62542168c17d059e269420483d10ef61e643d089a713121b241bd86e91182206c26982d107060e3c4b5891107820dca269c16d06162542204c46908ca179c2f7892913450b4616789a502fa0f443d0898906f61e644d386c90ef6266c26985e70dd2231c45882d1134218e420442d1859e26940be83d10f32269c36487a113120dec3bd85e70dd2230443d846908ce1b8c83f897d0e2e0edc39e863312a20b441be44d3934e1b2425484a108d2119449489a30bde1ba445f88c71136222426989a10dc641ac2e082310c9d134e23284691252268c31c9491200e258410a85cc881311a423285e70c1e40344a389610caa0bdc34c43d182da05243c88989061e07ec1c49092859f0b3c4d4879d02e6134c4d342cf82fa0e4416789a70f4640a2167c17d03d6268c32d855b0e5e05cc3be87130c121ea44d089890c721b3c2f483ff269a236c46f887910f622c4803873d0d2e00c41e18ca882fb156c232893b02fa26941e889a702e61dec3d4879d131226a41bb82f90e260ffc204827b059e268c32d85f1049e22bc9a68fd52b66237446f886b100222c48608279207e1a62204c17d134a0f444d381730f5226243ce89a907fe1c4c49d82f906ee1dec2048d5f107a431c4ff832f12c2196c3b989a28813)) (q (ReplayFast.packedGroup 6 0x14f428f875702ca28e4334439d802a012499b92c287330e6c1058d00863f1a4c04542cd8a2206c48c2425d84ba00cc1cc82cd1f5a011a166c31f04ba0e64166804706eb005489884af2072056421542cd863e09741cc8c3f059a0e6412e918f187e00cc024848d20490b3603582cd095e011a166c015231e4bb401991311f8e2d24166862724224b0c14f92b50b2e1b0212ec01507320c7c0048047095e417c31390391b2a13ec018856d04ba3664164940302ca0dd212ed05f1b2a00c4257818b04b90e6618f8047001202dc1ce8c2507310e7600a84af2516367c9db886b2182060492d931f1b290e6600a8009016e366425790391b3612cc56b839b2b9a3654a0482c709222dd41bec72b07590dd627d8627186601ac3f5855f1b4a0c246cf437389fa157c28f431f863e1a34ae443638ada4dca197c6791dcd0c7e1b1952100120c7c6cd8ee11e0a3c0c82f8ed3222e140427e8ad7147e3bfa18fc31f0d023ba419780751dca578cad9431fab9a0c7a1b1c009016e43846cb435d9a062b5a1acc4cf28250d2e14d9468868f371466a418b82e20d9c423887d08de147c2cd818a865f12bc77580391f5a02744d7816501561bb456b40ab8c4214041cd86c301550c7e76d905f1e3d0c0637a9268813f52cc00780bb18aa027c252921085ef234c67442cfa52e156213dc79b268909de3b28e5084cb4ad467641ff83fe328a10fc2b905d202ec532405b8056016c43588692182408c23792bd1f7103ce01d84af0582470c148940920e903c6105861f2622565a004c02b2b1e03cc78082651da600247d28e16801303cc78080f10012099476994c110a252cc043803f207503ce13e80f31e0603c400482651da601ac65d82cf057a087477740f381e2002465d806b05820b3a078cf05043e00261328ed31dc209bc0148cb9196a016c13b8e1701964d0c07991150fb204bc004803f102e1fe43dd821901620b5c15682fb0d2a0fe407842779dc209dc13d8627095e09947698ee104de301c2cd86490e5e15b45ee92fc85ab1ab428b42d198be06fc8a9426584ca09f685e8e1684cb01ac13e821f04ca3c1213ec27d05a23c04a04827b84f63c12168c6931dc10b3e05d8c5484fb3c0c3468ee084f71a0477042778d1a3c0a132c2e915fa02ec15c8a6484bb512c56b421f84ba02ec10f425d8caa280c25b8c7f2249087e1e486731aae3c0a10bc073141e368a0ffc62709060ba415d82910cd20c4c38d8ca50f3642620efc0bd23ad071e0bd9496837f09642ff88a6837b06f40e381c3037e2a020c6c6e3239d062e3978c5882e7147c397934682db0eec1dc89fc82931f3c60689ae8287005412e8263004503ee2fd88a6818b00548f98723074d028e9ce88a7274100860268264803f335c7c3827704ea3caa00ac0a3094212a400a86490189006e25995b31e6a11e200ac469002a1b8c233801f20fe07fc2f380a300420e64232801b059e123c30586070bfa016c3d9895d01f605240a1827b12850526010890e82870be441640fb8146087a00fc1ff014600841cc81490f59005605180210732256c0ff801b0c0e1ecc3d68143119e1d8c00d82cf02da005400f80fb03e2160a0a1c01f00360b3c00a80fe825b578c9db40218036050c00a801f063e0bdc25084a90146050c13e86e30c92077c18f818b02e6006c10b87ab082605b40b290bb05a2230c010830f060e4dec0a788d31295008600a802105a2091c0b681ef05aa11240c68e2f025a25644a98079054213cc671890a85ab05b42328dd303f242fc48a42d182da0c341ef93da84fb3bb40a142179dae050a0c5c1df0286028c25484a7004200544e1827d13aa1b641c6801b0ef22a6c329879f0e1a0c7c4e88945126627642a886650c0e25dc122818b0cb6272c10b8f5884fb028c0ef89c308ce119416889bd279609f2168c1df014613b44e1427d89e6247a0efc143063e077a13dc9991279077e05181431436006c232816d091e01e4167827b02e624bc3bd87a103be25e4486893712ea1c4c58684f1117e25bc863854506ba102c49541df8146050c50d801b08ca05b4246848f00b601e413d81730f42179c0ef82d105e20c1c186894912b224d4126827c83bf05cc3bd892f059e077c4eb891d0e260dcc3e088d50e7a18e427589c883bf05cc3bd8465091a179c0ef42d18146050c50d801b08ca05b4246848f00f209ec0b9877b125e179c16781fb07620f140fc90bf05aa0dd416842d582da028c25484a1124e256427580970c922aca168c6e91182206c19982d509e20b4448442d5927a0b4610b84eb123109ee232816d091a123c03c85e7059e286c0fd846713aa247c4bb8d9309e21b344de895d2272138c46289d906aa0d84292877b0eb6259418381df0762116210fc9bd13aa13c448f414384f6050c05189b3043e05ca13dc14301461e7c0b989b284bf104c1c6879f08b9087e3d089b082fb0954333414388ca006c24680c5028605b4051801b059e07ec25484a1002a007c324864f0b6a0c340be8cf101fd050e00d816d04f6050c4d841f986aa468a0a1c0a3002a007c07f86f102da12a42538015003e0c8c36d91670e5a0f2c07d81ef071a05b40108015003e29c407f86db04be51ac0a1836308b20c3c18687d28293181c00d414388d2181c2de40c580360c7416840a3803605b4232821f0146) (q (ReplayFast.packedGroup 6 0x1aca0480470572027a02dc1811d4d0016004801b000a016c30483c90c7a12cc23d463d8d0238ea304c4b31cda11ee9e188692046480a15ac2c527c5016e004805b0d9a19cc25982b509fa4bc4a6842b5987e37ba094c6af008d016e004805b02520ad461f93c32bc637aa15ac05b0792011c2ba905f24b616dc05b93c310d644fc36481810d8103ce015941c80b73f4c315905f00b602dc6f9405b8aea12cc82f925b0b6e02dc9e1886b03021b0c6c840058012001400d80f30c6618f42ba82152786011c18e886b10d221b41788d7d2182408c868847a800b00247e9801b01e618ac0028e730792016a002c0090c120f2400493c310d61824002913f007a0ad402486db0d9e06c467480d516a2008c370c20f2b251b6e0bb93048d9f1a046ff42b5801217b4304400589660014a0d833f12da1b3c6b44005a06612cc4d7862105ba4da468a80051c02349415a4609a78621a4811886b227e15d425993692aea0004706847703621444a0d86088d9f188468a40f3801203cc094859109660f24039861f278621aca568d151b211b3610a8591278621b48688869204621ac860857505e20f2423d46c3a27e496c0b28d150a021b0a079c009187e03cc2bd8fd3278621ac89f9575295a3632079cc3f001215ec7e993c30c5621ac25780f30b6e44fc36481b30d811b2692d8165093a1b0e30d86fd0e5e147a360c4b31a2a30b46c846af85e211ea351d22d206605322c3c5870bfa4f145908be500ee06f231ec3c9008d18ae18e863d008d15ae2b5901a8bfb17f42828429135d16b63979148859b44c48c792ed2971093e1a9851882533f4c0044123815a33ea078c68d2b39006e00d831d00121a8c00d862b096603c434686af05d2048c6b688a910d621a48198863049e04a46b4424fa27e05ac2808d150b5a3dec30d8d7722de35fa094c2cd242635da091c2e909664f0c435886920463ee49b585c709aa1f6c335861b1a2a2e7c6fe93991c561d9461e40f18aea1b0417883c91afa320c7188c87008a4f0c014886b10d221b461b90332046434409481231f72018412780f08d831a34357cd6f173e3892351c01b0c5600243518e2e8d4f1a0471f46a3863a00c496e8d7a8d33453c961462b863a18aa34bcb9b08c6124452b468b85d20c0232fc73b225d124e0c080d5196e124a329c4250e0518ae004804709665734315463d879237da31cc62510b918ae9e1886d21a221a4811886b218215d4178862b0caa18e423d861f194e4e646c194ad1b5d11ee022802b186e3ee4030847b08dd18e643590c125fa36ca315c3c91fa636d200dc01b00e618aa1eac3d5062518ae004801b0c7218ac6bc93c310d2408c7dc85c707922bec739462b803618e425980092786123c31595cd1ad918ae43690d1008a00ac930862a8c7312cc05d8aef1f4518ae43588692182408c23787cb08f1186625085f68c1b12bc16080bb013e203a305c4fd09b214e423a87570b8e33522eece7300b71a0471e401b8966002402d86270aea4f0c4358869227e408c2ee9369000200c4aba801b24e237f42e38e2b19aa20843b58ce928364652303c0090aea189c259848f019629542c185890eca19942e393910035177661284af00124f0c434902310d6430489f85750c4e12cc9b48001006211acaba92710bba05dc3da84d31d1d016e259805b2b9a022a02dc4b300b63094305405da29a0dac09d805c80b7016c25980090c0e182eae68e310d023892304cc5719d1181e9e1886b218244fc25986072b9a26bc0bb84af0aea45f48d8846b2aea31ec79584fb0b363a34282932d10e218ac97b4607896657349e1886b227e15d42599369000a55d425793c310d640cc05b944b20563a6202dc4b30012016cae68fd31b4d016e00493c30966016cae686811b69016e43690d1008a00ac930805a8bfb109460745fb806602dc0249025231d17de908903508c917b63408d6e8bd3171c00d45dd8b3646dc62c45cd82ee05ac6c3458b8b1646fc1c2947c84fb1cbc6e04009842e002413e45cb856e4dea2dec2bf0e864d1a11bc669015214d200ac015046d169e00a8e4c8aab005431e4551802a46ea293c0150d81146600a959a84d3005413441b3802a06ca086c015021913ce00a8ce089df00545a744ed802a40e2275c0151a5d138e00a8d1689a7005494544ad802a4a9a254c0152aad038e00a80e2894f005488244a1802a1c72249c0152555120e00a933688d300548184345802a0d12233c0152021119600a84ac81bf005406f4435802a3ff2011c015004510ae0b78ad688171d942c144099c3a1a4c7094009a17a002217bd153091a290a004c2f7042e18cc004831d1ad5019e1b28067282d0f6628895bd224d0bde85e82f687a30b149f842f785ee085c70f83d1042e384c00495bb1c2235ac19f896d07b10fa606d941287cf0cfc4b642f7a17a0bda1f0c68107990bde10b8e1f07a2085c70982170d020bdc71043d98d26387217bc6271c2a12cc9b493890ada0004001886b10d2006c91690230b8e054c938866515ae0bdc70d43d1842e00240398d6a879b42f470943cba3ce41121e2c0a92a9d0eb62c4855284bb188416e94590a0232b210bc00904ba01cc05d82172966003c7d18da1153a0ba46cd83ad1ec236621d6c61f032212ccad5873b15ae06c46cf84fd0abe4e64a54888b10fa) (ReplayFast.packedGroup 6 0x504c06b848d0e0e119c051446f80564c3c23745eb86be229c41045dd9f0236ec71c84af1691164673193e31ccd16362bb85630b1a2d247318c1d1ccd16362528c3f1cce09dc72f4521858a485228cc16f0f7d13e628c8cec89af036c25644b3867e062460a415382f226ba078c18918be0cfc09b889e800b42f4002404d8d2639f200dd21119b90016239801b0376001425988a910d2408c43590c126d211ac0008f648037135c00d815301e219542398009009a1a1468986f91cd1135e078815308e600243888520853b1a3c6bf401b82a603c42398009003618fc0a982f10142006c07884730012013464080c105d240145518fc726b6014487895c7249d054e2c88071008e054c69c829c88ef4ea43a28618853b03c400d85b70bce11cc00484b30ada1304434902310c60a7423b82972412337223bc4b30ada1304434902310d6430489f801b042a01346158c271aee4da4235800108ee497c26b8d690a0234542c6851a853b15b4259860a82a7011c0388473091a34e402680f108e6002400d84b30ada1304435886910da48b4860902310ca4da414e80010006009423c86a7250211ac6bc85eb24be13e46b4812102a617746b846a79aee31e461c46618abe491a2eec33f0312305400e866118bd03c607885dd009a1a9c73b8473001212cc2b684c110d2408c435804d0e265294736861f24be345470640f18bba013435380f11ced1a9e2ee86a70ce6013403984b3296e35ea353c5dd009a19cc35347158cf238f2366c011277d17b642a93fa8bbb34e423980090d9a006c2f6871500e601342ee4715852e32ba2f6c01b009a35e46be95270bd91b36026871d00e61c5200dc04d0d9a1c8400d84b308e61cf43b98e2b0ec61df40048d0f27851df6689875a8ef31a3c71947778286336a3b9d3b710d2408ca52876380361c84366804d1ada01cc3adc6931c491cf639086cd0036013433c8e308c734a1c3e390c1298113fe27f86388e43006c2b687208e471a4c6b747219d06532238ec04d0cf235f238ac6790d263902389c0731af91c4601f90048e17107c68247038182454237cc2f1014231e49288e6c8deb0afc9bf46ed8fce363a374c28905360992373c67d1fe51b6e174830124a1006e02684b3217a56ec00d94b71ad9006e239801b009a4a0414e8e2a8d9f1d5c28446cd896634a2364c51302c11b0e10e8eb28d830bc41d8842508be2d02346c0db2b6d18f62ba80088c57484410f46238922282a290c4b30a4117961b387c482e7133c294404d809a0c7402684af234e11cc044800508e612bc8d38217096622a4434886b2182532461286790d262e5461f92d31e6202dc1ba83671d190136311808908e60134002800902e612cc454886b218218240448473000a002425988a910d64304a6488692046343c6d9863d0c5501360c38173009a11cc24884b30bca188c62980c71ec2118c34b89ef029e295c0b885a51d2e36cc92f8d0f276e3d5a311c173008d140e28193348c13168423545e5830e05cc02684730922179462980c71ec21a5c4f7814f02e2045c76545e582e6013425994b71b7e1a346f8417380722e3404484732506001400484b3115221ac86094c9227e343c2ba85e5030205cc3048c9e82e706040b284af0c460b1c27684fb02e5188e9828d828bcb496c3498da6853b4edc43490230966480a026c08908e6179c002829d00e217940268fa9094a04a22f2c08908e6179c00281871a16022423985e7017200122e1c5a70c321d3c2e792ee89cf128c3b781a90ab10a7e93f829f195d0a76026808908e6179c00285911f52129417880a102534844928404d811211cc2f38005009a469c257831c809b01343608d39025237da026c6c11a72022423985e7000a061c01c862318a648cc0638f61029e1b0c09b829d2012139c00b804d1a760eac07c85e50b8652f2361c0ab022e363a311c08908e6179c0028a350d8234e409486228d83164404484730bce00140638f6118a619cc3198d39063a11ee6da821d1ba102ae0b880aa8253022423985e725060012035c45f0bfa291a002c1290012006c002847b00d64f0c434902310d644fc2ba84b326d255d40008e0908ee49c426a8e690c0f506c674851103624a722f4c2c52881161e37980d52136234c83f94fd098e54d2035c4b300d622a2201c41f0a1101ae039831d0932100c1f38869204615d403580012b1d01ae14b82852412189c259806b08ee11e426a85c70c22199c66a8821148a234c961843d27e2192402584a306d6553c382858688070f9c434902309664e4414b82852412189c259806b08ee11e426a85c70c22199c66a83e508061d943248589192504a600d800508f600240948fd31af104a600484b31152006c004800508f6181c43690d110d2408c4358575042a12cc2c882e90252187c68a93991ad235dc0d88cb1283602d4469803f0bd219aa094c633218215d432a81288c0f002400d800508f6181c0ff8fd31af5181e023801b000a11ec30346af81aa06444ef81d102ca4aca23dc00908f612cc4548869204618f60e794b305d2129401f923c8c1312cc454886b227e15d4aba447b8b2211ec61f80090aea195410a84b300d622a4435886910da430481190d10c1218340948df08c1312cc454886b227e15d402384af0c4e13b4163925b09f6059499c851e88f7)))) (q (q (ReplayFast.packedGroup 6 0x16dc08e840503060cfca9a85e90742356208ec0cf0002497c06a800d007a02142db847319d206c489a860705da465442286bb20ae192c9e5913901fe047400a40cfa17a00140068e05019e386413e833f010a25b4280816b262a35d213ed0bd000a033c70c8e05028e177c28091b12626000e43e80032451033e00290bd000231c463a800d08e602142db80cf058a12cc51581890a4204c400e820f192e209485f84e6819f001485e8e05010a31c463a8627028e05c41cd829f1aea16e480b885b20460e7467b4001800a42f471c800d0c66397c0678e19010a16dc13e8e050002051c16294fd03060cfc7b583d1056a17a499e8591196e25b42c1842f052a10b423094e101961e02000ce1902ee000213ed0bd000a033c70c8e5f0ac613f400680850b6e38e4319819302d609f40a382c507a2164439792350cb109f685e8005019e386472f82f71c71033e85e80051cbe033c6ba9301294903460b88e04819f001485e800d18e231d466e400d800a189c305877d095e30940068f291b7600a40678f7d08d24a0c2328ee3039213ec98940cf800a182c0068dbb1e5200a43be917525063b8a006c77d184a12bc30580050c4e033c234846509f64a0c0e4800d1b5a4c5476a400d800a051c98e800c819f1df46128039095e021431380d1019e4a0c3be400d800a367456b800d205e0e6c24d86bd0f8d03460c0944b186213b490885150a2642cc62c858b16ae1b7c8f586c509c64ebc0549558819f182c3be8005184a051c31381c9019e37847a58f091d7a0114137902f084a11bc3e3859b106e16b462c40cf800a033c74982f71da9033e25c8005001a033c137902f180e1f1c2cd913f04fa3162067c2f71b15003601880051b3a330465e8ad7008a09bc8178c0704160e6c3e387c5056216ac2cf87f5001a13fc16d82d90432034406786a5065a20aa3bec60b217a001471c8e29235e35d2305c60b06ea182c01a80850c4e1df490880b700924bb47e3930b0d33129c34c477d800a182c25791a7184a0724a8885830efa3d2c98e8f088efb11cc2ae84d9016e44c495f8a688c1700d485e80050c4e38a4018877d08da211c81188631a3238642b880490bb240f43058e5f283633a4ab682cb1aaa55c2305c4b90c151df60028e2900623814280877d2b9e38622ffc62708ca05cc38f87250c9217fc332477d800a02146388c75053d1d8e3c78af88eab219c33447218b6e12ce16284b3003a28aa388c19d038d1b3e0d491708bef169c2fb4659885a15dc0e84639832202a4367853c855f4be41574375816e0dd2168c59505a1021631990bd010917ee162833f24491706a7285c082e7145c2cb81728b83352428b86ad0b81179606b80d50a2d17760c785d981aa008a293c799268911c62f591f28787316416ac4a105aa1d3a000ca9700024b9a042c00508e6021402380730ec602ec7f28f61029e11c41e1817102ee3b0408b8f0c88e302ec7b0814f000a01cc6f281cf28963d3c76085e5250d0f0e2488a19013227ba17bc5632035021617b8073010a0aec16080051aea398431c8e2885ff0bfc0a342f7800a0bdc23885270b1a0a946128147095e13b494180390c4e11cc24885dd1416025c55d81c901aa14541e191eb09c6556405280a90eee199a1e1c45f07862d5c2c5458d8e421df46f143c396822d4c1e18aba8a4f17ec239848c88e30bdc0028e391c520014213c6871cc10bde3138473007a0bdc257905f058e13b405b871d0922484432693470b7616cc25086c5098e2e2217fc5fd084e3b8a108c211007a0bfc32c824509e603940748502878b00f407f88d10a050d168f59211007a0bfc1a282270672005427980e501ae034c07485030d8a4ae42ec8754868b09143538595140d0bde0028e611c720bdc1a287c0873b564416b923e868b00140a38e6118e238e463a803d0c4e11cc0248cdd1c3205dc212858d0a4e11c48f584830e220d141228595041e199c3328b5f11a61d943ce87971cbe4ea42b18af7078a0e721a2c343067200541a280e501aa442c702471199e211641c686a7848a16545af4527800a31c463a862708e6191472885eb0a4e1be4062458d800a38e40a38c7518e2337470c84251cc2189c23984710a4e47ac2c6829308b21ee22c6c03d0482090c19c859508b22d0c5c04527800a31d46388cdd1c3201240a3803d0c4e11cc2dd85b31ca217ac46987650ec2397ca0985632036035c70287770046119c84d8667041e02a496144719c721a4473342f7800a398471c82c50f961c4463a8c7119ba386419f82c5282e01242398e61007a189c2dd85b31ca2229c2c686a70cce397c23882f7015e0a4c112852688e331c405485871c0a05ac23847cb800a398471c87c19aea011460847b996fa01e450b4783957e17cc560477d8e4236ec1388dac8bbb0a9459287210bba378c3438dac8ee7134c1d381af1a0a005c0ad408580e60bc400280a10c1a39846ba8045010a20347144085800a0bc4050860d00e635d401580451cc2046470c847309220ba42848afb0b2a00f4168814702ee021412182470c96099c397871b21320184a8d87c71cbe44fc6e04085807a16540df88a7062608fc0a1825f01ca02123b1c0051cc51cf697a8e0a8e43335c7bf82751e511c761a7835b05525412388c6910b211be627685a714b11a9e2dd87650ed6) (q (ReplayFast.packedGroup 6 0x2d2c34a857f1ce909ae02e80cb117a064402a826b04de38ec70994f925ea37fa135c05d019622f47e3805504d6282c50684970b0617442a38cd484d7017406582a505420e3c2e88cd50912153c70d858304d50dd631382e929ba19a454c8e690593153c56142af97fe0a72151ce1b0eca388a14ec20900ba0a746bc925d05ae00c4236820b26d2213c14fc49b23990a7602e829f1aee1c8ca8d829c853f082402e872309fa157c109c4b500aa0ba48008a99105e18e2104d0bd00ba00046b98209042639540008d731c6e13fc014951905ae086e45c91b309364da2109c05d000202146b94209805200040428e55019f344c004857519521f040b58e02810b00a4a7b405d800201740428089095e0dd44bf8b492262276c276818705920644067814704123b5497a8e9284134bb48c782eb00e60b5c8988191030e059404489db016e00cc024821307323ada042d0bd043601747148031010a57447024085809201740428e29119a398435e820900e6409c71c421b80ba086c76a8e291a324a047498f4b02de00bc14f421b810a233402e821b084e0a8c7858271041616943fb42a38062233468c92810d0e3afc7ee816f053f53fc048421b919a01cc7718f7f1c72346474f816f1df5021602e80011e82394c01680851dfa4bcc0ba87d72086086c9828eb6843700047298073005a021477e92f30fae410c3ec87bb02ea086c7e081b1226a082c16b82ae8437000401680851dfa033668d92f2810b34b46958049017a3464896927f01623adc0c882d702de3e5404881470fa2062480b80cd26dd01760248073000218cc038805d010a12bc1ba803312fe44c48c792ed016e033c276818705d6022c109842e810b017410d8085119a0c7a042c00100ba389c017829f010a3a4214fc00100ba389c0178d19053d086e0398e25043601cc01780851d19086e0398d190eb63b4202ec63300e20124039800100ba12bc1ba803312fe2d24898918f25da02dc2768165059206441758d2720ce033c10d853d042754dc961842d087e30bc151839108124eb42a082130046039c3ae453d816e085c343853c843701cc4d7821b1dce4bd4751421b806201cca64884f108e1fe480b85912a6e4b0c133821a8b23443c74e40cfa31e0bac05b92ed00660dd425780490c4e484496180cf261617fa29ec0731a6a3e7475c92c3084a0e6c15183891475017685e805c88132bb405740858a0205bc1b1405d810a23343c0807300ba00c40dd85750812532442690430d264e546ff440984ae32a202ec085119a01cc02e9281081101760428781119a1984a9b88cd0c6601c405e935b225a49fc7e381910a7a00c43438e691c12141c2af836302ca1ac49fa805d088e0cdc3978ec68a7b00c40398e3d1bfe38eca648501096a157c4238863195e14f41c883890b221d5cab5804c853f39240044085810a00243dc8031010a00243c080010c16380a042c63300e2000431392810f320a7c349808515563f2a14fc07319e60a7c8f44799800218cc038807318da38dc14f86871cad1e063c0879900621f062ba945519511e663c087990f8200c42ba8dcd119a00c4a7b8e688f8300c48f188511096451c436869325e601ccad847998f021e643dcc575006237323ccc001006253dc72a47819a3201cc00488cd079a1a4c85e8e1c829712fc0a587e08efb34ec109475b805e392235ec0350bb11a9696284888d37144429a88d31fe11a66a8f88390f59196632c87b48cc300c470d8e1d0cb3437c8f1460b8aea05ac65441c3838629f22efc03106c505ce31393d10b82192439f81730a2e132c22b45b988ae0daa2d6c75b011516466ff8501140a0d8a28ec627242209fc0d184e10bae198c2ac84a32a7e1d2c2fb44ff8d2a3972271c171000511ce28286931fad10be3498f26885b01244f0835502220a8c8ab40038a0215b41b180030a3910a6435913f0cc1101671c832d1d3d0c26313830908c90e76a759540865b00bc7ca42f78c4e199c28485950ece154480a42db8aa20daa16cc53701b6008a158c44f0b0109f63a48c90829b0b14a7741298c8e128484c411d8c964cf47cc40cf809200d434c4085806a01248969211094e323c6574001810a0004049c2f101421832042c001012607fc042409380020bc4050800501260afc042811d18ea0ba457d85090ba6033c0028001023a01cc6ba8afb0b8e38a40188e5f0972352c9fd411d800a047467c9343270a3b52067c76f0dd24f941324093800a024c0a68e29000a02140a380010062033c70c817702524b9c72f414d800a44f2094c2e90362144428488d323bd024e002800101263814749802d010a4d0c3ea90d1019e2b5c03980631b15033e0678000812700140a38001023a063c9138129012638641cd82e92a3614247339013085227ac563830d15d1024e0008005028e0474913818f012504a608e818f000a051c31381291c52397c70c820b0972141c1cd8563097e064c3f2922d0f76222c156853d05ae1d5c3344129800a051c9138001012702142f386330caa0ba42849013000a2ac43ec87d10f76024a08ec001010a033e17880a10c4e04a2049d01705e20e6c67b814d13d62b1c203869b061622b455b8811001b093416f4001801a0004a04808480d300ec82f8a7f012601a42534001801a42f40028c7518e200040678511010a) (ReplayFast.packedGroup 6 0x309400f8147012600040718eb702e2001c25784ed09f601746ea9283262a3bf2071c01f0002024c0038d2b095e13b40718d2d0c4e145428990b3012a3164a25858b2ab21b7c05493af24a9038e138801f028e00040498f4100ba37547e182751a56001c25784ed0c1a0a940b98eb706fa05c4071417380ba007c00080931a56001c30682a51ee212bc27681471e8237547e182750a22045c7e08efd02ee10942b1862703022ae455e845f0f4e1e8472893a88127001c6128007012612bc94a8b13095e4a5428885130f860922049c007184a007c0498173028e01742c682a5000e12bc94a818b1d2605c4749814706fa038e1cd80e282e7001c00f8093055a01742c682a5250605cc1ba82ff08be125c5a041738316001c01c8172855b185c3438d448317001c257929500ba00e4156944b030230c2049c093000d007e0038c25003d02163a58650803f007c003805d000202146d582d519b218cc03884af0c4e13b43068f270316169c28690b318b2170c3a286951e91062e31980710c1a3c9c25784ed09f63ccc3138f430abe0c24748856b001202e4015818a8613157c27d8f33022e00240bb802b26e50b56000801f010a001c045863300e2183421742178e564652042c63300e2001c124801f0116001c3198071010a085c1ba804c849312bc94a805504920e6200fc007184a007a138cc25000d085e257862708ca169c16092110611025e21493b680830b0418f401f800e12bc276801f09a60df428685a70002010431980710c1a017431380971b7231046e38d89073605c410b90b318b2170c3a286951bbd085e6dc82a51bb209c40714097877209bc0008007008218cc038860d003e0b5425784ed0a1a169c27d805d0c4e025c90890b318b21cbc1cb8177084a15d49104097854a12443118b250172025c10b817715750ee60008007008218cc038860d003e0b5401484af09da134c27d8e9d06c705c41b142d5895e18cc038860d0c4e26bc137820b0d0e1ef47ce859b18b2170c3a281938d2a1f3a071cab71412025c591401f800201043198071000e183425784ed09f60174313801f01c6375c6dc8dc71b12157c018856b001202e40c540e38c4e00040038041095e13b431980710c1a007c071826f032613ec16a8397a50600221b9c48f14610b562ba817700524dca0c9c4fb095e1ed4603855f276e166c4358c59227e1cbc01c851f02ca0b52071c9af1ee64b2c74e855f098205c41cd886b0d464a0c0c98216803f00040208007095e13b427d805d022e085c00f8dc702ee177a00fc041000e045c10b84af09da144c28a863300e213ec3138029003e484485980e318b10cf67b981770f9246ac1b940e38e5e15d49fa401f805201040038117042e12bc2768515000218cc038860d00ba189c152849101c6007c13784250d822c945058b4123d6025c6788aaf15762cbc1dc8b38803f3dd42d2801e81c719647ce404180ba001c0208085095e4a54269805507320a94ac293eb2a6e14342d384fb0c6601c431384330bb6175c96286c506ea117c2c48497279e152c27088bd06d60e5c6d88097067a0e540718a6d0c864e745b485de812b234c9a59194810b18cc038808501290a7e31391eb233d025600384af252a01541cc953700ba170424b8059279e14bc2cb84cb087e13ac28b88bd0d5202549844249895e4a5428985152a6e189c92e85d121660bb499e8c5919aa46541248773095e4a5412486270c861d1414f42ad83020ab20d4c1a90ede155a184c309072d0eae24b848485ab128416a85170bca1d1426391768733174466a84890e4a15221cbc64d214a54fa1bac007095e4a5402e86270eca33542eb85f70e8a316436b87ab0a7e2b0a0b9c055095e4a5431385c102e60f0a18fc039030243d2156d53700aa0ab428985150a22179401c83ab0a524b142df40858c4e484400384af252a144c28a863300e20174042864d2a7e42cc36e82ad96ee4952042c007095e4a5431980710c4e09240428643053e1b7c2c5429fa42214543a7925523d6175c2cc88450cce0074009815b01520272042c007095e4a5431392110c6601c402e8c59063e0212124c09702b222f2042cb7724aa1b9437191be803f00a46038cd704ea007ca0e8ee6808715d466940418c6601c43068007810a001c02e8dad020638a2003c08500ba001c0008e5302063752003c29f010a42f46378c7300ba35d42e8925d05ae0154a6e84891c72135413792fd0416213c42388510f7a205c3dd80870b56167c8d982ad093a189413789f505f60194003804100860de41fc84c304910c7e31392110b6a16bc32282afa4aa4a52150ca13142a0ecc50b429f810a017414f8d7517fe398214fc10300ba021493d8de2853b495c88a421b8372046c5614213872e1c42042c001010a42f4713829d0abe13f41098e2504360c7a14ec085217a0004713829d1c4a38ac2d685d119aa1d9434a8e32853b38aca6e951b0ef2022a135c693135d094e92f87be843712d402a85d119aa12243ab84d521721302042d0bd010908262a78488805b0b5c016820b224a436c14f87d8810b0824042829c841315b410482af053a01741ba826b00aa086c13782531c7617446a892fd091214144268bdd09aa21cc3c384f484370824157829d00ba0dd413582a124ba0b5c014821a854338f473482a5092e))) (q (ReplayFast.packedGroup 6 0xf0e219866305ae01541ca92b909ea125c36f939d05aa0f0c3e745478f62151c0a3869f0659151e3d88547145a01341e145478d3e1f3a216c007007a024c087817b003e10f43139211054e075c07f93c1002e02bc313801f02fa0e240f8923905ae151c3d8842d028e28b4196442d83e21ec42a2842d0f9d151e3318432865b3b141968e668a8b01341e186951d4638f4243c7370ae655321e1cecd1bea39d40158f9483af007c04983c303ad10fe7e3921e8787001c21e862724220ce4072803d219e0f0a0ebc007003e10f43139211021e0a9c0eb443d86b610f20ebc01f000e10fc0eb8cab08ae10ba0ebc10f034e075a1cbc06d0291075e049843f01ce001c00f810f03b2076c0eb817b20e6059431392110c52121c48b935100aa10d43258545072e0a840a343978f620e5a2a2c6630a9613142444487800e00f43139211048a0e5410783c288ff064c0a3443f800e024c087803d01fe034c06b81d727d21394561406d949e01b41db83c1145d0cae3d987612481043e00f80cb117a001c00f8093031e035401e90cf019608540ac9295065641a48b0810f0482125c09f864707264e745198a5b148e1e2452e443d869e0aa4571442fa1d24f1c26943c3892e05ca1cbc04d01d10cae3139211000e024c0c780d5007a433c1e28157003e032c02a852b03561512049c62701260a2e1be958283fb1ac40bc816f1d5d03a685d8b9d1cd1024e0fe8323000e189c90880e919ba024a068c0d1028d024e00381fd064603a419c86272422024c00e80d306d64ae4adb85db0041024e00381fd06720c8c313921101d24a4401e86290046005486783970446192c049843d06564ad48f38a7528da0f0c53b8acf0ada4142123c36b092e0162074c1fd0646001c19c80e90437189c90880070436034c1b592b90bb6199a10dc03d219e43c41cb40e9803e032c074417d922e05f415440e9800e07f431392110c52086c06a80e923ce27c210dc33906464a4401e8023044e024c1e541fd848e189c1be8007003e07f4217821a82db27a40b689ea843700f45fc821a848f007c0038627242210fc145847f122e06ec0fe8147007a18a431981c5054e55dc60a80fd01a2005c00e80d709a641cc12385570a8e191c36f84a10d8911fe3139211000e00f4a518245054e227a21fc40f05060a4cac68a410853013c01e847e881f00f4a518245003a083c07c92b325250a2e0fe80070516007c911843e851700f410dd3c7048a475424b84d3273a081e85e8e6083fb189c003803d003e081c1a8837d0436121c09b8c15003a0914207807903fa110c14584130a11103e09b80fd2aee013c0dd8627104218cc2428cab20ae10a427580950c921dbc25186690ed2103c16a87cf084e151a243c35106be0aa49e38d048437189c103837d06a20d7c1b08007003e086c217c04f1a0907ae4f489eb13fa27b44b8871703d5106e1be876f07710df620f841b0cd1086e01e82a9048a00748ed4207800e007c31980710c4e484401e8207048e007410780f92ae62a9c10d420786fa001c31980710c4e484401e82a72aee305407e9073002e007406980d7048a56dc2698557040e2a642a48497090e12143318429085e0b542b5c4270f9d10be2178aeb15c22234582454988da151690e83aa840f134c2a482070a8a0eaa2abd2111a421154884817da02a05f22a4c1bb0c6601c43139211003e001c31481e303ca02a4284854b0f6615240c984270d2a2812213c179084d064e3d98193135d152e36f90828a931ecc0b387cf0a8f25c45728adf15ce32fc56e437d800e18cc0388627242200f41be8cfb087e013cadb847f81a640dc0999509023d10fe003803d003e085431980cb087e479c06a80f9219e41a221fc9e913ee27b4369836f0666207c40d88891182401c4fc85db21d227ec3c8858e86fb18cc03886272422001c01e801f278e091400e820f23aa415c04a821b292e292c0b08497087e121210dc03d23ce11fc10d837c88ff54241b5821ba566032c10d40d182f20342153c2a708fd150631f80068a7f483c2358e19109a15c48a1453da41e11ac72f92e31c31100e17384031531147e174831289ff415c0c6c18d075513d6a97811e89a732ac1d544c38c82127625090a488ff0164553446d8eca15fc3d8442f95ea1e44581442d83de07c451644298dbe54ba213c1711c1d0fe617385090ece425a1e1c7830bf217d45884375807a22541ba43b98cca11f42ac4399807a005c00e80d32b8e08fc19c836b05c6209a1cbc03d219e0df61b59291206e1214025849686eb00f460a935d04820404147907707550c26a97848485ff035401e80931156415c08042d591c611fc302878717e50b26146929108cd0ab65b78ba507822dfa152d3dd282a456213dc56d2422415c04a909b032209ec138c271096a4eac260427184e21fc40e8427b88422dc2138d20f1c35092606a803d0b3a040210dc49713dd062e8b184ac82e753a4071d2910909024e06a83430672495465b9289252212b4325401f800e0aec039811905d22a64284841f003e086c1748509153201cc164405d85d22a6428480070576046403982c9007a107c15d81b90aa2542411582230c9609ec189401f800e1f7c313921105e202841748a9913be0aec146831308a6142420f8119279a06ac50881b1074e415c1e24007800e) (q (ReplayFast.packedGroup 6 0x2dc40b380e902ae063a0c6c01f02ce03a4313814902da155c0abc157117905b60b2801f02da31242a3416d82ca007c0c78ce90a8d059e02a80e90126001c0b380e50959059e3138007003e03a4065817b0aae039c01e871d00aa07a4049816d16e2059a0b6c007007a189c90885bb0c5219042aa8619094217940c680fe82cf051c3138007003e03a406580e7007a1c7414581e903e2059c9ee823f02fa0e440c94167800e024c313801f01d2032c0bd855701ce00f438e805502ca4844314818d05ea151a073c0e90c4e484400380930b76166c31486330c8a165c157818f01ce07bc0ec88bc81cf189c0038629012616ec90886330b36165c32282af0aae190c11c816700da059c31380070c52024c2dd92110c66166c2cb8645055e155c3218239003e17dc4d781470d26039a0b3c0e9000e18a404985bb0c4e4844319859b0b2e1914157818f0c8608ec11c8229046207c40f4805524720a2c27686f900460bac2f280d3210a1c941ca87af1b610046008958a81d3059c074801f000e00f438e81c502da0ce43138e7908b24844627416d800e024c0e2823301d2007c01e871d02da059c15383d303fa279c50a83b5142d0a9e0498007038a08cc074801f007a1c740b681670c4e155c0fe865713d627b41db89fc83fb051c4d781fd14c50716074801f000e00f438e86272422024c31481c5043608fc00c84ff23a9086e5fc838902f90716003809301d2007c01e871d0c4e48440e2864103d61284a0941eb81ae04040e5c4c70aa90716074801f02ce07142c88148838b007c0748167000e024c01e871d02da189c10a86330ef6155c56281ea82db189c90885bb0c52495417f41678c4e007c14580070196484404985bb007a071410d82a70672228a074c0550396001c04985bb072e1c2400f82310472190c314862724221914319859b0b2e0abc2ab8167084e4a542fb875510ce0b5c05781e7029205b40748b0e872f072c0b38627000e18a404985bb24221914319859b0b2e0abc2ab86430472007c1cb442788be0dc68f384268397059c31380070c52024c2dd92110c8a18cc2cd8597055e155c321823b047208c410a877b03960dc422182a711450dc63198007042a007c04982390c8618a42dd8627242219142cd8597055e155c0b3877b00da07ae0f58147135e07f634981fc8397479c4f489fd13ca27ac1b886d106660eec38b81ca82cf007c31380930c8a13b400382290476015401184cf0c5216ec90886330b36165c15786f90a2e1c9433482d70cca339414580cb0aae190c11c823104360a9c28184d3072a07ec22a8149077a11f42b5816701d303a40fe456b83f615ac55690bb1cdd165e0388c71297e31121c2c03705260e1403e442d885a1e443c28a7a8b23285c87c8a24884f298c21389ae82e701640b9458fa3d6374a2c6c7af0f661d9c8c844698c4e48443a2873f24aa0254a5543f18c6e2b62194c19d2a66056c289871f06520fc436643bd88d22f845e283bd17a5162e3c7879517e1155e469934b20e5143e313858314ea1d9405483b88993057c0b081ab2b6e1b32240c48118361e445f644818f1a1e2c3c38bea88d32c1457583bb15c1109e4b88add15ce0edc56f440589022a421a6c41f01890d0e5d28b6f07762de2196cec515a2399a17ac50f14f105b63e7842702d90bce0d78d04835b1bdc35b410f8d3611a2074c04d080a1a4419640e780da051c3da8aab1c95024e07386270126013c1be8d048127039c02780070126189c908803d0c5203a41918343067203942178845021e00f40c7941f2135056601e9211021d03a6003803d0c4e484407380e9021f132466e40e9800e00f4073804f012605943139211003e063c06a86bd14de433c15280ef021e0d340ac81ad252a1b64838870d00fa09041c680a90c8e06c453a80e9040e10f42b685570b16163417983b3176e0bd45a242f3979a2cd41798bae8b1b2cfc5d9458b8b160eec1db8bcb0bea2cb22c5c58b07822f6c2fa8b368b172f0c59582f3175510f621e8bd717c510f621e83c107762f6221ecbc7076e2f22087c18f14de035431392110c52415c04a810e835b024c073818f14de189c908800701aa00f4867804f0d7a0a940778165003e0d3421e807d052656dc2418e07035a152e07482a1040d10f6049818f02b24a54003803d069a06440738a6f0c4e484406a90cf009e1af415280ef02ca007c05481ab19d2277cadb8395048229d4210864701d2081c21e85570a960bd42c585f316762d8c1dd8b308b172d9c59e83bb1665155e85e8e388a97152c2f985f91651152e5d68bb107762f0221ec56d04e209ae2fa85f316b5081e135814681d303a410340e78c4e0a2c073442d949a1dfc52843a5892e294a0ebc37d2422426c1d28094821f426caa786df274d039e003801f087a024c31392110c52075c07383430672039407b9291021e063c21680ae885f0054325442d8c4e4844003862903e248e41d580152572137c32584e10d8a125c39f83c3a1ee2fda087c34321360054ab840e7800e007c21e8627242200f408782a70a92039c874842f2781039e3138007003e00f421e8093021e05ec90882a703ae10b407383c3117915261a9820f02fa09122a3c147135e10ce34980e88787001c3139211003e07bc0f880552472008c16b84330cc61ec41e182210a8d) (ReplayFast.packedGroup 6 0x189c17880a1000e18a402b8069a48a16ec2fb4057800e007c00e82f10142100c3139211058a18a402b864b25b21d2c3a192910d8a136c1d54057800e007c00e82f10142100c3139211058a18a42dd8115088a06a402b80690ed61b1473f84db059233bc331831480d34844672957f0a69015e003801d003e0bc40508057092e01a20d4c2f101420c1ca178a98822b001c17880a10806128c313921100ba075c11a82252b8e0454134855280af128c3139211058a18a402b864b25b21d2c3a186c509b6115c2a981a91635015e3209136803b007c00e8056810b0b149a3401d810a001c00f801d0c52189c17885bd248a4eec05092110b7600f41f183dd03d61b12042c1cb003e015e00e808503d207f43a180570a2d08c66658ded1e2107f6003801f058a00749a341e9803a4a52042c007003e0b143148627252a54dc289851503b24954a09808483b30b14193834f06b60aa48a941cb800e189c90882f101420074922801f0b7a504c06b81d6838b072c0e241d78c4e484417880a1000e100c164805c83971e543b141c596161e4457b419f88660cb20b3c7610ece504c948802301b613342dc40758aea01d2072c44b07de106439380e482270b9c171929104d21212072c44b073900ee6a983ee803b007c00e8189000e0cfc01e82c50c52189c908803b0e961d0c32085e92aa64d7436283ab098a414c2fd403b892e001c00f82c50c96189c908801d031200ec19f803d00b201a438e80e51cf2086c8a98019090a059c9ee838b02260daa0b3c007003e0b14313803b003a06243258069007a1c74072821b22a6006424285bb2a5d039600f801d0312001c01d82c50c9601a402c833f07de039448b90e920d2059c00b80d71705059e003862708ce160c3d98775080a1992072c01f000e0b14257801d031200ec3258069019603948a98019090a055c089840882af16ec01e84af2a5e067a034c059000e16ec3139211007a12bc16282f1080602841cc82c922a60064242805d088a05cc1b5811309ea067a02ec2e924ed0076003801f003a00ec02e401d803e001c19f82c50e9619045158375003a055a02ec627003e001c19f82c52a1a192c1fb85bb00ba086c0b3403b9ed653f424b9077279d007e00f803b000e417c13984af058e501c9a3804f035a4a5425080ef282608ac0e284cb00ee121201dc0070396007c01d8069095e001ca9b9295058e189c32784a12826015e2658ac28077001c0e585bb003e12bc314862705e24eec050921109421b1485280d700760ce425683f9252100ee00385bb095e4eec25082f1014218a431392110d8a4a5426583ab0c4e484401d82c720be006402b823f2b8e0c143b385088397007c2579405000d064e5be8b6d07662dd20acc5c5009e20e403e40ef809e06b401b83a900460d6494a40e78ada051a049c04f035a00dc0418485044a09a4adb401f81ce024c0778007003e013c3138e7902b205ee01b845922c25402049c0ef01ce001c00f80930672189c73c80bd08b1024e077842101ce013c0d68007006e024c2dd859b003e18a43138e791ba605b40b290c303de11640c7834f06a6142c1c686bd01aa063492a850f078a08a432087ab0b0e1d942a3819104f614fa0b6c037114503be049800701ce013c0778627006e08ac2ec855702da190424e80070126039c02780ef0c4e06b41918037045617642ab816d0e7e504c06b802282db0ce411c8323035a189ca9f84ad01ae034ca0982f50e5a208c3b685b881df024c0b68641093a001c073804f02f6189c31480930b76064c0e5941701de063c00f900902da41e441c816508da152a0b6c19301ce013c0bd8627000e18a404985bb0396505c077801f0aae2dc40b6814881df013c0d680370d7a03541d4822503ae01f407782a4839700dc1188229201217720c9c193017a039a0e2c03701ae072c07f4193800e039c0c9941702f6059402781ad006e024c2dd801f0c52189c0c786bd031a12a414582a50c8254bc82b8607012a2dc42a3419382f6039c0278007006e024c11485d9017a063a0bdc0070126039c02780370b76007c0bd8193111e228c09b8589038a130c00386272a7e09242ab8ac508fd071631382310452190c2ec855706e1064e0038633038a505c6d48193064a01c456281468327001c214804f035a189c0c941c5809e06b400380370b7608a432288a300ee50b49e784a90df213aa0bdc00701ce00dc04985bb0c5205ec45185c5026e062c3218641031a479c4f3418b8f66102c3d6417b800e024c0738429009e06b401b85bb0c52189c319817b282e36a40c58641031a155c562814700e2064e145836a831b013c0d683a9055d062e0d69347220e0dac3b3870d0f5905ee00380370b76190c45185c5026e01dc3d987ad14ea198ca1641678022055e01e8101092e305402c9069047e006418440e989be047a073c00701d2039c313801f02ae00f438e821b01ca39e490880930316001c07480e70c4e007c0ab803d0e3a086c0728e791a124844049862902cd0396072801082cf08fc07f801909fd055e0b380e902ae03dc1d2415781ce007c003803d0e3a059c3139211012616ec31481570c820abc2ab82a102ae039c00f8007007a1c7407480070c52024c2dd86270c82059400f86190a8d055e07380e90c4e06345b8815702f6155a0abc0e7031a))))) (q (q (q (ReplayFast.packedGroup 6 0x13c08d80ae81c3001c01b82c52aa6013c0d695b70c5201e424284df02ad024e003801f007617a202cc007003e0b1401d82b503ad015e003801d003e00ec078404b8c4e1d0c1d182f48077007401d804b000e12a40fe404b8096001c00e803b003e0b1460e862700ae01641478293010b39e4230405980ae189c73c8058810308c466585610aee3c2202cc007003e0b1400e80372a0a00ec60e85bb00ae1c240258585009e06b409a8e8508c20e2c94a8059282601fe2658069898e1d7202cc6bb20ae2daa02bc01f0076007402b8007044a01a4042800680af001c00f82c50076307400e8627111e0a2c003803700b20b14a82804f035a189c02b874329c2504c672836b01b613b425684c72829015e02b800680b30cd402c40698e8603ba02bc0370c5216ec0c6833f058a0fbc1d7872b2529012e003801f058a00ec00e86270c9e1d0c025822501dd012e00f800701c6007201dc0070b76007402781ad006e007c31384a30c82441c01d804b00ae29d42c4876519ca01a4386818b1cf21a2404992b5077101a601d801d0096001c00f84a30c8200dc027910700ae16242dd83510892062c0ac83930a1e024a02bc5bb009e06b401b82c50c52189c13e888f00ae01a473c80e103f6079c03f807d0772119cadb876b07d101a602781ad006e01a4119846707de0fdc0f681db03e201fc1dc841b0d1a41fa034c04f035a00dc034808100fa106c0f090190772150c22b4069809e06b401b81f103ee07941fb83f301060ee4256907f0836150c06d85b880af0a4c19a8447027a0e52025c01d0076190400385bb003e189c02580570e1a01a473c813521fa1182034c007006e013c8838641094606b4162862700d2044c119846707de035c0699413074656da089c04f035a00dc040807d0836539c27093de80d3128c0038627046e1daca0984db08ae4ad42a94057800e007c00e803b0096149401b804f220e190425784a30b3606b4162862706a60d441499453066a004402b8421088a11241c5807d00d208dc3b59413075e136c1fa855302ca06440898115241e383c97a82a2822b15e429f4113895e044c28281a90d260cb2089c4af0b36044c34a853e822712bc2cd853f095e1a3c24c8ad11d4501a60d883d880af0fbc1fb82a50306354a025c037009e441c25181ad04fa1b3c034888f0ed6504c26d84570aa6406408a81a32b6e0dac22383948077007c01d804b0562160a025c0070b76015c00e870d0c4e00ec73c8421006e013c8838641095e166c0d68113026a11843d581670ec2083c115941306d6137c214804b02ca064409d856d0a7904ee138853c826b01cc00e4113800e007c00e8627007639e401b804f220e06b4162844f21ee0384318809300f2287a070c13501c2505c80c4057807612bc003801d003e0b141499453066a11141c68449088e0e2c2c290f71ed645b49ee816520ae153434f819f0a0900ee003801f0076160465085828077001c2dd8057003e00743868037009e441c32081ad058a189c3d9803b0466119c1f787750cd2034c95c403b800e16ec02b801f003a1c3432087b3006e013c88381ad058a189c01d833f0266505c1f7836b0eea4d2a01dc007003e0b14313828b067e3dac8a9803b27b9038e09b863080af190400e804f000e007c162833507ee015c2c181f10e61015e003801d003e1904162833507de0d441a98355006e013c88381ad00ae001c00e801f066a0a4c447805982760e5202bc7af0b1a1c9c7b583ae803b038c003801f003a015c24b80590225055e31392110c961d2c55a4113855217a2071c007003e007415a81130b12001c00f801d00ae0d4c0a690690965007602b801d000e007c13980070226015c00e801f0c4e19040ec921102ae39e413d81e901c509ee00f8113088e11242c441578c4e4844003801f00ae076432084a3022600740ab81e901c60df43b7855883d3189c90880070a86136c0f486692826105417a41578c8212bc02b8007003e0b1419a827b0196055ca7188bc82af001c00f82c5066a015c1a9864104f60a9c0c590e90022125c2dd85c502ae4f3a153c27b0b12044a150c9dd144613c450e427b803e190400382c5066a06241fb4113800e007c162862702261934003801f0226015c00e827383b2091e00381fd8c4e484437c41eb8a1a20720e5c3890299044e02b8007003e0b1408981d9003a448425186290c4e192c3a587430d8a136c2a9837d039605f42f441cb803a4484003801f00ae076408982c50c961d2c31487430d8a136c0e541e989c2091a0ebd08d20ba09020e5c33526ba0eaa0d4d0bb1ce9044e25780570226032c003801f058a4d6208ac335045608f416d4113800e007c02b81d9003a448425180690ede1daca0984db08ae154c0d1836b088e007c003801d00ae0764034876f22421daca0984db08ae128c2a981a306d60cd49be8641058a545a072c78b0b1501a62518d1080af007400386290c4e0bc40508069000e007417880a100ae189c908801f058a18a407282b50c964b643a587430d8a136c2c484e701c7125c07140e5803a015c00f864101ca044c22685888227100c313921105e2028400382c50732075a072c2f10142001c162849702261424aca823301c9044e225862724220b14173811303e20fdc28e833505c5044e18d8cc9046a08940894057803a) (q (ReplayFast.packedGroup 6 0x6fc28f4019803a12340b6804b0c4e001c00c806d1cf2484400f803701f60a4c11095b70a6e034c01140fb800e0b1415d80fb19e24584414416d803a1234003801f0096006431391eb00924844241801f0096001c0a9818b003e01240038037010600640b6822709e505b600f8049000e00dc041945b0096189c036921123d6091410782a481ff0a4c29b848280db001c00f80370032007431385b30b7608a4322804909da008c908806d1ca103ee00e800101f6300469a40fb88aa110c0038037003a189c29b939f0b1e5472036c72524aa133c28b401f800e006416282bb058e012c00e80010c4e007c5fc822d043605f404d83910f5a1ecc469805780ae032c0364057803a12441de81f100d9007e003801d00320b1415d82c700960004313801f00ae39e4248809b01f6032c8b08cf114ba4f1c519813b015e0eec6938a3c81f7189c73c92112752115421f81ef03c633b405392b900bb066c83983bd01a610ba02bc01f000e007400c804b0002189c2cd85b30b7608ec322849109da484472880590e4a495428b84cf0f3e4e840a180a2803f001c00e801905760b1c000801f09220174065805680bb000400e804b000e0064163801f09220174a368093a73a019e85e8e5680bb000400e800705760b14313809b23d64f1c02e80af033a41cc036405d800e007424882c505760b1c000805d0f5a1ecc46980e280bb001c9e38001003a0aec162809b09220174469879d087a0ef491c8663160e3f0c2af8fca80bb001c15d809280af295c5238a0b0bea0be47ba401f803a001c24880190c8a08ec114859b0096256c00086271ca21d84a0984ed099e007c02c85290f3a014c051401f800e012c4ad801d0c4e39443b09413003208ec11c8229098e133c294805100a6163407f40198096007400386270c964d1ca9f84af022648442f587612826017402b8037031a007c0338cdd08b20d4c1c088a7002208fc3338019155e05ec054954f2565019e003804b0c96189c908801d0bd6044c3b0941300ae063407d80070c4e484466e8056803f001c025864b268e189c908801d0bd6044c3b0941300ae0634257859b000205b43cf8449091a00dc9cf801f00ce028a00fcfc31cae007c7e5418d806e0a4c11282d92b6d05b600e818d01f712340038057006e012c32580490106062c00385bb0b89015e02e801d0096192c089859b0c4e0004248805900ae1e7c10d928e80af067c000801d00ba012c325859b0c4e001c02c849124224d1c0898761282612bc02b823302da032c07d86ea82db067c000801d0096192c2cd8627000e01642489211268e044c3b09413095e03ec3d980a32742098c331940e81f7189c908864b0b36001c00e8057047a0e1c0b680d70cce050c07d4057803a00044698056833f0074248805d268e12bc0c680cb143106360258ca1000d05b633186fb022b029c26b92b8821b0e1c06b853709590176003804b0c4e4844325801d268e044c3b094130bd612bca9f854100ba234c086851f08a60ba457d8c5119da229c0528365037239fc01e8776821b001c11a82252b8e08cc2a880db021a553c60a405d8c96001c00e844d00ba06fc57d4111809202bc4f0803706aa0da408885510442455a025c001003a012c08a4167a11a123482e889110510456027811502b31a4434a8fc282a7189c00d413d82a638da09dc6cd182903be162804f01de1a4408a4135891a00dc9cf80830702224a08acf71009a3dd2089c6271ca103c62b98fc281df395c7e5915d1f3903a685e8e4481c7032c0f883bd0135038658385451f85026e1038f9c8127001c31386f1003a199467286690bc243a4042c2ed042101ee313864b0cca339416285e10d720252037cc6d1a5a007c69840599f8637647408fca80af0fbc5b8803a809f11cc7e4404b80e6001c15d801d0c4e192c72885eb074e12442c09057078500ee0a38e450f6a007e01794d2803b001c319801d2812007c01d807113c500ee2e88cd50e36189c41092110b6e18a401d827f0eca444c30891ff0daa4f1c59386c48077189c2e8882119aa48442db925d0c524d142938a450f36083419582952226137c677401f803a001ca04863307a2007c038913d18e1007e00e8627000e16dc2e88cd510424844314801f04fe1d943b591130c2247fc36693c70912136c0258de8803f007431380070b6e4fc42e88cd510424844314801f0ec200ea025c03d219d00ee2e88055050a122441184350c221c1437f836b09be1b1200fc5d110420e9c35d86a90ba201542448b8510460d5421a8bce803b001c313801f058a007401d82b500ae01640eb804b039617a414780848097001c15a8589006e0b14aa9804f035a18a403d876f009601bc36284db289d01be16283410e960fbc20b806e80f7024c003809b052600dc16295530556013c0d6836b09c2121403d82a08127001c04d8293006e0b14aa982ab009e06b4049807906d61384242409b8bd2001a02cc057000e007c01d82b5058a16140408a1f0c4e001c00f803b00b2038c0e582b500ae007404d85e9051e0384208913281c7496c1f186fc80b30164049c6270515016602c8007003e00ec15a80570102161400e8037058a554c02781ad0c52024c14795b701c228a4071848500f6192c3a5874329c21b1406d80e90aa2088c5168f6b02da14140b2819e81c7) (ReplayFast.packedGroup 6 0x400e83db003204d439f874500ce00dc5af8595068a090a01dc001003a189c003801f026a008424880928043007c3198001003a0f6c00c801b000e189c378879723d6339433282110bc1007e02b8633000200741ed801900361cfc003803b004206fc01e905f0c4e199c00f80a708cd00f60368d34804300ec313801d003609dc319800107b600643208007007a190c2cd873f0e922d24728849100b20f94010406d99e61a4c696403b8c4e007400d863300020f6c00c8643000e015c39f8749007608cc8f59211108a020c24880f0807700742468001003a18cc1ed80190e5e006c003862704ee166c3a4803b009e00f439f80210002007431983db00321cbc00d80070c4e09dc02b859b0e9200ec027873f00de504c0368643010a0d7c4538b250be22e3a042c6430c660f6c086884501e101b6313801d003609dc003863300020f6c00c803d0b361cfc248805900421e5c7284057800e0aec3198001003a0f6c00c801b0c4e015c3cd806d0cca14242ca83030fa501b600d80570c66000400e83db00321e6c0894057800e0aec3198001003a0f6c00d8627242247ac174851f051a33b401e82f6809f3f0c7e58e57009713f4017855f02f24fba010cc0101464e84a0980d70285006e00d8633000200741ed8019000e012c02b802101ca001c3198001003a0f6c00c80570042013a02bc0070c66000400e83db0032006c025805700da01ee3138e7924223374071406d803a18cc00083db0032015c003804f8036012c24f8627092201ec10d939c8097189c15d811905d239e49088ea914ca19a418793450482008631385b30b7619042fb401b800e006c07d94068037006c07d8633000200741ed8019000e012c0108037010a013c03680e105060a4c024956d010a00dc31392112b6e4ad4132930b00f228042ca89290cc609a435586b90ab21d3c162933c81c32d7c353859504860b1409440218096000400e849100f6001c3198001003a0f6c00c80fb003602143139211273a280448b8bf904b224a421b86bf0d561ae43a782c5267a4d7407080cb0042291a070cc130cc60382042d08d2156421c36a814d04821d3c32385a68043296cadf80208097006c3139211000e0aec3198001003a0f6c1748afb0a3e09642f1828d04c9006e313800701f604d4000801d000e04540778633000200741ed80070c4e0214025801b0b09012e042804b0c66000400e83db0032045402790870c66000400e83db000e189c9088cdd029228b2042c633000200741ed8019022a013c02590870b02021208ac01d0096001c15d828f092204642c28081171502162488b8b17221e4c5be404b822a03ec3198001003a0f6c00c80070c4e04d40259211029233942848665010a17820a4d345083e107489a4135895e3082025c11501f618cc000801d07b6001c313813524223374248804a826b18cc000801d07b651ec00c4115800e0aec28f40fb8c66000400e83db0032001c31385b30b7619042fb8633000200741ed801900af190402b40f18326026a041c18d2825015e31384ed08e23942010c7911fad007e06b94128033007400386270032007c0108765242239e47288ce50cca4ea415a864b0bc2460c67d82108043189c02b8649000e015c9dd8021003e006402492810df255b41ab846080af008400f8019000e015c04180e580924a04ab680e388be072c2304057800e008400f8019003a044c32286f30ede1daca09818d00ae4a04230838b0269015e03980218c4e00843248021048e0062010c00700ae020c00e8495003e1c3c00080210095020e15d864a80af12bc00e8495003e1c3c00080570106013c0658a5d0f0e296a041c057000e006400e81130ed61bcca09801f00421dbc25184950e1e00040418353014601ea041c1a7189e33b40fd929b2571015e003801d0032007c089876f0c8a046457d88a706a60b4422e40218c4e086c15d83030502498c325401f803200740038627003e1d943d68e5119ca1994a3685e10d5634ec2e288832781007e00386270042007c00c92110c960124ab68483003a008400f848d000e192c15d801d0002059c025d39d00f5008600e848d0032007c024956d2502001c03985bb0b6600dc00e80010c4e484472885f70ed6013c3229413031a020c025820f282e0bac27780208097223c2c480a301e2120200fc01d092a007a011c0091df9007e0038627003e1bf400c801d0002192432584a305760b14025807b0046099c5fc8917045a05f41178549072228042f086bf0d7246540708663182600fc0718057009a10f40728fc881c7371c88a8e4481c3069c6b2402380020074003864b057601ec31386fd00964e7484693c70046466a03dcfd700db05647ba40238002007400386270dfa192c15d804b034e0b1432484a30d9a4f1cab680b505ae026c011876b0cc657740704023800e0b1415d86270dfa00740008d1100f6038a00fc0070b7616cc00c801d0002189c90885f71ca217ac0f584af0c8a1daca09801f0096069c0118233037e199c036919b002e57741d7815116e20522036c0a701ae119a025c04f0196291c3c68a5c8047189c00385b3003216ec2fb8645003e484400e8e510ed6504c0f585eb0002069c011804b0672313a025c01d0c4e17ac9088007067204546764023802257741d7815116e2026a00fc01d15f6))) (q (ReplayFast.packedGroup 6 0xf4400a862724220a1494081a7091e007c621860f052a006c3b7866304c9006e284855905da1374130401580320074319800107b6189c908800703fe16c42db80151cf2006c15a80210e8a1cfc3d387a50d8a00ec22c916107120e04120864700fe13b201dc01d0c6600041ed801b00421cfc00c86272422001c2d887450d8a005473c828508aa442462790f100a2036c0f781f5023e131428140218032001c00e863300020f6c0ff94090b6e006c15a8627002a39e42109211050a4fc49d4802108b2008c0fc8cfb19e20e349e38583053e234c10680b1016a032c0dc84c902ca00ec3f786af0ada159c7e0403ba3fa44fc047917d1ca900863138019000e16dc00d93a9003a18cc00083db03fe0ad400a8e7924220a1403784552212313c878805103de07ec05a819b20e600848698663091e183a010c0510032001c2db93a9003a18cc00083db28120ad42d8862724221eac396848f01d21bfc1de86c501b610ba00dc0190c4e005473c8007003a18cc00083db03fe16dc03d801b08b60e241c680a280370074319800107b6006400385b7002a07fc3138e792422072c2308c4f03ea1c8200ac019003a18cc00083db0c4e484400385b10b6e017400d87450e7e0ad4362801500920a5c037858300420f941068c43016202d403b92bf0076191c03484ec8077006400e863300020f6c3139211000e502402e85b700360ad42d8801500920a5c01083e5041a02d495f806f0e8a1cfc36291eb267a090492c84d101ee292c07490bd23ce394c0018e028043006400e863300020f6c3139211000e005414b801b00de160c01b91eb19aa14243d887050c024e7c0998260802b0074319800107b6017400d87450032189c90880070b621cfc36285b7056a47ac0ff9409002a0f94010864709da133c06b40218a4e1cbc01080230196287c50b80e7084a00ea010c3e5050a16c40108295222643c402880b5091e4034307402187ca0a1492c88e1041a02d491c81a11049005600d801d0c6600041ed805d0e8a00643139211000e16c439f86c50b6e0ad404a91eb03fe502466a85090042191c27684cf0996005406bc0a3014f444c0288434802b1c14074826100a200541b980cb015204c408f40218032001c00e800103fe50242db801b056a189c02e873f012a1dec32a80210f62029c0658a23142e289c50a8a2106f61b2c1ff87190585029e24780e914322df45ba81f1076a2b2a010c0190a12006c66a8007003a00040ff85b7056a01743d186030c0200845c58b7d164a2e4c05482f9163214b47b9401b80ba006400e863300020f6c3139211000e07fc14294090b6e006c01b829700de020401185850292142417683e70bfa2dfc3238129094209145ab82a48037017400c8007003a00040ff94090b6e006c05390a901c2035c0a4871b268a234c84c870b26ba191c27687110a2d035e00e8001003218cc1ed86272422017400381ff0b6250242db8509085a28b417680cb015207c442280d70c8e13b425085170652056c06c911281af001c02e80190a120bb4422842d2812007400081ff019628b40f880a90b6e4cf41f8815f027a1a5406840a7800e0074162848f21ee16045c5401b80ba006400d8007003a0004a0486d50c02029c1f2874f094203843238b930f0a2df2053c01900ba001c2db82c5003d017600380190b62189c00e863300020f6c9088285281216dc9f8864907a2128c05391eb00ba01240a982970316160c38286ff0f5e422c1b5876102221b1406d8015026620a430086670152553c207405d8032029c00383d1003a0004a0480d70f66123c0748c43052a017206bc0190c4e029c8f5800727e20f442d8801d0c6600041ed921103fe0a14a0485b70e0a1bfc24780e906d6014402e87af21161d8436280db002a10d451883bd0c26032c331923880bb0074319800107b600643139211014e47ac003828506d601442db864909460f442c18c4f03e20172053c00700320f4406b801d0c6600041ed81ff014e01240a98081004616142fe870b074e415c5f340a7800e006400e80012812038424780a681c33f2472e8aab1fa1035e0038019003a0004a0480d705aa325206bc01919aa1804003801d0002502464a80a7a1ee160453540a3891e310a04dd5370ce9024e2558754810b16dc29040838092077a02cc35b00b101be2548cdc80db17bc350406787fe0cc202cc365050d015e2b68ca8807b1ab45b5403b867a3dc2010c00700324fc41f28cd50c02286200fd1ff20520a54120401b8c4e0d1a00cc01b0c66000400e83db0032007c3cd80570e92001c31391eb242239443328595004200dc66e8c7708b1008600e801b0c6600041ed8019003e1e6c3138ce50cca17840038e51242247ac02b821b0421007e0038633000200741ed803b0036189c908801f004247ac09a803d091a019c07f93b8809f1af40c7403d804218cc000801d07b6006400d8745110500ee010862700ae2fe43198001003a0f6c00d817d070600643a48007003e04d439f80950076124401e846d019628c404d403d803a1244010862700ae2fe4319800107b6006c0be838f070600643a48007003e04d439f809500761cbc04d80f10c8e08bc276804f092228044948d49092256fcabb80ca80772fe448b8797072243a480a82550cd5008600f80210076001c00d86270c66) (q (ReplayFast.packedGroup 6 0x46648f7825b01bd01a62888ff080331eec80b9590802b011c00a928100310056940801480bb04840374037806e01ba00ac0470186011c00a805d00ee01a471c8e412bce38ec2b2861700fe2dec71b810900f501a602e8047010601dc00a863300e204dc05e91ef0d02012405e8c8900d1020e03b805d008e00547328e5f09fa397c25e81370106445c714407780ba011c00a80771c7238f433c8e4080ef021403b8046810b017402380151cca19ec730407b89fa4e6442a888b08ea196c29c4069991e02ba02ec05d008e01a4017863300e201fc00a807a80ff012405e848b2a6e319203dc20526d101a602e8047002a01dc034850480ef00540348e8880bb011c00a80771f0601747be407780ee01fc6a08d43017a04dc8f78c8f00f501fe03b8049017a00d409b94fb23de129c245807b0322323c2118d2c80f701240574077808e01dc00a8069809202f401a813729f647bc253848d2a6e4d3c45e89e104aa068421b91092642504407e80691a76214c2444077802a3a1a037c297172d01ae3f995aa80d3208c8af810080cb02b4684404d89fa157439d851a807700cc24580b7116500b63fc87cd00c9008676d81751c61007e064921e803b12fc46b87dc803754dc69e40198032006c00f801d0f6a045c8d28e5e803b00047f0877b003a00ea00fc01b0032007c08b8001004100760bf819d0039007e00c801b0d2a15cc33e80011f160fb410290dc803b030422594d68037006400d8ebd003a4a0c72f401d803a1ed4000800b1fc1007652f8e5f005e00047f08a5f1cbe05bc01d8a5f1cbe00047f08d431a82030437a804d05ae40747a5401b8032000400d801d0cfa4a0c736401d8f6a19f42438ec8803700640008a5f00421a5400c80010cfa006c7c5952700e6030437a85731eb200b46f74019803a19fc00f801d003201ac037867700d201cca9384bd09fa4a0c7298d751c52082c03b406b803e01ac00e8147005e47b203bc62122ca499c32e85ec80d7007433b80a1003e297c0358c751c72398406082bf2a561bd2035c01d00bb4aec8c040198032007433b80a1003e0174034806b00df4a0c71c406b897a03046629527269e114416b82c122d238a2034d2831cc1017600f915d028d006600f801d2a6e0284000801900964bec6dd80bd09160492025c0c1198a0afc22840198cee12f43bd80010032030437a804d09fa0b5c881808a803f19f400ec00100ba007402e80010096007c7a88d4f1a9a1dec0358de700d21a1c7f3406b8002297c0818e64803f0174000801f00ba012c27e82c50002297c73282f10ef600642db83d1267a1cbc01793ef02de492c761405d8d2a012e00080a100963e0c02e801d828e4a0c00e8e6480bb00040398de70182353c15f86f505c20b940268f510416391ca948fe6809b030437a82e505c2332490f404b809a0004025805d00624a0c035404b800201bc4d78f310096318c720404b8e6e012a037c05d25061c4c015806b9c9e1cdc659405d896a373a026c5690002013402e4069817a32bc0c48137191e44aa02eca5f1c8212d486e404d8ef6000406082bf08961bd4a3a8a170f0a289a01dc67f1ef9008633e8e6c80371a3c37340198032006c7bf867f1fcd007e2b08fe0803b45747f0401b8cee1a447c140198d2a013433e8f90800f085c23240018c66189c003801d003200042db94090b620f6c00a805d00361d9415a801f004221143a286190c8e01a411b87a7007501a629583ca8077008400380190b62189c00e863300020f6c00a801b0e8a186432384a300ba16dc15a8845003e008c0ff94090eca45bc06580a9046e0a5caa787a3188611a403b91e71592070c55240218002007400c80070b6e16c431983db002a006c00f81ff28120ad43b28cd50c4e45bc02e9211050a4fc49d4829f004245840fc87a91c5a33ec9e38c43091e05ec0548559217e0f12010c765050a47143d6836b0c0618049858d81019600dc9cf401f8eca189c2bf81a7230614d423b401b802a006400e863300020f6c313800703fe16c4a04801b003e008c22f85fd0b120084034818f23ce00ec57b857b1f9101a60d8810e8077189c0c791e71592071432386d50bed008600d8019000e0074319800107b607fc00f845f0c4e005402e9211050a5024010930b06d6444c01d8049147e0e14839818f06e100ee011848f00d500863138019000e16dc324801d0c6600041ed9211003e16240ff801b004617f422f9409002a017414280cb046e0a5c010820d1886099403b919280430a5c11b805d24220a142d891ff004201dc1c98613201a0992010c23711a60a5c25188290c02199c054869b2a9e479c0de8aa8803f0064003801d0c6600041ed8627002a01742d892112502007c01086470bee1b54247803b1885008600f80150c4e006402e8007003a18cc00083db2422008401dc0a701a6444a010c01d000e00643138015250216dc32484a3091e310c30991ff278e304c8cd86631a2207dc0f8813a803f00549408019000e007400081ff2812006c313805d0b6e4fc400f848f18862e4414a845b16fa1e4464a401b8c4e006400a805d003a18cc00083db2422001c14285b10b6e0214162815700360084251803a80bb0bb4721403b836a13741d640218b6e0dac889814c8037001c00c8085094616dc2d8801d0c6600041ed82c502ae) (ReplayFast.packedGroup 6 0x5ac6b4404b800201d425b856d02262b5c9bc8d688083006403080950036010402595230109033e15f80ef0e921a64abe4085800a34a46b9404b800a35cc017856d00ae2b4412940418032018404a806107da0184805801900c2006c0508041018254dc02a8cc513c2012c71a82b7051a0cd40088a888097527c06c8031276e534c43585a923fa1bb46bd404180320184050949f009603ea00fd0bd1ae5006600f8019019e018400d80050082000431a943d153a00246ed81b10c3e548c8b58dd68083007c00c80cf00c2006c05080050082035c05d805529f24ac4042401f8032033c030801b003e0ba400080051e7a15d485e8d7300aa47946bb8083896a03c200fc0cf00c2006c041801f1b3237440f9814e803f018400d80cf003e0322041c0cf0036020c6cc875b1ae1020e0028019019e018400d8f3d0aea05dc06d80e70e2635cc6bb86210d6a4aec9ab872f0cf21fb43dd8d790106328c6b640e782ee42ea06dcf3d02ee001485d87131ae612dc08488a90b364eaa00fc02f003d006600c801b019e0184002810d017618d46ab80db287a002431e8ddb01f2362206dc0ff01b636443398d8e81b715d406d80f91bed036e28084b711f9006600d80cf00323cf400080db217a35a206dc575217a35c406d80e71af50066086810f003235a48fa8d90803315d40898d7d1ba200bc89d839b1d561f6400c87d0822712dc2e484c0821f35ac6d18d9900162b5a086c0e10b9a366206cd0bd1aed033e030801b019e18d406780d900c2006c0508117021a314c087821d1b05043e3398c5308f6061c0b8943d0db612445cd8463160104362718d8e81e313f4a638d7a81b3018418b80cf80c2033c00d80d901e235c42718d6881e3146485d40cf8182018203acd7d005e015a030c047003601846de801b000204b46e14061803600046e184b700c212bc9b480311b4e496c62e81b302ca26bc0018d8480c3011c00d80011b8612dc6948d6e8037006c023801b01e2018403a802b0002033c871406181e2018400d8c25135e00ac079d4ad01c2015a078c01b008e4a0c030c01b00c203c4023801b0056000405140f1805639241e640b18002011a030c061003602c400094b7019f12dc25a8f8a81630184000801b0056028c0308001003600ac9b484b724be42ec0b78ea68147477472040618036011a00fc17900ad006e058802b000a006c00f8001287a0184a7b8fcc80c32a740c88005287a000468981b100124bd475d401f803602c40508d630056007c030408581764d3c17080552a6e00e408c811f2a0d01860789368803f001405d801f00c2002408a8d571fb2572c82c8eba80c302ec00f8f6101760154a7c802b1aae2fec02b401b8162028400d8061039e12943154061a87a0214004863d014652cc028803f001e005c54e819101763f1c17480cf013e0c0415e8061035e277c8018319084231441c080f280c3001401581b910920df418c861b04ce018423787c70b524e647a14085a87a02ec36d80cf039e0ae42528084814752cc028800f002e2a740c8943d000a02ec68981b70362002431e8685021a3ae430f8f6101463e72086cfc705d20c041b59003063231441c0834b084218f400480f3a79a03ca07cc61f014503ce07c816524320742067c6330d2d006e05880bb1ec202c401580cf01620434087800501760284339801b022603cc02a934f2a0e0b8408fc0550072060406a921b0efa1762079c00500123f3c7a385a901e5044e0028113007204640048fcf1e8e311c7d0411980aa22f4204811b0d4a1542087c10d016202ec7b080bb0056045408780cf819e4c9208ac02b019e47e2087c673021e044e3618e98821f19cc015805702d6038477c410d816202ec7b080a10162007c08b8f8f0f6a04343398ec8821b00ac2808362803f02ec8cd800f29e20b940d38fa9030e128c09c9547003d033e0b28056816342f40868001005602c4067810f29ee39aa087c6851f1e39a2067c10f2016033a087c0050002395425a84fd276e21ac9788e58819f57a401580550ba2122426a91f129ee386a058c00505d2000468980b11cb2387c54c819103621cf2058c0cf000a02c40678d1305d22a640d8802b00ae1a1412b40cf80fe001401580ce80ff0ba402a807f1531043685e802b021e2d1c710810d0056044605e8056821f00140158b471cb6527c086d5e726d1042602a81b12a0601a454c92490c9504069db8e6c81af035c6ee40ff8cde368a064c0c91af9031e01c80c71ffd03ee24b80fa81fb03bc3d740fb998a14bc9e7835506a6499207bc365272503c625b814481df48dc3b8874907e503a602a88bd269e4e344f081ab02aa093a073c49b014503960558ea0814705ac28080a281c700e4aac80df0bb103860bb817115ad017e02f848881bf096cac940db9ae235a4ad58d7a81b3067492590f30e21035e3398dda81a700146ee40c99af607cc6b54007a32a1ca400340c3834e53c406482e529bd02f60b2816b23523832058c6851cad028e051865e815b144424940a78a02188482740a38736218204ac0c71ec1021618882e90cd9020e05f92a1076e21d203fc5d1041219aa03ec33f058a53f40c1807d149634ec92a83a10e960fd203ec33f04910196024812300ca01f203dc049036233a435e86e116a101de02484af016e4bac8c7897f05de)))) (q (q (ReplayFast.packedGroup 6 0x1edc39784bb07ee01d421d8a8919be466400840d194be05240128015035a04da05fc047028e02fc0d98c6300320054631813702924bf442788470f764aec68180d0836746940a340bf828e02fc8d29283029102fe05f81b3250600920d9c01503664a0c09b41b3a50606b600c88b928a102fe0a381ad05321f64ac087bb28a202fc10980bc835b0054021803b05ba06b40138f9500ae497c06c41ad897a13f493740e981d2033a0d4c8cb242d068e0ba842a83435664ad5419f8e760e6c159417fab5603620adc14520960022074c0d901d21cec0ad404da5fa2134821804d02fd066e3568c4c83271a0c004418d84164082047c175011d05e6578817882ff087402b417d8b4634da07cc0f901b505ee2fc8bd482f303e4067408fa13e023a0aec15d02c60f641ea40ad8ae2060461284af028e05dc56d8583184a02b20b5c16b02ea04ca0b9cc61028d05b608a80f90191059e85e813682bf3d840a3415b8b4600a413a87fa80cb0f7c0324077a5a601da02cc35300b10346099925f0211000e00180d082b3000ca884157800646f20aac003039101b6001806c82a7000c67e415180062c5a0a7c0031fd505360018c9c828f000c0a3414b800631c20a4c0031cc905160018e628287000c787413d800632f209dc003198104de0018d74826b000c70c413380063812098c0031ccd04b60018d4e8253000c661412580061a72091c0031fc9047e0018de48233000c7a7411580063f12089c0031fbd04460018fec821f000c786410d80063e0a084c0031cbd04060018fe281ff000c78440fd8006378207dc0031fc103ce0018de681e3000c7be40ef80063b8a074c0031d7d039e0018f1081cb000c76040db80063b0a06cc0031d25035e0018ebc81a7000c76240cf8006362a064c0031d6d02f60018e9e8173000c6f140b580063f72051c0031e15025e0018d46812b000c7e0408b80063752042c0031e8101ee0018fc280eb000c7294071800634b2037c0031f9101760018d9c80b7000c6dd405780063d2a021c0031e5101060018f528077000c6d6403380063b52012c0031c5100860018f508033000c71c400980063982002cc75000742f400481bb00060104042800100320014245803b279e00d401285832bce39b45d39369173a41dc018806f0041009600c80850002000c020800500760024012857b006a01cc2f380bd022243ec018918b00e2126414b806f00f617a40908e0d0ca6393a002c005003201cc00180850002396c61f807710760252012c01900e600240018085000239042578c3f12fe01dc798816526363e2a004c05b0007000c8fa8003003201cc00a808907c1000e0128681010a006401980b71f5a01cc4d780410076000403b84af12fe059461f944b00320054004804300063a72021c07500624b9c0724025896e1a0400c80730ada01040428001000a028c9c48e37004a00c44368af31c4a219426a805c8083021400080190082010c03980151e36015c3ad8e7280af010c0428019095e30fc4bf808b02ca015a021c0410086006403992ad0032005404280010d263baa021c0410d26010a038c01900e6005404280011c6200cc25780b700ee512c08c405b803201cc00a80850c6601c40008ccf0012388401984af016e25fc03b80e90599010e00c8073010a000404b8e41006612bc61f80b712fe01dc7988fad1f1626bc0a5805a80831a0425b8d290032010461f80b48083010c02080850002006405a8077095e25fc0b2867901164c6c7c340b580821c52021c019008200540214097810a000400c80151dd502560028085000257347a34085863a006202ec05d09ed020e0d882cf23c101d674688571e550186067858080871a04197404180e6006200fc0b92335006e3b2916f0cd612ac23e91ca8033010c0e0806100323fd4002801b0082007a00dc0430382006a021c001008601d40698095184a01d402180012a5a021203ac075184a020c021800100ea025c08b8da31ba205dc18f82c71b6a015e0188056812f000402180831b22020c000804309c6374204ac6810031020e3408075184a006203ac0010086020c6be80951b4605d403a40958002020c0218d7d005e0254a7b8dee812b020c02180011afa497c6c8816f00e9020e34080408087010c00d8083012a309400480050056000434080971f4102569418083800a010c85e8001168e396a021c0950106010c85e802b000252dc6128e210222579a04ac083008642f400d8a5f0056000434986951ce639ec227874907a238c49b4805725fa09bcaf3816510a215fc04394290401020e041804300560004a5b84b5012a3c543da809782ee015a04ac0010056006c85e8095012e52b402b80e102d63aca04bc0f31df1025617880cb1c9e388445e857502ee06448bf9141022221bc0804083808642f401592830002393c9b480572bce05c492f8e0c8097095467640438d02006a020c04b00820064030801b012a42f46bb8043010502562c180951aee00046be82bf0cfa025c5ce8d7f0e5e059422680fc812b00bc0008095005e3aac0ba84b700e902568ee8da280cf06c445e404b803601040308019009615b404a852500320ec403080a12a6e0154ac282e9016a01fc24b93cf02e6136c2a78d5d088a0cdc5f28c0500ce2f4204ad41b019200bc85b80568097506c02590b71ad6) (q (ReplayFast.packedGroup 6 0x1d4022807c80d700bc89287d521a2041403d806b0109020e0a2810f022a49b498b407da22a01e603a8009031a009203bc9df19d901a61af91eb00d23e5a038c11917fe048a01fc03f07921a2c096404d80ee01c403b805100aa01842888003010644e435f86ad03620ba454e80171ce20594029804d0bc24d042c48707217604d4098857d00110136001807700a201540308511010644e435d81b105d22a7400080171ce205940b1802f00f20e840a390bb026a01340a24079836214440b1912310661ba40ae919480ef4794174800280e301cc02a848e805b09d4016406b8b460a7200ac175002901a631685e08097012c1b5406780ce2fac1bf8a8e80cf0de41bd8a9e80c3018400140658daa1d32030cd130161017e20683cf000d01760db953a80b700642b18034809f51cc4e383ae809b05dc2b88af080930ba4142829124ee111421c8264807f54dc038402f807e00ba021c2e9200202cc6288051035e2e6201fc00300020c7201dc0db0792032200ad3170fae450400a402f802200fc0b38011023e011c05d802f0b3616a401d8a67000500be08f80471fea051c39d861f005e18ec02e88a1114a05dc80b885b208606841cf80e3019d00fe08f804701721684017805d217a18242b88137109a3fd48218172805f047c02381670072314ca1081170076051c0cf80ce803b3f1c174934128723144059916f0b260c6495a829b0bc10046000800380220074001401f829e0f2408a401d8016358c05d80731ec2051c00e8117295a060401a848f0b0615c496f401d81763d840a3801f006a15c40b683c90039007e05d8f61028e00e40398c53030e031c247801f005e069c102821d02fd00be17880a1015e02cc09c801700a20b9417e84f90c2a300404b401f829e03940558114801702ec02c88bd2a6e015417880a11ec200e40a3800b01aa277c0c085d924364c943be400b801602ec45e81911ac601cc0bb857102f24bd4072400b81764d3c16b88bd0322358c0398f61028e002c087805d003e019c0c093250099007e0a38ad702aa01aa005c0bb1ec2051c9a782d7117a064402a8d6300e6045c00f8c530016047c067817100d5002e0058171009a0392005c1590015000e0088003005e42f4018c135028a07cc0a4402f800600bc01b92ad006900be018800300e600bc09a8149026e15c4095803f25f6042201fc073026e181c01590e6805f00c40018073007e017407981750086506c017404380e6017406a8055008633a40d891e52a061054a6a859b0239010e039805d02ea03cc017c0fd09fa00ba01fd2ad0062000c0a190bb02ca46a497d80fe806f05241e480748063000c0398031026a04dc099816b0a7500d60a183c9004500c600181a3217500be25e86212631006607f80fb0c3a025200ac5712359000e06082f10142000c2258015003206740e383a11b6e537c85e8004803301cc0b392fd108e00bc28090bd028a052444292bb00ea527c08440158006062422580c1002a067492f8061040500560018189089601cc00a8137019e2b442ad855d0e0603f200ad2fd108e212c00c802f0a0205bc0a486212576217c08484bb002900be22580c105e2028406d814d2576030c06b401988964bf44289147109a410c01580c105e202848be8091000a030c084400b80564dcc0ee855d0e76044a001c14716c2000c00590bb0291002e060807300150056a4f80748017002c97e884721760d9c099400b826e002c06740118022011c017810d002a03bc612801902ea065c05e941b01e212f43109188805f00540178037006a01242538c25255a0524002862100620b1419f807d12da04cc0b58501260a4c6444092f50976212c0c8807508d602bc2cd8a2b048201e4a184031804a514401891d2806f00bc00a8c25019615c461292ad026e04ac01592fd10a221dc04384d51f7a533c03a803f00bd00be00a8143006e309409a8c03025200bc0218acd15ae506c07f84bd09fa01f488b80328087309409a855d01fe506c9f68ad6806f309409a810300b9005600a8046803b03e40a740158366005400c84af01de04340a38037016e01dc82f944b01e2010c00e80bc806f051c00a80ef02ee016c095857100564c5443b92e70a0213540788607017900560a38015084a15c40458035006e12bc05b8b4900ee25fc2c18065149100de0458049028e005421281770ae206cc0a4862105ba013c004803700ea12ec0559319231204cc27d810901aa1af40d8816301be4792027c67b029100de0028149006a0124253814702ee122c579852f11661d7c2ea809b0152074cac9804f006e04840ea87ed257633dc08480690265013e16592c5009e2b2204dca9901364ad408d818f0b06212457b408b828e005404580bf01e5022e00a81b3028e02fc09b80ad011612ec0a381770c4203448c480e3a95a03f2056c055095e02fc31082dd01a2512c05680a901c503460bb80cf02ae14044309304817f511c8cb92fc802b06cc09a8143028e02fc02e8147002a059492d8033005209bc10582dd28a2202442d80eb102a08641df82fa817f12bc0a180b700ee512c07f8ad7097a097200ac05d028e4bf4427884d0f76410c8be80ff295a0d72008c047017e42f406882c514be001400a8137029605246508189067e04c42b7802b25fa211c31092bb0212497c099850127ea) (ReplayFast.packedGroup 6 0x1ec49a98a8c801f000400380c1002200c41748a990a4a003c009c3552549003e039801100620ba454c80011a1a03dc09a802f025601540a282f10142472408d84e529d21ab47cb85d1212211f400485a11529001ea1c80028003004c00390bd0001001e0c081170022003c00980bb0ea2051c003802f23b247e423180710b0a020439d8b9b182d003e001800f017652cc0c282bd2865003e0078013000304c40038009000600043418144801f000c4918013283602042c28183001e001c039849515fe02240ba8078801f000c1748089000e004c039805523ca16140408183092e01e40ba8afe800f0bc40508007001b1b6c0014007809a000c007800d002602042c282f101420004174830100d6024c00a866b0cd2174c252802706a211141c080170ea2051c00393c5146d009e00982f10142277c1b58439081a553c42c401780260d4422283810ea2051c0038342802b0004009841309620312007c00d00260bc405080110176000c17483012966027c7e3806b169a024c00b800f057a50340d28147002a1dd4062809902c1005604085850cd2129404e805f146d003600980810b0a179c17880a100e6000c32a800105d20c04035800d23fe00cc00a9361004d0056009800300020ba4006803300e6161404082f101420c0403591ff002a1954017812b024e04f409d80e7021e1ccc5df8bed284e09341288b5d0c063062013ca87151e2a2c0138aa08067019438d8068804f0fec1e0878d00f50056017836d025e04fc547836f1515003617880a100060ba4180806b0002004c04085850bce01cc00a800d06da04fc0334015890228b40cd93450e3613949e4874d0dbe1d72006c00305d2000432a80130102161401782f101ce0404088812509fa04ac4568811001a054c39c851b10fa221c8119147294a4c5c037943d0261003603982f1153e2fac5de90eb07f600345ad401385e202843bd804d0106000c2c1865500020ba4180806b00a600cc00980151132009c2f3803d20c2452c3b3900300ee0c4c1b6870500861ecc274901f0ea62d54363815317d62ef41fd824d024a0b7c40888ac807b0ba4000865500e600bc178824b0512338c2e982d30cd60c4c5428ba104be04bc0368ba2804f000c1748899002a004c0a3804d010600cc02982f101420c0403580010b0601cc017804521d641bc03e830b061e00f41a98027009500f60358077086e0e44156901f007a1d4a03ec0830006014c00a804d010d0116001801500a6004c0008083009a00cc16982e90602000417880a1005e0c4c220845319da009e0c8808a802b004c0a3804d010600cc02982f10142000c174830100d600042c1802f004e015454c87df05e606444ef90612b8e422c1898043002a0114a368701087a1d4c52280698c5e19a2022c2e906260db410a8655005e0bc43d987b10ec2407c6ad875316be4e74363833b08fa2d54136817b06662064408804505be10041fd8bd8808b09ac5dd40439132174438286111ab61eca013c00305d20c0417880a100860854009804d010600cc03580010caa160c3bd84e9004e179c44c8291050a41848a5876711a601dc1b687050f66407c3a98b550d8e0cec02281531779011612682790ffa1ffc408881b05be0ccc2008bc6804f051c17483010caa0bc4050807300d21254ae38bb916962ff4377802708a6403c1868a9128da1c3436b8240804f093401782f121162f945ef83fb06ee0c841da83b310262bfc5e8812701da2a4a009c2f10142000c174830100d611340098a99004e49dc14880692b8d009e00182e900262a640298083009a009c03e85e7008901f600182e90026013417880a1060201ac54c84e9089a0ec4041803300a6000432a85830ef6050403e8be9176a042c2038125115a1fa40cc819509b214c429980750352045203ec07305e20ff40468125115a22d43f49095020e10c403e8a86811b0ff4178807a80fb0db409f4027802611341d8804d010600cc00182e90caa160c3bd82f116422c7c1fd802700f7049445688b51022425416f834901e9009e00182e900262a64226804d010600cc02980010bce01f403d4013805e020c0298191002600540d78003009a00cc17880a105d20c04035800100fa4decae3802680fb00bc15b80268027004c3a38741035e0bc4050800305d20c04035900326f601f41eb83eb01ba1b22009c1af089a0bc4050800305d20c040358083009a160c0c587af0ec2023458e900326f602942e5800305d20c0417880a100d606bc801870506d6236400986ff00fa03740418073027e0134029808f170e4874642408f832200cc01790bd02121acc03a408d81061134001818b032201340198053000200bca3694e3056e022e0138014810f50e40224015801200540514027804e00b2019c5710aba03fa016c145026a00940be812b0059009e013808d0fb21fe4043803302fa043a043c12b011d014e17880a100060ba4180806b010601342c18073017652cca1e8a9d1f8e014c95f81af00ee400c87583911005020e0ce8aa3000501f636291870b9e1f6a03cd0bd0269014e02980a528c901ae1aa8361035633b2022c001005e01f403c802f00d644943e890230106015c04294a9008a12e423c861b129d020e01382750146033405a407d828a048c08a8ad5023101ee1748001005e0c4c133808300d6))) (q (ReplayFast.packedGroup 4 0x2c00c8a9d2966087c7e3801300a2015c1b59555057a08740a34003800e000a004c0010075001e05d8059007e0bc4050805d26160dac00082e9153a087c00e8191000e051c00780e10012039408787370aee0d9c29140098176016401f82f101420174985836b05d2087c00381470002007454e81910012003c39a80e1163a108430f8015073634fc06c4015878e20d480b885b26da4e5c10580d8801f039c08881510082034c0b4820b26da202c3f190b4801302ec02c803f05e2028402e930b06d60ba410f8007028e0074a1e8073005e118c248875100e21cec5cd8c0a800f02ec039834b057a536a002c02f0056003c0038009006e04d403a8011028a000400282f1014200bc8ba806302121f1c86080150092056a00ad033245a04cc8f381a1028d003e0038009005e01d40088145004a00a409a80630f8e430481f4009800e01d401780610212529442a84b9000204cc283801125e20512003c011000e030401882e9153205140078131002a1a0c00485d1223a0d343354015800e03040078131002200c40a2807f0325003e00380c1026a01cc017812b002200c41748a990322051402a80010266001417880a11132003c084876500fe06d49a0916f009e00242ed84ab005a418433885cb23ce051c1cd8c290fde07342ad91cb0036) (q (ReplayFast.packedGroup 3 0x440028003007250840a3800700c2000401781590eb1001e03082f10142000401780e50226046403886db029e12f405340038016001c001803f01760bc4050800f043e081400f8035001213f402d8b1510fa197c0af400f800e000c01f80bb05e20284000800f003e03940878119153a52cc7e3820b002601441b5955506fa0af430d81470736509425f400f800e000c0078205002a3ddc004401580420f24042400f800e000c01f80bb05e20284000802f05d22a74a598fc7002601441b59555083e0af433581470b8e003c25c93fb10aa430481f817e801f008c0648c470109001e001803f01760bc405080010226) (ReplayFast.packedGroup 1 0x11008e42f400880050006314c008800500060bc4050800100e600e4a108147000e002400680e88013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39786 : (runProg 6 (evenMask 217) (s39786,get4 s39786 0) p39786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h34 h36 h38 h44 h46 h56 h71 h74 h85 h98 h103 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s39786 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z826,(R Z4776 u8 8),Z826,Z826⟩,⟨(R u27 Z1564 27),(R Z5771 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2681,Z6921,Z2681,Z2681⟩⟩,⟨⟨Z190,Z3745,Z190,Z190⟩,⟨Z1016,Z4914,Z1016,Z1016⟩,⟨Z1811,Z6092,Z1811,Z1811⟩,⟨(R u56 Z2869 56),Z7296,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4032 u8 8),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1230,(R Z5151 u36 36),Z1230,Z1230⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6482,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3091,Z7457,Z3091,Z3091⟩⟩,⟨⟨(R u74 Z702 74),Z4488,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1421 91),(R Z5459 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),Z6764,(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,⟨Z3270,(R Z7664 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z910,(R (R Z4807 u8 8) u22 22),Z910,Z910⟩,⟨Z1606,Z5872,Z1606,Z1606⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6944,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z297 u69 69),Z3810,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1036,Z5040,Z1036,Z1036⟩,⟨(R u101 Z1890 101),Z6280,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2916 57),Z7338,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5261,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 (R (R Z2354 u38 38) u42 42) 46),Z6524,(R u46 (R (R Z2354 u38 38) u42 42) 46),(R u46 (R (R Z2354 u38 38) u42 42) 46)⟩,⟨(R u121 Z3138 121),Z7487,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u71 Z755 71),(R Z4568 u36 36),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1476,(R Z5489 u22 22),Z1476,Z1476⟩,⟨(R u34 Z2553 34),Z6790,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3300,Z7703,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z931,(R Z4843 u8 8),Z931,Z931⟩,⟨Z1641,Z5996,Z1641,Z1641⟩,⟨Z2796,Z6980,Z2796,Z2796⟩⟩,⟨⟨(R u71 Z387 71),Z3859,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1137,Z5085,Z1137,Z1137⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6319 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2943 121),(R Z7374 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,Z4296,Z618,Z618⟩,⟨Z1351,(R Z5363 u36 36),Z1351,Z1351⟩,⟨Z2412,(R Z6610 u104 104),Z2412,Z2412⟩,⟨Z3188,(R Z7531 u104 104),Z3188,Z3188⟩⟩,⟨⟨Z781,Z4664,Z781,Z781⟩,⟨Z1513,Z5584,Z1513,Z1513⟩,⟨(R Z2591 u98 98),Z6826,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3339,(R Z7771 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3665,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z980 91),(R (R Z4869 u8 8) u42 42),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1657,Z6048,Z1657,Z1657⟩,⟨Z2845,(R Z7012 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u74 Z488 74),Z3885,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u71 Z1180 71),(R Z5117 u36 36),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2214,Z6388,Z2214,Z2214⟩,⟨(R u121 Z2979 121),Z7425,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4384 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1388 91),Z5405,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 Z2438 46),Z6702,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3239,Z7564,Z3239,Z3239⟩⟩,⟨⟨Z810,(R Z4744 u8 8),Z810,Z810⟩,⟨Z1541,(R Z5670 u36 36),Z1541,Z1541⟩,⟨Z2644,(R Z6858 u104 104),Z2644,Z2644⟩,⟨Z3445,(R Z7810 u104 104),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3521,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z830,(R Z4787 u8 8),Z830,Z830⟩,⟨(R u27 Z1571 27),(R Z5776 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2688,Z6928,Z2688,Z2688⟩⟩,⟨⟨Z247,Z3750,Z247,Z247⟩,⟨Z1022,(R Z4982 u42 42),Z1022,Z1022⟩,⟨(R Z1817 u103 103),Z6096,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2873 56),Z7304,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u27 Z528 27),Z4060,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1238,Z5171,Z1238,Z1238⟩,⟨(R u37 Z2294 37),Z6490,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3100,(R Z7463 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u74 Z709 74),(R Z4516 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1425 91),(R (R (R Z5464 u22 22) u36 36) u42 42),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),Z6770,(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,⟨Z3277,Z7679,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3577,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z916,(R (R Z4816 u8 8) u36 36),Z916,Z916⟩,⟨Z1622,Z5954,Z1622,Z1622⟩,⟨(R u101 Z2732 101),(R Z6951 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u71 Z334 71),Z3817,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1040,Z5062,Z1040,Z1040⟩,⟨(R u101 Z1899 101),Z6288,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2931 121),Z7342,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z582,(R Z4196 u22 22),Z582,Z582⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5334,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2389,Z6532,Z2389,Z2389⟩,⟨(R u121 Z3149 121),(R Z7504 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z760,(R Z4588 u36 36),Z760,Z760⟩,⟨(R Z1495 u85 85),(R Z5507 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u34 Z2560 34),Z6795,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3309,(R Z7709 u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3633,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R Z4852 u8 8),Z935,Z935⟩,⟨Z1645,Z6010,Z1645,Z1645⟩,⟨(R Z2800 u120 120),Z6987,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z396,Z3864,Z396,Z396⟩,⟨Z1141,(R Z5091 u22 22),Z1141,Z1141⟩,⟨(R u121 Z2100 121),Z6338,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2947 57),Z7390,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z628,(R Z4316 u22 22),Z628,Z628⟩,⟨(R u27 Z1364 27),(R Z5374 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2420,(R Z6618 u104 104),Z2420,Z2420⟩,⟨Z3199,Z7538,Z3199,Z3199⟩⟩,⟨⟨Z793,Z4684,Z793,Z793⟩,⟨(R Z1526 u22 22),Z5601,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2600,(R Z6831 u104 104),Z2600,Z2600⟩,⟨Z3353,(R Z7775 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z173,Z3689,Z173,Z173⟩,⟨Z992,(R Z4876 u8 8),Z992,Z992⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6060,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7027,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z495 74),(R Z3984 u8 8),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u71 Z1184 71),Z5127,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2221 u108 108),Z6396,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7431,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z674,Z4428,Z674,Z674⟩,⟨(R u91 Z1392 91),(R Z5431 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2443,Z6715,Z2443,Z2443⟩,⟨Z3247,Z7639,Z3247,Z3247⟩⟩,⟨⟨Z814,(R Z4755 u8 8),Z814,Z814⟩,⟨Z1545,Z5725,Z1545,Z1545⟩,⟨(R u56 Z2648 56),(R Z6862 u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3460,(R Z7814 u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z866 65),(R Z4794 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),(R Z5793 u42 42),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2695 u120 120),Z6932,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3756,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1028,(R Z5013 u36 36),Z1028,Z1028⟩,⟨(R (R Z1867 u98 98) u104 104),Z6236,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u56 Z2877 56),Z7311,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4084 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1248,Z5180,Z1248,Z1248⟩,⟨(R u101 Z2317 101),(R Z6502 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3105,(R Z7467 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z724,Z4532,Z724,Z724⟩,⟨(R u91 Z1429 91),(R (R Z5470 u22 22) u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2523 121),Z6777,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u56 Z3282 56),Z7683,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3593,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z922,(R Z4827 u8 8),Z922,Z922⟩,⟨Z1628,Z5970,Z1628,Z1628⟩,⟨(R Z2748 u85 85),Z6957,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z3829,(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5067,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R (R Z1957 u98 98) u104 104) u110 110),Z6303,(R (R (R Z1957 u98 98) u104 104) u110 110),(R (R (R Z1957 u98 98) u104 104) u110 110)⟩,⟨(R u121 Z2935 121),Z7350,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z592 74),Z4248,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1330 u10 10),Z5346,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2395,Z6584,Z2395,Z2395⟩,⟨(R u46 Z3166 46),Z7510,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R u71 Z765 71),(R Z4612 u42 42),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1500,Z5529,Z1500,Z1500⟩,⟨Z2571,Z6802,Z2571,Z2571⟩,⟨(R Z3315 u120 120),Z7724,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3641,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z954 27),(R Z4858 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1649,Z6020,Z1649,Z1649⟩,⟨Z2804,Z6991,Z2804,Z2804⟩⟩,⟨⟨(R u1 Z424 1),Z3874,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1145 u85 85),(R Z5096 u22 22),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2112,Z6354,Z2112,Z2112⟩,⟨(R u57 Z2953 57),Z7399,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4332 u22 22) u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1379 91),(R Z5379 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2429 u103 103),Z6678,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R Z3208 u110 110),(R Z7544 u104 104),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z801 u8 8),Z4704,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1531,(R Z5610 u36 36),Z1531,Z1531⟩,⟨Z2626,Z6837,Z2626,Z2626⟩,⟨Z3372,Z7790,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z180,Z3696,Z180,Z180⟩,⟨Z1002,(R Z4886 u8 8),Z1002,Z1002⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R Z6070 u104 104),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨(R u56 Z2861 56),Z7031,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4000 u8 8),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1201,Z5132,Z1201,Z1201⟩,⟨(R u44 Z2233 44),Z6458,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7436 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u46 Z681 46),Z4444,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1396 27),(R Z5441 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 (R u44 Z2448 44) 46),Z6720,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,⟨Z3258,(R Z7652 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z818,(R (R Z4759 u8 8) u42 42),Z818,Z818⟩,⟨Z1549,Z5750,Z1549,Z1549⟩,⟨(R u56 Z2654 56),Z6878,(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3472,Z7843,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z904 u22 22),(R (R (R Z4803 u8 8) u22 22) u36 36),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u91 Z1592 91),Z5845,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2699 u120 120),(R Z6938 u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z293,Z3780,Z293,Z293⟩,⟨Z1032,(R Z5021 u42 42),Z1032,Z1032⟩,⟨(R u37 Z1879 37),Z6258,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2881 56),Z7318,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u91 Z555 91),Z4100,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1252 u120 120),(R (R Z5212 u22 22) u36 36),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u46 Z2345 46),Z6516,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u57 Z3118 57),Z7483,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z750 u7 7),Z4552,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u21 Z1449 21),(R (R Z5476 u22 22) u42 42),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2537,Z6782,Z2537,Z2537⟩,⟨Z3293,(R Z7697 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3603,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z927,(R Z4836 u8 8),Z927,Z927⟩,⟨Z1634,Z5984,Z1634,Z1634⟩,⟨(R u56 Z2764 56),(R Z6974 u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u71 Z381 71),Z3839,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1133,Z5077,Z1133,Z1133⟩,⟨(R u37 Z1969 37),Z6315,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2939 121),Z7366,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4272,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u74 Z1347 74),(R Z5353 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2403,Z6592,Z2403,Z2403⟩,⟨(R u46 Z3175 46),Z7518,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z773,Z4632,Z773,Z773⟩,⟨Z1506,(R Z5544 u36 36),Z1506,Z1506⟩,⟨Z2582,Z6820,Z2582,Z2582⟩,⟨Z3322,Z7729,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z971 91),(R (R Z4863 u8 8) u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,Z6040,Z1653,Z1653⟩,⟨(R u56 Z2808 56),Z7006,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3881,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1149 21),(R Z5101 u22 22),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u44 Z2175 44),Z6368,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2975 121),Z7408,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z648,(R Z4360 u22 22),Z648,Z648⟩,⟨(R u91 Z1383 91),(R Z5387 u42 42),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2434 u103 103),Z6692,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3232,Z7559,Z3232,Z3232⟩⟩,⟨⟨Z806,Z4732,Z806,Z806⟩,⟨Z1537,Z5656,Z1537,Z1537⟩,⟨Z2633,Z6852,Z2633,Z2633⟩,⟨Z3378,Z7794,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z186,Z3727,Z186,Z186⟩,⟨Z1011,(R Z4891 u8 8),Z1011,Z1011⟩,⟨(R (R Z1788 u33 33) u36 36),Z6084,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u56 Z2865 56),Z7035,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4016 u8 8) u42 42),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u56 Z1219 56),Z5145,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u44 (R (R Z2249 u36 36) u42 42) 44),Z6474,(R u44 (R (R Z2249 u36 36) u42 42) 44),(R u44 (R (R Z2249 u36 36) u42 42) 44)⟩,⟨Z3052,Z7442,Z3052,Z3052⟩⟩,⟨⟨(R u46 Z691 46),Z4468,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1400 27),(R Z5447 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2452 44),Z6727,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3263,Z7658,Z3263,Z3263⟩⟩,⟨⟨Z822,(R Z4763 u8 8),Z822,Z822⟩,⟨(R u27 Z1554 27),(R (R Z5755 u36 36) u42 42),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u56 Z2665 56),Z6882,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3495,Z7850,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3512,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z827,(R Z4777 u8 8),Z827,Z827⟩,⟨(R u27 Z1565 27),(R Z5772 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2682,Z6923,Z2682,Z2682⟩⟩,⟨⟨Z191,Z3746,Z191,Z191⟩,⟨Z1018,(R Z4922 u22 22),Z1018,Z1018⟩,⟨(R Z1812 u103 103),Z6093,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2870 56),Z7298,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4040 u8 8),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1232,(R Z5154 u36 36),Z1232,Z1232⟩,⟨(R u37 Z2287 37),Z6484,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3093,Z7458,Z3093,Z3093⟩⟩,⟨⟨(R u74 Z703 74),Z4496,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1422 91),(R Z5461 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),Z6765,(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,⟨(R u56 Z3272 56),(R Z7665 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3572,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,(R (R Z4810 u8 8) u22 22),Z911,Z911⟩,⟨Z1614,Z5895,Z1614,Z1614⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6945,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z298 u69 69),Z3813,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1037,Z5057,Z1037,Z1037⟩,⟨(R u101 Z1891 101),Z6282,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2923 57),Z7339,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z570,(R Z4152 u36 36),Z570,Z570⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5315 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 (R (R Z2355 u38 38) u42 42) 46),Z6526,(R u46 (R (R Z2355 u38 38) u42 42) 46),(R u46 (R (R Z2355 u38 38) u42 42) 46)⟩,⟨(R u121 Z3142 121),Z7488,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z757,(R Z4572 u36 36),Z757,Z757⟩,⟨Z1477,(R Z5491 u22 22),Z1477,Z1477⟩,⟨Z2554,Z6791,Z2554,Z2554⟩,⟨Z3302,Z7704,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z932,(R Z4846 u8 8),Z932,Z932⟩,⟨Z1642,(R Z5997 u104 104),Z1642,Z1642⟩,⟨Z2797,Z6981,Z2797,Z2797⟩⟩,⟨⟨Z390,Z3860,Z390,Z390⟩,⟨Z1138,(R Z5088 u22 22),Z1138,Z1138⟩,⟨(R (R Z2086 u33 33) u42 42),(R Z6320 u104 104),(R (R Z2086 u33 33) u42 42),(R (R Z2086 u33 33) u42 42)⟩,⟨(R u121 Z2944 121),(R Z7375 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z621,Z4304,Z621,Z621⟩,⟨(R u74 Z1353 74),Z5367,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2414,(R Z6612 u104 104),Z2414,Z2414⟩,⟨Z3193,Z7534,Z3193,Z3193⟩⟩,⟨⟨Z783,Z4668,Z783,Z783⟩,⟨Z1516,Z5587,Z1516,Z1516⟩,⟨(R Z2592 u98 98),Z6827,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3341,(R Z7772 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3666,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z982 91),(R (R Z4871 u8 8) u42 42),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1658,Z6054,Z1658,Z1658⟩,⟨Z2850,(R Z7013 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u74 Z489 74),Z3886,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1181,Z5120,Z1181,Z1181⟩,⟨(R Z2217 u108 108),Z6390,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2980 121),(R Z7426 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4412,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1389 91),Z5406,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 Z2439 46),Z6704,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3240,Z7634,Z3240,Z3240⟩⟩,⟨⟨Z811,(R Z4745 u8 8),Z811,Z811⟩,⟨Z1542,Z5691,Z1542,Z1542⟩,⟨Z2645,(R Z6859 u104 104),Z2645,Z2645⟩,⟨Z3446,(R Z7811 u104 104),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3522,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z4789 u8 8) u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1572 27),(R Z5777 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2689,Z6929,Z2689,Z2689⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3752,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1025,Z4984,Z1025,Z1025⟩,⟨Z1854,Z6098,Z1854,Z1854⟩,⟨(R u56 Z2874 56),Z7305,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4064 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1239,Z5175,Z1239,Z1239⟩,⟨(R u37 Z2296 37),Z6492,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3101 u108 108),(R Z7464 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z711,(R Z4520 u42 42),Z711,Z711⟩,⟨(R u91 Z1426 91),(R (R Z5466 u22 22) u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2490 57),(R Z6771 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u56 Z3278 56),Z7680,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3579,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z918,(R Z4818 u8 8),Z918,Z918⟩,⟨Z1623,Z5955,Z1623,Z1623⟩,⟨(R u101 Z2734 101),Z6954,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u71 Z343 71),Z3823,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1041,(R Z5063 u36 36),Z1041,Z1041⟩,⟨(R u101 Z1901 101),Z6294,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),(R Z7345 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4204,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1307,Z5340,Z1307,Z1307⟩,⟨Z2391,(R Z6570 u104 104),Z2391,Z2391⟩,⟨(R u121 Z3150 121),Z7507,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u71 Z761 71),(R Z4592 u42 42),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1496,Z5509,Z1496,Z1496⟩,⟨(R u34 Z2561 34),Z6797,(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨(R Z3311 u120 120),(R Z7710 u104 104),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,(R Z4853 u8 8),Z936,Z936⟩,⟨Z1646,Z6014,Z1646,Z1646⟩,⟨(R Z2801 u120 120),Z6988,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z405 u104 104),Z3866,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R Z1142 u85 85),(R (R Z5092 u22 22) u36 36),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u121 Z2102 121),Z6340,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2948 57),Z7392,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z630,(R Z4320 u22 22),Z630,Z630⟩,⟨(R u27 Z1371 27),(R Z5375 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2421,(R Z6620 u104 104),Z2421,Z2421⟩,⟨Z3202,(R Z7541 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z796,Z4688,Z796,Z796⟩,⟨Z1527,Z5602,Z1527,Z1527⟩,⟨Z2616,Z6834,Z2616,Z2616⟩,⟨Z3355,Z7787,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z174,Z3690,Z174,Z174⟩,⟨Z995,(R Z4877 u8 8),Z995,Z995⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),Z6066,(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7028,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z496 74),(R Z3988 u8 8),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u71 Z1193 71),(R Z5128 u36 36),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2222,Z6398,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7432,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u46 Z675 46),(R Z4432 u36 36),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1393 91),(R Z5432 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2444,Z6716,Z2444,Z2444⟩,⟨Z3251,Z7640,Z3251,Z3251⟩⟩,⟨⟨Z815,(R Z4756 u8 8),Z815,Z815⟩,⟨Z1546,Z5735,Z1546,Z1546⟩,⟨Z2649,Z6874,Z2649,Z2649⟩,⟨Z3465,(R Z7815 u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z878 u85 85),(R (R Z4800 u8 8) u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1586 91),(R Z5797 u42 42),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2696 u120 120),Z6934,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z284,Z3763,Z284,Z284⟩,⟨Z1029,(R Z5014 u36 36),Z1029,Z1029⟩,⟨(R (R Z1868 u98 98) u108 108),Z6246,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u56 Z2878 56),(R Z7312 u104 104),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4088 u42 42),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1249 u120 120),Z5190,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2320 101),(R Z6503 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3106 57),Z7480,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z728,Z4536,Z728,Z728⟩,⟨(R u91 Z1430 91),(R (R Z5472 u22 22) u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2525 121),Z6778,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3283,Z7684,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z924,(R (R Z4828 u8 8) u36 36),Z924,Z924⟩,⟨Z1629,Z5972,Z1629,Z1629⟩,⟨Z2753,Z6958,Z2753,Z2753⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z3830,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5072,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u37 Z1959 37),Z6308,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2936 121),Z7351,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4252,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1331 u10 10),Z5349,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2400,Z6586,Z2400,Z2400⟩,⟨(R u46 Z3172 46),Z7513,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z766,(R Z4616 u42 42),Z766,Z766⟩,⟨Z1501,Z5530,Z1501,Z1501⟩,⟨Z2574,Z6803,Z2574,Z2574⟩,⟨(R Z3316 u120 120),Z7725,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3642,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z964 91),(R (R (R Z4859 u8 8) u36 36) u42 42),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1650,Z6022,Z1650,Z1650⟩,⟨(R Z2805 u120 120),(R Z7001 u104 104),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3875,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1146 u85 85),(R Z5097 u22 22),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z6356,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z2955 57),Z7402,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4344 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1380 91),(R Z5380 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2430 u103 103),Z6680,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R Z3209 u110 110),(R Z7545 u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z802 u8 8),Z4708,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1533,(R Z5615 u36 36),Z1533,Z1533⟩,⟨Z2627,Z6838,Z2627,Z2627⟩,⟨Z3373,Z7791,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z183,Z3697,Z183,Z183⟩,⟨Z1003,(R Z4887 u8 8),Z1003,Z1003⟩,⟨Z1765,(R Z6071 u104 104),Z1765,Z1765⟩,⟨(R u56 Z2862 56),Z7032,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u74 Z500 74),(R Z4004 u8 8),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1206,Z5136,Z1206,Z1206⟩,⟨(R u44 Z2242 44),Z6460,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7439,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z685,Z4452,Z685,Z685⟩,⟨(R u27 Z1397 27),(R Z5443 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2449 46),Z6722,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3259,Z7655,Z3259,Z3259⟩⟩,⟨⟨Z819,(R Z4760 u8 8),Z819,Z819⟩,⟨Z1550,Z5751,Z1550,Z1550⟩,⟨(R u56 Z2658 56),Z6879,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3475,Z7844,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z906 u22 22),(R (R (R Z4804 u8 8) u22 22) u42 42),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u91 Z1596 91),Z5850,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2700,Z6941,Z2700,Z2700⟩⟩,⟨⟨(R Z294 u69 69),Z3784,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1033,(R Z5022 u42 42),Z1033,Z1033⟩,⟨(R u37 Z1880 37),(R Z6262 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2882 56),Z7332,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4104,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1253 u120 120),(R Z5220 u22 22),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u46 (R (R Z2350 u38 38) u42 42) 46),Z6518,(R u46 (R (R Z2350 u38 38) u42 42) 46),(R u46 (R (R Z2350 u38 38) u42 42) 46)⟩,⟨(R u121 Z3132 121),Z7484,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z751,(R (R Z4556 u36 36) u42 42),Z751,Z751⟩,⟨(R u21 Z1455 21),(R (R Z5478 u22 22) u42 42),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2541,Z6784,Z2541,Z2541⟩,⟨Z3294,Z7700,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z928,(R Z4838 u8 8),Z928,Z928⟩,⟨Z1635,Z5986,Z1635,Z1635⟩,⟨(R (R Z2778 u22 22) u38 38),Z6977,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u71 Z382 71),Z3841,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1134,(R Z5078 u36 36),Z1134,Z1134⟩,⟨(R u37 Z1970 37),Z6316,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2940 121),Z7367,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4276 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1348,Z5357,Z1348,Z1348⟩,⟨Z2404,Z6594,Z2404,Z2404⟩,⟨(R u46 Z3178 46),Z7519,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z777,Z4640,Z777,Z777⟩,⟨Z1507,Z5566,Z1507,Z1507⟩,⟨Z2585,(R Z6821 u104 104),Z2585,Z2585⟩,⟨Z3326,Z7730,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨(R u91 Z973 91),(R (R Z4865 u8 8) u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1654,Z6042,Z1654,Z1654⟩,⟨(R u56 Z2811 56),Z7007,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1150 21),Z5108,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2207,(R Z6370 u104 104),Z2207,Z2207⟩,⟨(R u121 Z2976 121),Z7409,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4364 u22 22),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1384 91),Z5400,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,Z6696,Z2435,Z2435⟩,⟨Z3233,Z7561,Z3233,Z3233⟩⟩,⟨⟨Z807,(R Z4733 u8 8),Z807,Z807⟩,⟨Z1538,Z5657,Z1538,Z1538⟩,⟨Z2639,Z6853,Z2639,Z2639⟩,⟨Z3380,Z7795,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z187,Z3729,Z187,Z187⟩,⟨Z1012,(R Z4902 u8 8),Z1012,Z1012⟩,⟨(R (R Z1789 u33 33) u36 36),Z6086,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u56 Z2866 56),Z7036,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4020 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5146,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2276,Z6476,Z2276,Z2276⟩,⟨(R u44 Z3069 44),Z7443,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u74 Z698 74),Z4472,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1401 27),(R Z5452 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2453 44),Z6728,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3264,Z7659,Z3264,Z3264⟩⟩,⟨⟨Z823,(R Z4765 u8 8),Z823,Z823⟩,⟨(R u27 Z1558 27),(R (R Z5759 u36 36) u42 42),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2675,Z6917,Z2675,Z2675⟩,⟨Z3496,Z7851,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z828,(R Z4783 u8 8),Z828,Z828⟩,⟨(R u27 Z1566 27),(R Z5773 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2683,(R Z6924 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z192,Z3747,Z192,Z192⟩,⟨Z1019,(R Z4959 u22 22),Z1019,Z1019⟩,⟨(R Z1813 u103 103),Z6094,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2871 56),(R Z7299 u104 104),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z512,(R Z4044 u8 8),Z512,Z512⟩,⟨Z1233,(R Z5155 u36 36),Z1233,Z1233⟩,⟨(R u37 Z2290 37),Z6486,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3096,Z7459,Z3096,Z3096⟩⟩,⟨⟨Z705,Z4504,Z705,Z705⟩,⟨(R u91 Z1423 91),(R Z5462 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2485 u104 104) u110 110),Z6767,(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,⟨(R u56 Z3273 56),(R Z7666 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z35,Z35⟩,⟨Z913,(R (R Z4811 u8 8) u22 22),Z913,Z913⟩,⟨Z1620,Z5943,Z1620,Z1620⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6947,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u71 Z331 71),Z3814,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1038,(R Z5058 u22 22),Z1038,Z1038⟩,⟨(R u101 Z1892 101),Z6284,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2929 57),Z7340,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u44 Z572 44),Z4164,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5317 u22 22) u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2382,Z6528,Z2382,Z2382⟩,⟨(R u121 Z3143 121),Z7501,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u71 Z758 71),(R Z4580 u36 36),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1489,(R Z5492 u22 22),Z1489,Z1489⟩,⟨(R u34 Z2557 34),Z6792,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3303,(R Z7707 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z933,(R Z4847 u8 8),Z933,Z933⟩,⟨Z1643,(R Z5998 u104 104),Z1643,Z1643⟩,⟨Z2798,Z6983,Z2798,Z2798⟩⟩,⟨⟨Z391,Z3861,Z391,Z391⟩,⟨Z1139,(R Z5089 u22 22),Z1139,Z1139⟩,⟨(R u121 Z2093 121),Z6334,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),(R Z7376 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z624,Z4308,Z624,Z624⟩,⟨Z1355,Z5371,Z1355,Z1355⟩,⟨Z2415,(R Z6614 u104 104),Z2415,Z2415⟩,⟨Z3195,Z7535,Z3195,Z3195⟩⟩,⟨⟨Z784,Z4672,Z784,Z784⟩,⟨Z1519,(R Z5588 u36 36),Z1519,Z1519⟩,⟨(R Z2593 u98 98),Z6828,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3351,(R Z7773 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3668,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z985,(R (R Z4874 u8 8) u42 42),Z985,Z985⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6056,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z7014 u104 104),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z491 74),(R Z3976 u8 8),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u71 Z1182 71),Z5124,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2219 u108 108),Z6392,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2981 121),Z7429,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z671,Z4416,Z671,Z671⟩,⟨(R u91 Z1390 91),Z5409,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2440 44),Z6708,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3245,(R Z7635 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z812,(R Z4752 u8 8),Z812,Z812⟩,⟨Z1543,(R Z5710 u36 36),Z1543,Z1543⟩,⟨Z2646,(R Z6860 u104 104),Z2646,Z2646⟩,⟨Z3447,(R Z7812 u104 104),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3524,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4792 u8 8),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1580 91),(R Z5780 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2693,Z6930,Z2693,Z2693⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3753,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1026,(R Z4992 u36 36),Z1026,Z1026⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6100,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u56 Z2875 56),Z7308,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u91 Z541 91),Z4072,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1241,Z5176,Z1241,Z1241⟩,⟨(R u101 Z2313 101),Z6498,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3102 u108 108),(R Z7465 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u74 Z714 74),Z4524,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1427 91),(R (R Z5467 u22 22) u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2493 57),Z6775,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u56 Z3279 56),Z7681,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z920,(R Z4825 u8 8),Z920,Z920⟩,⟨Z1626,Z5966,Z1626,Z1626⟩,⟨(R u101 Z2738 101),Z6955,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3826,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5065,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z6301,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨(R u121 Z2933 121),Z7348,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4216 u36 36),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1318,Z5341,Z1318,Z1318⟩,⟨Z2392,(R Z6572 u104 104),Z2392,Z2392⟩,⟨Z3155,Z7508,Z3155,Z3155⟩⟩,⟨⟨Z763,(R Z4596 u42 42),Z763,Z763⟩,⟨(R Z1498 u85 85),Z5518,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2563,(R Z6798 u104 104),Z2563,Z2563⟩,⟨(R Z3312 u120 120),(R Z7711 u104 104),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z941 27),(R Z4856 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,Z6016,Z1647,Z1647⟩,⟨(R Z2802 u120 120),Z6989,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z406,Z3868,Z406,Z406⟩,⟨(R Z1143 u85 85),(R (R Z5093 u22 22) u42 42),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2106 121),Z6342,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2950 57),Z7394,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4324 u22 22),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1377 27),(R Z5376 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2424,(R Z6622 u104 104),Z2424,Z2424⟩,⟨(R Z3205 u110 110),(R Z7542 u104 104),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z799 u8 8),Z4692,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1528,Z5606,Z1528,Z1528⟩,⟨Z2619,Z6835,Z2619,Z2619⟩,⟨Z3357,Z7788,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z175,Z3691,Z175,Z175⟩,⟨Z999,(R Z4882 u8 8),Z999,Z999⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),Z6068,(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R Z2858 u103 103),Z7029,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z3992 u8 8) u22 22),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u71 Z1194 71),(R Z5129 u42 42),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 Z2229 44),Z6450,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7433,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z679,(R Z4436 u42 42),Z679,Z679⟩,⟨Z1394,(R (R Z5433 u22 22) u36 36),Z1394,Z1394⟩,⟨(R u46 (R u44 Z2446 44) 46),Z6717,(R u46 (R u44 Z2446 44) 46),(R u46 (R u44 Z2446 44) 46)⟩,⟨Z3252,Z7641,Z3252,Z3252⟩⟩,⟨⟨Z816,(R Z4757 u8 8),Z816,Z816⟩,⟨Z1547,Z5736,Z1547,Z1547⟩,⟨Z2651,Z6875,Z2651,Z2651⟩,⟨Z3469,(R Z7816 u104 104),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R (R Z4801 u8 8) u22 22),Z883,Z883⟩,⟨(R u91 Z1590 91),(R Z5799 u42 42),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2697,Z6935,Z2697,Z2697⟩⟩,⟨⟨Z285,Z3775,Z285,Z285⟩,⟨Z1030,(R Z5015 u36 36),Z1030,Z1030⟩,⟨(R (R Z1869 u104 104) u108 108),Z6250,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u56 Z2879 56),Z7316,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4092,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1250 u120 120),(R Z5210 u22 22),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u101 Z2322 101),(R Z6504 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3110 57),Z7481,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z745 u7 7),Z4544,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨Z1446,(R (R Z5474 u22 22) u42 42),Z1446,Z1446⟩,⟨(R u121 Z2529 121),Z6779,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u56 Z3284 56),Z7685,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3598,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z925,(R (R Z4829 u8 8) u42 42),Z925,Z925⟩,⟨Z1630,Z5974,Z1630,Z1630⟩,⟨(R u56 Z2755 56),Z6971,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3832,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5073 u22 22),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1960 37),Z6313,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2937 121),Z7352,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z596,(R Z4256 u22 22),Z596,Z596⟩,⟨Z1344,Z5350,Z1344,Z1344⟩,⟨Z2401,Z6588,Z2401,Z2401⟩,⟨Z3173,(R Z7514 u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u71 Z768 71),Z4624,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1503,Z5535,Z1503,Z1503⟩,⟨Z2578,Z6804,Z2578,Z2578⟩,⟨Z3317,Z7726,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3644,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z967 91),(R (R Z4861 u8 8) u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1651,Z6026,Z1651,Z1651⟩,⟨Z2806,Z7004,Z2806,Z2806⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3879,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1147,(R Z5099 u22 22),Z1147,Z1147⟩,⟨Z2170,Z6358,Z2170,Z2170⟩,⟨(R u121 Z2973 121),(R Z7403 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z645,(R Z4348 u22 22),Z645,Z645⟩,⟨(R u91 Z1381 91),(R Z5382 u42 42),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2432 u103 103),Z6682,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R Z3210 u110 110),Z7557,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R Z803 u8 8),Z4724,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1534,Z5635,Z1534,Z1534⟩,⟨Z2630,(R Z6848 u104 104),Z2630,Z2630⟩,⟨Z3375,Z7792,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z184,Z3725,Z184,Z184⟩,⟨Z1005,(R Z4888 u8 8),Z1005,Z1005⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6072 u104 104),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u56 Z2863 56),Z7033,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4008 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u56 Z1208 56),(R Z5138 u36 36),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 (R (R Z2244 u36 36) u42 42) 44),(R Z6462 u104 104),(R u44 (R (R Z2244 u36 36) u42 42) 44),(R u44 (R (R Z2244 u36 36) u42 42) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7440,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u46 Z686 46),Z4460,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u27 Z1398 27),(R (R Z5444 u22 22) u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 Z2450 46),(R Z6723 u104 104),(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3260,Z7656,Z3260,Z3260⟩⟩,⟨⟨Z820,(R Z4761 u8 8),Z820,Z820⟩,⟨Z1551,Z5752,Z1551,Z1551⟩,⟨(R u56 Z2660 56),Z6880,(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3489,Z7846,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z908 u22 22),(R (R Z4805 u8 8) u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u91 Z1597 91),Z5851,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2703 37),Z6942,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z295 u69 69),Z3787,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1034,(R Z5026 u42 42),Z1034,Z1034⟩,⟨(R u37 Z1885 37),(R Z6264 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2884 56),Z7334,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u91 Z558 91),Z4112,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1254,(R Z5221 u22 22),Z1254,Z1254⟩,⟨(R u46 (R (R Z2351 u38 38) u42 42) 46),Z6520,(R u46 (R (R Z2351 u38 38) u42 42) 46),(R u46 (R (R Z2351 u38 38) u42 42) 46)⟩,⟨(R u121 Z3136 121),Z7485,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u71 Z752 71),(R Z4560 u36 36),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u21 Z1461 21),(R (R Z5479 u22 22) u42 42),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u34 Z2547 34),(R Z6785 u104 104),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3296,Z7701,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3614,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z929,(R (R Z4839 u8 8) u36 36),Z929,Z929⟩,⟨Z1636,Z5988,Z1636,Z1636⟩,⟨Z2784,Z6978,Z2784,Z2784⟩⟩,⟨⟨(R u71 Z384 71),Z3854,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1135,Z5081,Z1135,Z1135⟩,⟨(R u37 Z1972 37),(R Z6317 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2941 121),(R Z7372 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z608,Z4284,Z608,Z608⟩,⟨(R u74 Z1349 74),Z5360,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2406,Z6596,Z2406,Z2406⟩,⟨Z3180,Z7520,Z3180,Z3180⟩⟩,⟨⟨Z778,Z4644,Z778,Z778⟩,⟨Z1510,Z5569,Z1510,Z1510⟩,⟨(R Z2588 u98 98),Z6824,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3327,Z7731,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3661,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z977 91),(R (R Z4866 u8 8) u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1655,Z6044,Z1655,Z1655⟩,⟨(R u56 Z2813 56),Z7008,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3883,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1152 21),Z5115,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2209,(R Z6372 u104 104),Z2209,Z2209⟩,⟨(R u121 Z2977 121),Z7410,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4368 u22 22),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1385 91),Z5401,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 (R u44 Z2436 44) 46),Z6698,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,⟨Z3234,Z7562,Z3234,Z3234⟩⟩,⟨⟨Z808,(R (R Z4736 u8 8) u22 22),Z808,Z808⟩,⟨Z1539,(R (R Z5663 u36 36) u42 42),Z1539,Z1539⟩,⟨Z2641,Z6854,Z2641,Z2641⟩,⟨Z3441,(R Z7808 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z188,Z3742,Z188,Z188⟩,⟨Z1014,(R Z4906 u22 22),Z1014,Z1014⟩,⟨Z1799,Z6088,Z1799,Z1799⟩,⟨(R u56 Z2867 56),Z7293,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4024 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1228,(R (R Z5148 u36 36) u42 42),Z1228,Z1228⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6478,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3074,(R Z7453 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z699,(R Z4476 u36 36),Z699,Z699⟩,⟨(R u27 Z1403 27),(R (R Z5454 u22 22) u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2454 44),Z6729,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u56 Z3266 56),(R Z7662 u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z824,(R Z4766 u8 8),Z824,Z824⟩,⟨(R u27 Z1559 27),(R Z5761 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2676,Z6918,Z2676,Z2676⟩,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z829,(R (R Z4784 u8 8) u22 22),Z829,Z829⟩,⟨(R u27 Z1570 27),(R Z5774 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2687,Z6927,Z2687,Z2687⟩⟩,⟨⟨Z193,Z3749,Z193,Z193⟩,⟨Z1021,Z4972,Z1021,Z1021⟩,⟨(R Z1814 u103 103),Z6095,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2872 56),Z7303,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4048 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1235,Z5165,Z1235,Z1235⟩,⟨(R u37 Z2291 37),Z6488,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3099 u108 108),Z7460,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u74 Z708 74),Z4512,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1424 91),(R Z5463 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6768,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u56 Z3275 56),Z7678,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z914,(R (R Z4812 u8 8) u22 22),Z914,Z914⟩,⟨Z1621,Z5953,Z1621,Z1621⟩,⟨(R u101 Z2729 101),Z6950,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u71 Z332 71),Z3816,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1039,Z5060,Z1039,Z1039⟩,⟨(R u101 Z1898 101),Z6286,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2930 121),Z7341,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4180,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5318 u22 22) u42 42),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2388,Z6530,Z2388,Z2388⟩,⟨(R u121 Z3144 121),Z7503,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u71 Z759 71),(R Z4584 u36 36),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R Z1494 u85 85),(R Z5493 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u34 Z2558 34),Z6794,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3306,(R Z7708 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z934,(R (R Z4849 u8 8) u36 36),Z934,Z934⟩,⟨Z1644,(R Z5999 u104 104),Z1644,Z1644⟩,⟨Z2799,(R Z6984 u104 104),Z2799,Z2799⟩⟩,⟨⟨Z393,Z3862,Z393,Z393⟩,⟨Z1140,(R Z5090 u22 22),Z1140,Z1140⟩,⟨(R u121 Z2096 121),Z6336,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2946,Z7389,Z2946,Z2946⟩⟩,⟨⟨Z625,Z4312,Z625,Z625⟩,⟨(R u27 Z1363 27),(R (R Z5373 u36 36) u42 42),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2418,(R Z6616 u104 104),Z2418,Z2418⟩,⟨Z3197,Z7537,Z3197,Z3197⟩⟩,⟨⟨Z787,Z4676,Z787,Z787⟩,⟨(R Z1524 u22 22),Z5591,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2594,Z6830,Z2594,Z2594⟩,⟨Z3352,(R Z7774 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z172,Z3670,Z172,Z172⟩,⟨Z989,(R (R Z4875 u8 8) u42 42),Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6058,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7015 u104 104),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z492 74),(R Z3980 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1183,Z5125,Z1183,Z1183⟩,⟨(R Z2220 u108 108),Z6394,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2982 121),Z7430,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z673,Z4424,Z673,Z673⟩,⟨(R u91 Z1391 91),Z5415,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2442 44),Z6712,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3246,Z7638,Z3246,Z3246⟩⟩,⟨⟨Z813,(R (R Z4753 u8 8) u22 22),Z813,Z813⟩,⟨Z1544,(R Z5718 u42 42),Z1544,Z1544⟩,⟨Z2647,(R Z6861 u104 104),Z2647,Z2647⟩,⟨Z3449,(R Z7813 u104 104),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z859 65),(R Z4793 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),(R Z5789 u42 42),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2694 u120 120),Z6931,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3754,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1027,Z5005,Z1027,Z1027⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6234,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u56 Z2876 56),Z7309,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u91 Z544 91),Z4080,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1244,Z5177,Z1244,Z1244⟩,⟨(R u101 Z2316 101),(R Z6501 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3103 u108 108),(R Z7466 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z721 u110 110),Z4528,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1428 91),(R (R Z5468 u22 22) u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2516 121),Z6776,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u56 Z3281 56),Z7682,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3591,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z921,(R Z4826 u8 8),Z921,Z921⟩,⟨Z1627,Z5968,Z1627,Z1627⟩,⟨(R u101 Z2740 101),Z6956,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z3828,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5066,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1941 101),Z6302,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2934 121),Z7349,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u44 Z585 44),Z4244,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1329,(R Z5342 u36 36),Z1329,Z1329⟩,⟨Z2394,Z6582,Z2394,Z2394⟩,⟨Z3158,Z7509,Z3158,Z3158⟩⟩,⟨⟨(R u71 Z764 71),(R Z4600 u42 42),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R Z1499 u85 85),Z5519,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2568,Z6801,Z2568,Z2568⟩,⟨(R Z3314 u120 120),Z7723,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z945 27),(R Z4857 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1648,Z6018,Z1648,Z1648⟩,⟨(R Z2803 u120 120),Z6990,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u1 Z417 1),Z3873,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1144 u85 85),(R Z5095 u22 22),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2109 121),Z6344,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2951 57),Z7395,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4328 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1378 91),(R Z5377 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2427,(R Z6624 u104 104),Z2427,Z2427⟩,⟨(R Z3207 u110 110),(R Z7543 u104 104),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z800,Z4700,Z800,Z800⟩,⟨Z1529,(R (R Z5608 u36 36) u42 42),Z1529,Z1529⟩,⟨Z2621,Z6836,Z2621,Z2621⟩,⟨Z3359,Z7789,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z176,Z3692,Z176,Z176⟩,⟨Z1001,(R Z4883 u8 8),Z1001,Z1001⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z6069 u104 104),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u56 Z2860 56),Z7030,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u74 Z498 74),(R Z3996 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1196 u85 85),Z5131,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2230 44),Z6452,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7435,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u46 Z680 46),Z4440,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1395 27),(R Z5436 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 (R u44 Z2447 44) 46),Z6719,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨Z3257,Z7642,Z3257,Z3257⟩⟩,⟨⟨Z817,(R (R Z4758 u8 8) u36 36),Z817,Z817⟩,⟨Z1548,Z5737,Z1548,Z1548⟩,⟨(R u56 Z2652 56),Z6876,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3470,(R Z7817 u104 104),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,(R (R Z4802 u8 8) u22 22),Z898,Z898⟩,⟨(R u91 Z1591 91),Z5841,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2698 u120 120),Z6937,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z287,Z3776,Z287,Z287⟩,⟨Z1031,(R Z5018 u36 36),Z1031,Z1031⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6252,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u56 Z2880 56),Z7317,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4096,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1251 u120 120),(R Z5211 u22 22),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2325 u110 110),Z6514,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u57 Z3112 57),Z7482,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z749 u7 7),Z4548,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1447,(R (R Z5475 u22 22) u42 42),Z1447,Z1447⟩,⟨(R u121 Z2532 121),Z6781,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3291,Z7687,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3599,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R Z4831 u8 8),Z926,Z926⟩,⟨Z1632,Z5982,Z1632,Z1632⟩,⟨Z2758,Z6973,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z380 71),Z3835,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1132,Z5076,Z1132,Z1132⟩,⟨(R u37 Z1961 37),Z6314,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2938 121),(R Z7362 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4264,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u74 Z1345 74),Z5352,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2402,Z6590,Z2402,Z2402⟩,⟨(R u46 Z3174 46),Z7517,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R u71 Z770 71),Z4628,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1504,Z5540,Z1504,Z1504⟩,⟨Z2580,Z6818,Z2580,Z2580⟩,⟨Z3319,Z7727,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z970 91),(R (R Z4862 u8 8) u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1652,Z6038,Z1652,Z1652⟩,⟨(R u56 Z2807 56),Z7005,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3880,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1148,(R Z5100 u22 22),Z1148,Z1148⟩,⟨(R u44 Z2172 44),Z6366,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2974 121),Z7407,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z647,(R Z4352 u22 22),Z647,Z647⟩,⟨(R u91 Z1382 91),(R Z5383 u42 42),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2433 u103 103),Z6690,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3211,Z7558,Z3211,Z3211⟩⟩,⟨⟨Z805,Z4728,Z805,Z805⟩,⟨Z1535,Z5636,Z1535,Z1535⟩,⟨Z2632,Z6851,Z2632,Z2632⟩,⟨Z3376,Z7793,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z185,Z3726,Z185,Z185⟩,⟨Z1008,(R Z4889 u8 8),Z1008,Z1008⟩,⟨(R (R Z1787 u33 33) u36 36),Z6082,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u56 Z2864 56),Z7034,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4012 u8 8) u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u56 Z1210 56),Z5141,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 (R (R Z2245 u36 36) u42 42) 44),(R Z6464 u104 104),(R u44 (R (R Z2245 u36 36) u42 42) 44),(R u44 (R (R Z2245 u36 36) u42 42) 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7441,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u46 Z687 46),Z4464,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u27 Z1399 27),(R (R Z5445 u22 22) u42 42),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 Z2451 46),Z6726,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3262,Z7657,Z3262,Z3262⟩⟩,⟨⟨Z821,(R Z4762 u8 8),Z821,Z821⟩,⟨Z1552,(R (R Z5754 u36 36) u42 42),Z1552,Z1552⟩,⟨Z2662,Z6881,Z2662,Z2662⟩,⟨Z3491,Z7849,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z909 u22 22),(R (R Z4806 u8 8) u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u91 Z1598 91),Z5854,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6943,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z296 u69 69),Z3789,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1035,Z5039,Z1035,Z1035⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6276,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u57 Z2915 57),(R Z7335 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z560,Z4116,Z560,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5228,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6522,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u121 Z3137 121),Z7486,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z754,(R Z4564 u36 36),Z754,Z754⟩,⟨Z1470,(R (R Z5480 u22 22) u42 42),Z1470,Z1470⟩,⟨(R u34 Z2551 34),Z6788,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3297,Z7702,Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨Z930,(R Z4842 u8 8),Z930,Z930⟩,⟨Z1640,Z5994,Z1640,Z1640⟩,⟨Z2788,Z6979,Z2788,Z2788⟩⟩,⟨⟨(R u71 Z385 71),Z3858,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1136,Z5082,Z1136,Z1136⟩,⟨(R u56 Z2019 56),(R Z6318 u104 104),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u121 Z2942 121),(R Z7373 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4292,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u74 Z1350 74),Z5361,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2409,Z6598,Z2409,Z2409⟩,⟨Z3186,Z7521,Z3186,Z3186⟩⟩,⟨⟨Z780,Z4648,Z780,Z780⟩,⟨Z1512,Z5570,Z1512,Z1512⟩,⟨(R Z2590 u98 98),Z6825,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3328,Z7732,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3663,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z979 91),(R (R Z4867 u8 8) u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1656,Z6046,Z1656,Z1656⟩,⟨(R u56 Z2815 56),(R Z7011 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u74 Z486 74),Z3884,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1173 u7 7),Z5116,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2211,Z6386,Z2211,Z2211⟩,⟨(R u121 Z2978 121),Z7423,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4372,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1387 91),Z5403,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 Z2437 46),Z6700,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3236,Z7563,Z3236,Z3236⟩⟩,⟨⟨Z809,(R Z4738 u8 8),Z809,Z809⟩,⟨Z1540,(R Z5665 u36 36),Z1540,Z1540⟩,⟨Z2642,Z6855,Z2642,Z2642⟩,⟨Z3443,(R Z7809 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z189,Z3743,Z189,Z189⟩,⟨Z1015,Z4910,Z1015,Z1015⟩,⟨Z1801,Z6090,Z1801,Z1801⟩,⟨(R u56 Z2868 56),Z7295,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4028 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1229,(R Z5150 u36 36),Z1229,Z1229⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6480,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3089,Z7456,Z3089,Z3089⟩⟩,⟨⟨Z700,(R Z4480 u42 42),Z700,Z700⟩,⟨(R u27 Z1404 27),(R Z5457 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2471,Z6730,Z2471,Z2471⟩,⟨(R u56 Z3269 56),(R Z7663 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z825,(R (R Z4769 u8 8) u22 22),Z825,Z825⟩,⟨(R u27 Z1560 27),(R Z5765 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2677,Z6920,Z2677,Z2677⟩,Z3509⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39786 ok39786)
