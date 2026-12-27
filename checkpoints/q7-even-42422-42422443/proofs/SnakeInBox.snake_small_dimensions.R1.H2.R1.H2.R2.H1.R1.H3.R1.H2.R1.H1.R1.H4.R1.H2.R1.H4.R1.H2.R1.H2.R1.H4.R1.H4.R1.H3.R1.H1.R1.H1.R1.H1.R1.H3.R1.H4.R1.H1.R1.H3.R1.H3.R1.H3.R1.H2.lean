import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s20052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144052853481914492) (lf 57349) (lf 57349)) (node (lf 1515699) (lf 846761396367917082) (lf 1515699) (lf 1515699)) (lf 6510338129) (lf 141304224686273)) (node (node (lf 9731932296) (lf 1080987067414741036) (lf 9731932296) (lf 9731932296)) (node (lf 139101174472877) (lf 1153051255569743920) (lf 139101174472877) (lf 139101174472877)) (lf 66527500738601) (lf 3260743)) (node (node (lf 6241361933) (lf 120958292295728) (lf 6241361933) (lf 6241361933)) (lf 1925325) (lf 141303419347177) (lf 13422952587)) (node (node (lf 1384489) (lf 846751502105542664) (lf 1384489) (lf 1384489)) (lf 6510272537) (lf 68727732019293) (lf 774711504548495400))) (node (node (node (lf 89070240874630) (lf 1080959578549895196) (lf 89070240874630) (lf 89070240874630)) (node (lf 3825639465) (lf 8117459189826991996954) (lf 3825639465) (lf 3825639465)) (lf 140752589668572) (lf 3178765)) (node (node (lf 12147990681) (lf 1080987068756918336) (lf 12147990681) (lf 12147990681)) (node (lf 12953575599) (lf 8781641074365243818044) (lf 12953575599) (lf 12953575599)) (lf 7449976939) (lf 3293533)) (node (node (lf 6375596059) (lf 1153024867290284083) (lf 6375596059) (lf 6375596059)) (lf 5436465223) (lf 1728691) (lf 1144001176099864606)) (node (node (lf 4094042157) (lf 8781641045777941495816) (lf 4094042157) (lf 4094042157)) (lf 16846151899) (lf 141304224653501) (lf 864786795630952494))) (node (node (node (lf 1188972293469052934) (lf 8264916051025648255006) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 16711622809) (lf 891816085010481200) (lf 16711622809) (lf 16711622809)) (lf 15638241507) (lf 3211553)) (node (node (lf 14429708439) (lf 1112473779482869768) (lf 14429708439) (lf 14429708439)) (node (lf 96718788228421268288241712) (lf 8707854103567829532742) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139104127639781) (lf 3342701)) (node (node (lf 6509813785) (lf 129754385449040) (lf 6509813785) (lf 6509813785)) (lf 184724396580942) (lf 16980549813) (lf 783709907710230552)) (node (node (lf 401455) (lf 999876089398820876) (lf 401455) (lf 401455)) (lf 139103322218701) (lf 115457138711704186634616894) (lf 1135006071808557108))) (node (node (node (lf 1155211) (lf 8265006128515753967656) (lf 1155211) (lf 1155211)) (node (lf 68723839311931) (lf 127550328799280) (lf 68723839311931) (lf 68723839311931)) (lf 61029808136231) (lf 3424565)) (node (node (lf 102815008792731) (lf 1112497969007476748) (lf 102815008792731) (lf 102815008792731)) (node (lf 1035945575865450695) (lf 1071978764487606352) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 69826438291503) (lf 3539325)) (node (node (lf 15369347235) (lf 8707493781512778776584) (lf 15369347235) (lf 15369347235)) (lf 1810645) (lf 2056315) (lf 954848892573876252)) (node (node (lf 434227) (lf 8781541968785162420236) (lf 434227) (lf 434227)) (lf 105785658228184424664121374) (lf 70926889590881) (lf 131955623592020)))) (node (node (node (node (lf 155655) (lf 900818891721572376) (lf 155655) (lf 155655)) (node (lf 2023609) (lf 999883785980215322) (lf 2023609) (lf 2023609)) (lf 6510321745) (lf 141303956119745)) (node (node (lf 1187976) (lf 1135039059036438572) (lf 1187976) (lf 1187976)) (node (lf 139100905971869) (lf 8191246184813662093372) (lf 139100905971869) (lf 139100905971869)) (lf 136904835915945) (lf 3195211)) (node (node (lf 12684861595) (lf 135805256138800) (lf 12684861595) (lf 12684861595)) (lf 1695883) (lf 140753663525096) (lf 125353990381668)) (node (node (lf 15637749927) (lf 9445579717244617195528) (lf 15637749927) (lf 15637749927)) (lf 1794139) (lf 68727329366109) (lf 864783497096069160))) (node (node (node (lf 4764803079) (lf 8264979100320919928860) (lf 4764803079) (lf 4764803079)) (node (lf 4362543129) (lf 990876586591518746) (lf 4362543129) (lf 4362543129)) (lf 15504023779) (lf 3326221)) (node (node (lf 98966516727954) (lf 131956429357152) (lf 98966516727954) (lf 98966516727954)) (node (lf 17114325179) (lf 8707908141265799938108) (lf 17114325179) (lf 17114325179)) (lf 1007723) (lf 3244383)) (node (node (lf 6375596059) (lf 108863664291910) (lf 6375596059) (lf 6375596059)) (lf 6375989319) (lf 8121131093) (lf 1008911878976176192)) (node (node (lf 7315365933) (lf 6936669403027247153164) (lf 7315365933) (lf 7315365933)) (lf 9224371956933029675162) (lf 139104664395965) (lf 1035923581471342638))) (node (node (node (lf 92919001325703) (lf 6420241649148895789096) (lf 92919001325703) (lf 92919001325703)) (node (lf 94905178124558541550665754) (lf 1044938474622779440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 134706081112293) (lf 3326241)) (node (node (lf 204809) (lf 891811141637423112) (lf 204809) (lf 204809)) (node (lf 140750441922744) (lf 8707863110767084290118) (lf 140750441922744) (lf 140750441922744)) (lf 139104396091565) (lf 3359091)) (node (node (lf 6510092313) (lf 140749501890640) (lf 6510092313) (lf 6510092313)) (lf 14430150867) (lf 974951) (lf 131951597060120)) (node (node (lf 516143) (lf 1152998479011119116) (lf 516143) (lf 516143)) (lf 8265136760400524181660) (lf 140204578824415) (lf 131953878761530))) (node (node (node (lf 147337511018500) (lf 1080989266169593896) (lf 147337511018500) (lf 147337511018500)) (node (lf 35738221977645) (lf 999920069864292400) (lf 35738221977645) (lf 35738221977645)) (lf 131407277777095) (lf 3473719)) (node (node (lf 8043492070650799079562) (lf 1153019920293822476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1035945575865442438) (lf 1153051255569743952) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 140203907735783) (lf 3441023)) (node (node (lf 15369412781) (lf 6936669400828223897608) (lf 15369412781) (lf 15369412781)) (lf 5839151175) (lf 8523833403) (lf 1116978479159509020)) (node (node (lf 1466531) (lf 1044912086343876620) (lf 1466531) (lf 1466531)) (lf 123710025097375) (lf 14167680482238421270592) (lf 1026943870007279712)))) (node (node (node (node (lf 548883) (lf 7084261378811794538524) (lf 548883) (lf 548883)) (node (lf 1564839) (lf 1153006175592513562) (lf 1564839) (lf 1564839)) (lf 8657838173) (lf 3318163)) (node (node (lf 1269907) (lf 900825490670485556) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 990895278289190972) (lf 1564735) (lf 1564735)) (lf 136905372803273) (lf 3244369)) (node (node (lf 121508719730843) (lf 140746078707760) (lf 121508719730843) (lf 121508719730843)) (lf 1053962173398220938) (lf 2007251) (lf 138548129915004)) (node (node (lf 1044936279962468488) (lf 8781541966586139164680) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 6241869851) (lf 141304224768237) (lf 783720902826508332))) (node (node (node (lf 10134560903) (lf 1008916278163537948) (lf 10134560903) (lf 10134560903)) (node (lf 12953526453) (lf 8191345245313766752282) (lf 12953526453) (lf 12953526453)) (lf 1876069) (lf 3260687)) (node (node (lf 116560313417880) (lf 1117024664016584800) (lf 116560313417880) (lf 116560313417880)) (node (lf 1581121) (lf 990900775847329862) (lf 1581121) (lf 1581121)) (lf 16040943843) (lf 3375461)) (node (node (lf 122056462254230) (lf 120958292295760) (lf 122056462254230) (lf 122056462254230)) (lf 778319) (lf 7852564533) (lf 1144019867797536832)) (node (node (lf 59926672416781) (lf 8191048000041778364428) (lf 59926672416781) (lf 59926672416781)) (lf 12839366271999406669852) (lf 9445872513900345000124) (lf 1144009972528431150))) (node (node (node (lf 110511187435657) (lf 8412499016312405999656) (lf 110511187435657) (lf 110511187435657)) (node (lf 855787295844221082) (lf 108857020432432) (lf 855787295844221082) (lf 855787295844221082)) (lf 1908965) (lf 3309867)) (node (node (lf 1269787) (lf 135798813491208) (lf 1269787) (lf 1269787)) (node (lf 14228750536) (lf 8781713137456840015942) (lf 14228750536) (lf 14228750536)) (lf 9298240007368016167116) (lf 3252619)) (node (node (lf 1297089473536032792) (lf 1153051258992459884) (lf 1297089473536032792) (lf 1297089473536032792)) (lf 981902380739747986) (lf 2023639) (lf 711654512695427100)) (node (node (lf 15973343398) (lf 8191201122429109239820) (lf 15973343398) (lf 15973343398)) (lf 9298167940976408625308) (lf 9445881518900173848766) (lf 131954281414720))) (node (node (node (lf 774704907479523466) (lf 900818893063749676) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 68723570810925) (lf 1153042459476590640) (lf 68723570810925) (lf 68723570810925)) (lf 9076870068535266394278) (lf 3350935)) (node (node (lf 1286173) (lf 103366105989168) (lf 1286173) (lf 1286173)) (node (lf 15638012041) (lf 8781650099156684619868) (lf 15638012041) (lf 15638012041)) (lf 9372026984762366017710) (lf 85771571781660)) (node (node (lf 125356406571170) (lf 846751500763267080) (lf 125356406571170) (lf 125356406571170)) (lf 1108007568553951430) (lf 16980598971) (lf 783713206245113886)) (node (node (lf 1387172460931489842) (lf 8191345237617185357836) (lf 1387172460931489842) (lf 1387172460931489842)) (lf 8265145767599913156766) (lf 141304358969585) (lf 1144037460319125600)))) (node (node (node (node (lf 1335431) (lf 7084306414808068325404) (lf 1335431) (lf 1335431)) (node (lf 2023591) (lf 8191201130125690634266) (lf 2023591) (lf 2023591)) (lf 8657838161) (lf 3211529)) (node (node (lf 14295441555) (lf 8265006138411358617658) (lf 14295441555) (lf 14295441555)) (node (lf 8523341883) (lf 1071960072789819452) (lf 8523341883) (lf 8523341883)) (lf 9150666052579048063144) (lf 3490139)) (node (node (lf 121508719730829) (lf 103366106153020) (lf 121508719730829) (lf 121508719730829)) (lf 15906611405) (lf 2023603) (lf 864777999202385950)) (node (node (lf 1342130966965370924) (lf 1062924286098538504) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 14832853203) (lf 139105067049149) (lf 131952939237420))) (node (node (node (lf 13356032135) (lf 1117024659453181980) (lf 13356032135) (lf 13356032135)) (node (lf 12953526425) (lf 8707863086577828479002) (lf 12953526425) (lf 12953526425)) (lf 1603345245998456930) (lf 3195163)) (node (node (lf 10268893319) (lf 1117024664419237990) (lf 10268893319) (lf 10268893319)) (node (lf 70922862567473) (lf 1071965570347958342) (lf 70922862567473) (lf 70922862567473)) (lf 1639370194860933164) (lf 3457383)) (node (node (lf 2080612377) (lf 122053777408080) (lf 2080612377) (lf 2080612377)) (lf 16040845519) (lf 16712114389) (lf 1135030260728823904)) (node (node (lf 15906218125) (lf 846753699786522636) (lf 15906218125) (lf 15906218125)) (lf 139103053766869) (lf 2089087) (lf 963869285968166964))) (node (node (node (lf 900803498022609030) (lf 8264952085320225423400) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1548349) (lf 1071965570347876400) (lf 1548349) (lf 1548349)) (lf 2007269) (lf 3309873)) (node (node (lf 10404224882845128286226) (lf 98415686320140) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1630279) (lf 1071977664975962192) (lf 1630279) (lf 1630279)) (lf 9298226494919463764140) (lf 3219847)) (node (node (lf 11611218083) (lf 630578719991365640) (lf 11611218083) (lf 11611218083)) (lf 14832804051) (lf 9445854497302812360888) (lf 810733704497758236)) (node (node (lf 35737416605737) (lf 8117459182130410602508) (lf 35737416605737) (lf 35737416605737)) (lf 69825498701855) (lf 70927023841345) (lf 116561655496788))) (node (node (node (lf 148437157003270) (lf 8265006130714777223212) (lf 148437157003270) (lf 148437157003270)) (node (lf 103916399599773) (lf 1153043558988234800) (lf 103916399599773) (lf 103916399599773)) (lf 1908841) (lf 3522881)) (node (node (lf 33537051025421) (lf 5369126960) (lf 33537051025421) (lf 33537051025421)) (node (lf 876635) (lf 8781713149551467921500) (lf 876635) (lf 876635)) (lf 9372022478413690945710) (lf 95667176431662)) (node (node (lf 11745435815) (lf 999873890375565320) (lf 11745435815) (lf 11745435815)) (lf 6510272597) (lf 16846250171) (lf 131951999713310)) (node (node (lf 1548469) (lf 8707863078881247084556) (lf 1548469) (lf 1548469)) (lf 6510338141) (lf 141304224751857) (lf 138554572406908))))) (node (node (node (node (node (lf 155653) (lf 7084252369413516525592) (lf 155653) (lf 155653)) (node (lf 1564857) (lf 891797393312710682) (lf 1564857) (lf 1564857)) (lf 8657838175) (lf 141304224555201)) (node (node (lf 9731932296) (lf 9150593961442522431532) (lf 9731932296) (lf 9731932296)) (node (lf 139101174472861) (lf 1153052355081388080) (lf 139101174472861) (lf 139101174472861)) (lf 132506789404901) (lf 3293511)) (node (node (lf 6241624093) (lf 135804450734128) (lf 6241624093) (lf 6241624093)) (lf 1679499) (lf 132507124990184) (lf 116557897359444)) (node (node (lf 57727649128457) (lf 8117414143935113560072) (lf 57727649128457) (lf 57727649128457)) (lf 8120885273) (lf 70926889492573) (lf 783718703803252776))) (node (node (node (lf 872488965) (lf 900818891990007836) (lf 872488965) (lf 872488965)) (node (lf 3825639449) (lf 8707755000186771390490) (lf 3825639449) (lf 3825639449)) (lf 17181712606) (lf 3195149)) (node (node (lf 14295474329) (lf 9150593972437638709312) (lf 14295474329) (lf 14295474329)) (node (lf 12953575583) (lf 9445723861019995635772) (lf 12953575583) (lf 12953575583)) (lf 8255283307) (lf 3342685)) (node (node (lf 253975) (lf 1153024870713393212) (lf 253975) (lf 253975)) (lf 6376005711) (lf 9224480056518695862450) (lf 783720902490964012)) (node (node (lf 3288702989) (lf 8707863076682223829000) (lf 3288702989) (lf 3288702989)) (lf 14967070875) (lf 141304224522429) (lf 963865987433283630))) (node (node (node (lf 1188972293469052932) (lf 900818892124225566) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1531963) (lf 103359462211632) (lf 1531963) (lf 1531963)) (lf 15906676963) (lf 3244321)) (node (node (lf 14429642887) (lf 98415417884680) (lf 14429642887) (lf 14429642887)) (node (lf 106115624304824) (lf 8781641079862801956934) (lf 106115624304824) (lf 106115624304824)) (lf 139104396091621) (lf 3285391)) (node (node (lf 6510092319) (lf 135805524607056) (lf 6510092319) (lf 6510092319)) (lf 184724396580942) (lf 16443547861) (lf 810731505474502680)) (node (node (lf 7449485359) (lf 1044912086343614476) (lf 7449485359) (lf 7449485359)) (lf 139103322218653) (lf 115457138711701987074490430) (lf 1144013271063314484))) (node (node (node (lf 1269899) (lf 9150449844055423057960) (lf 1269899) (lf 1269899)) (node (lf 33539064504365) (lf 129749620490288) (lf 33539064504365) (lf 33539064504365)) (lf 108203214782563847118798886) (lf 3473717)) (node (node (lf 120407194837147) (lf 98415686582284) (lf 120407194837147) (lf 120407194837147)) (node (lf 963883583378350214) (lf 1153043558988234832) (lf 963883583378350214) (lf 963883583378350214)) (lf 13503516619794991923246) (lf 3359103)) (node (node (lf 15369412771) (lf 8781280757807751200776) (lf 15369412771) (lf 15369412771)) (lf 16443482325) (lf 8523849851) (lf 963856091828633628)) (node (node (lf 483379) (lf 9445624755439914237964) (lf 483379) (lf 483379)) (lf 140202833862871) (lf 70926889590849) (lf 1008923973939626070)))) (node (node (node (node (lf 286727) (lf 7084387477402337886232) (lf 286727) (lf 286727)) (node (lf 1564851) (lf 1044919782925008922) (lf 1564851) (lf 1564851)) (lf 8657838173) (lf 141303419248833)) (node (node (lf 9731932296) (lf 1080969475362652206) (lf 9731932296) (lf 9731932296)) (node (lf 139100905906333) (lf 8707755018878469062716) (lf 139100905906333) (lf 139100905906333)) (lf 132506789388457) (lf 3342667)) (node (node (lf 14832345243) (lf 129754385449008) (lf 14832345243) (lf 14832345243)) (lf 1925339) (lf 958563) (lf 16107307147)) (node (node (lf 12416524425) (lf 891787498379329544) (lf 12416524425) (lf 12416524425)) (lf 6376104027) (lf 68726792364093) (lf 1008898685172187176))) (node (node (node (lf 188423) (lf 8265006121918684200988) (lf 188423) (lf 188423)) (node (lf 8120705081) (lf 999883785980477466) (lf 8120705081) (lf 8120705081)) (lf 15369789603) (lf 3162383)) (node (node (lf 116558702772370) (lf 1135030264822464608) (lf 116558702772370) (lf 116558702772370)) (node (lf 12819226783) (lf 9445777904215524180028) (lf 12819226783) (lf 12819226783)) (lf 16040960235) (lf 3318163)) (node (node (lf 122606218076311) (lf 135802974240838) (lf 122606218076311) (lf 122606218076311)) (lf 7449731143) (lf 8121131061) (lf 131954281373760)) (node (node (lf 7315234829) (lf 7305604284502109274124) (lf 7315234829) (lf 7315234829)) (lf 1810525) (lf 139104127525053) (lf 131953073455150))) (node (node (node (lf 110511187370119) (lf 6641602578033813061672) (lf 110511187370119) (lf 110511187370119)) (node (lf 138001528627387) (lf 1062952873400696880) (lf 138001528627387) (lf 138001528627387)) (lf 15906709733) (lf 3457321)) (node (node (lf 10268893321) (lf 74772159815688) (lf 10268893321) (lf 10268893321)) (node (lf 140750441906360) (lf 8781650087062056714310) (lf 140750441906360) (lf 140750441906360)) (lf 132507057627309) (lf 3473779)) (node (node (lf 1297071879068287000) (lf 1112516666074136668) (lf 1297071879068287000) (lf 1297071879068287000)) (lf 14698586323) (lf 2040055) (lf 1116976280136253464)) (node (node (lf 909359) (lf 7305757406889440149516) (lf 909359) (lf 909359)) (lf 9298167940976811344028) (lf 140204578824383) (lf 1135009370343440442))) (node (node (node (lf 147337511141389) (lf 1080990365681238056) (lf 147337511141389) (lf 147337511141389)) (node (lf 35738221977629) (lf 1044956066809086000) (lf 35738221977629) (lf 35738221977629)) (lf 131407143526599) (lf 3359035)) (node (node (lf 8043618172539944263818) (lf 98416625844250) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15638012103) (lf 1153052355081388112) (lf 15638012103) (lf 15638012103)) (lf 140203907735759) (lf 3539327)) (node (node (lf 98967590600866) (lf 693629114774667272) (lf 98967590600866) (lf 98967590600866)) (lf 6376054855) (lf 17114833147) (lf 1134992877669023772)) (node (node (lf 1466515) (lf 1062926485121794060) (lf 1466515) (lf 1466515)) (lf 140202833862815) (lf 141304359002361) (lf 131956428898400)))) (node (node (node (node (lf 548899) (lf 8264852999531353325596) (lf 548899) (lf 548899)) (node (lf 1564823) (lf 7305757414586021543962) (lf 1564823) (lf 1564823)) (lf 8657838161) (lf 3547567)) (node (node (lf 1728659) (lf 8265006135112823734324) (lf 1728659) (lf 1728659)) (node (lf 4362592315) (lf 999902477678149692) (lf 4362592315) (lf 4362592315)) (lf 136905372803241) (lf 3260753)) (node (node (lf 12684861581) (lf 140749501890608) (lf 12684861581) (lf 12684861581)) (lf 1810637) (lf 2007219) (lf 139647641542782)) (node (node (lf 3959808045) (lf 990866690986868744) (lf 3959808045) (lf 3959808045)) (lf 6376087579) (lf 141304224768189) (lf 864785696119324716))) (node (node (node (lf 11208302727) (lf 1080987066340999196) (lf 11208302727) (lf 11208302727)) (node (lf 12416622745) (lf 8560280126788628873242) (lf 12416622745) (lf 12416622745)) (lf 59930430972003) (lf 3293455)) (node (node (lf 5838675991) (lf 1144046261780856928) (lf 5838675991) (lf 5838675991)) (node (lf 4362592305) (lf 999907975236288582) (lf 4362592305) (lf 4362592305)) (lf 16846282987) (lf 3391845)) (node (node (lf 999903581552459926) (lf 135804450734160) (lf 999903581552459926) (lf 999903581552459926)) (lf 909391) (lf 7852433461) (lf 138551888011388)) (node (node (lf 59927477723149) (lf 8559982881516640485388) (lf 59927477723149) (lf 59927477723149)) (lf 12839492374438441861148) (lf 9445872513899808129212) (lf 837768496401563700))) (node (node (node (lf 110512261177481) (lf 8486285992607378423848) (lf 110512261177481) (lf 110512261177481)) (node (lf 1126004373065261234) (lf 990900775847247920) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16443613413) (lf 3326251)) (node (node (lf 32437673631771) (lf 1112510063367127048) (lf 32437673631771) (lf 32437673631771)) (node (lf 15302492360) (lf 999920069864292432) (lf 15302492360) (lf 15302492360)) (lf 9298240007368016167084) (lf 3408249)) (node (node (lf 1335331) (lf 630578717843881992) (lf 1335331) (lf 1335331)) (lf 1744981) (lf 8658034793) (lf 756690508969213980)) (node (node (lf 15973466287) (lf 8707709956493916209164) (lf 15973466287) (lf 15973466287)) (lf 1826911) (lf 2105473) (lf 1116998270368809024))) (node (node (node (lf 918820095555379338) (lf 8264952087519248678956) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 139101174472891) (lf 1044957166320730160) (lf 139101174472891) (lf 139101174472891)) (lf 9076843046387410583718) (lf 3375425)) (node (node (lf 1946378253) (lf 135802302988336) (lf 1946378253) (lf 1946378253)) (node (lf 127556839325832) (lf 9445732885811436437596) (lf 127556839325832) (lf 127556839325832)) (lf 8855513644349823500462) (lf 86871083409438)) (node (node (lf 125356406571176) (lf 891787497708060680) (lf 125356406571176) (lf 125356406571176)) (lf 1108007568553951382) (lf 17114816747) (lf 864777999537930270)) (node (node (lf 12685090997) (lf 8707854071681992327180) (lf 12685090997) (lf 12685090997)) (lf 9371954918371161129118) (lf 141304358969569) (lf 131956697333860)))) (node (node (node (node (lf 1204363) (lf 1080956280014962716) (lf 1204363) (lf 1204363)) (node (lf 2023575) (lf 8707709964190497603610) (lf 2023575) (lf 2023575)) (lf 141302345490653) (lf 3227913)) (node (node (lf 12147990675) (lf 1080987068354265146) (lf 12147990675) (lf 12147990675)) (node (lf 8523341871) (lf 1153024867290447932) (lf 8523341871) (lf 8523341871)) (lf 8855486620552901755048) (lf 3178845)) (node (node (lf 990895282651873420) (lf 135802303152188) (lf 990895282651873420) (lf 990895282651873420)) (lf 14832738445) (lf 2056419) (lf 1008893187278503966)) (node (node (lf 1342130966965354530) (lf 1071931485487497224) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 16846135515) (lf 141304224719085) (lf 1135001673762045996))) (node (node (node (lf 891803995751907463) (lf 1135039057962696732) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 16711688377) (lf 8707908122574102265882) (lf 16711688377) (lf 16711688377)) (lf 1603345246266916965) (lf 3277083)) (node (node (lf 14429659287) (lf 806221308240166920) (lf 14429659287) (lf 14429659287)) (node (lf 8657575997) (lf 1153030364848586822) (lf 8657575997) (lf 8657575997)) (lf 1639378441399517228) (lf 3178861)) (node (node (lf 4362330141) (lf 135804584968272) (lf 4362330141) (lf 4362330141)) (lf 184724396580942) (lf 16712114357) (lf 1144037459983581280)) (node (node (lf 130304812884109) (lf 891789696731316236) (lf 130304812884109) (lf 130304812884109)) (lf 123709890928845) (lf 70927023726687) (lf 1008905282241953844))) (node (node (node (lf 900812294115631238) (lf 7084387486198430908456) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 35738222026805) (lf 1153030364848504880) (lf 35738222026805) (lf 35738222026805)) (lf 1892455) (lf 3326257)) (node (node (lf 10404368998033204142098) (lf 846775145632071692) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12027664488512300269574) (lf 1153042459476590672) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9298240007367613317292) (lf 3391869)) (node (node (lf 12148088995) (lf 8117197971152999383048) (lf 12148088995) (lf 12148088995)) (lf 14832804051) (lf 1153058410315284664) (lf 837755302262030364)) (node (node (lf 1369121227842879528) (lf 8191246158425383026700) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 52232909938719) (lf 70927023808609) (lf 123158725263456))) (node (node (node (lf 148439304486918) (lf 1080969475228434476) (lf 148439304486918) (lf 148439304486918)) (node (lf 139100906021021) (lf 1062977062656868400) (lf 139100906021021) (lf 139100906021021)) (lf 66527500755045) (lf 3547567)) (node (node (lf 51129237069837) (lf 12013142064) (lf 51129237069837) (lf 51129237069837)) (node (lf 1486246157188972610) (lf 8707908159957497610334) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 132507192107241) (lf 98965711314996)) (node (node (lf 15503532199) (lf 1062924286098276360) (lf 15503532199) (lf 15503532199)) (lf 8120885333) (lf 16846119099) (lf 1116979578671136798)) (node (node (lf 16443220149) (lf 8707908114877520871436) (lf 16443220149) (lf 16443220149)) (lf 53332690051153) (lf 141304224751841) (lf 139654084034686))))) (node (node (node (node (node (lf 286725) (lf 1080958478769815576) (lf 286725) (lf 286725)) (node (lf 1515687) (lf 84667764441114) (lf 1515687) (lf 1515687)) (lf 794719) (lf 141303956250849)) (node (node (lf 9731932296) (lf 9371954890327439704108) (lf 9731932296) (lf 9731932296)) (node (lf 103915996946589) (lf 891816085681651772) (lf 103915996946589) (lf 103915996946589)) (lf 128108608659625) (lf 3342663)) (node (node (lf 51131384569869) (lf 122057803939888) (lf 51131384569869) (lf 51131384569869)) (lf 1794255) (lf 140753663541484) (lf 117657408987222)) (node (node (lf 10920940896786378440712) (lf 8191201120230085984264) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 8120967253) (lf 70926889492541) (lf 810740301567524904))) (node (node (node (lf 1105927) (lf 8264952078723155656732) (lf 1105927) (lf 1105927)) (node (lf 8120639541) (lf 8781541976481743814682) (lf 8120639541) (lf 8120639541)) (lf 17181712604) (lf 3260685)) (node (node (lf 14295670937) (lf 9298167925027583557696) (lf 14295670937) (lf 14295670937)) (node (lf 17114341567) (lf 8707863105269526151228) (lf 17114341567) (lf 17114341567)) (lf 893035) (lf 3162463)) (node (node (lf 516127) (lf 1153024867290767420) (lf 516127) (lf 516127)) (lf 7449747535) (lf 8389599349) (lf 837765197531136046)) (node (node (lf 7315267629) (lf 8781713103371979554824) (lf 7315267629) (lf 7315267629)) (lf 14698569883) (lf 139104664527069) (lf 1008901983707070510))) (node (node (node (lf 84122371432583) (lf 1008916278297755678) (lf 84122371432583) (lf 84122371432583)) (node (lf 4094124059) (lf 990895278289027120) (lf 4094124059) (lf 4094124059)) (lf 15906676963) (lf 3277089)) (node (node (lf 7895918115861830975622) (lf 135798813229064) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1153027620231151800) (lf 9445723866517553774662) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 132507057823917) (lf 3309935)) (node (node (lf 4362313753) (lf 130853897093200) (lf 4362313753) (lf 4362313753)) (lf 22549364817) (lf 991351) (lf 864774701003046936)) (node (node (lf 7449485359) (lf 1062926485121531916) (lf 7449485359) (lf 7449485359)) (lf 139103053717661) (lf 115457101795695841518534718) (lf 864793392700719162))) (node (node (node (lf 1155085) (lf 9298023796645367906344) (lf 1155085) (lf 1155085)) (node (lf 33539064504349) (lf 130849266335792) (lf 33539064504349) (lf 33539064504349)) (lf 108203214755541699262988326) (lf 3522869)) (node (node (lf 120409073885339) (lf 135799081926668) (lf 120409073885339) (lf 120409073885339)) (node (lf 1035941177416278150) (lf 1062977062656868432) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 13503584176538449985582) (lf 3383707)) (node (node (lf 12148121769) (lf 9445363544462503018504) (lf 12148121769) (lf 12148121769)) (lf 2007253) (lf 8389615707) (lf 1008892088102420508)) (node (node (lf 1482931) (lf 990868890010124300) (lf 1482931) (lf 1482931)) (lf 123710025162911) (lf 70926889394241) (lf 131955757809750)))) (node (node (node (node (lf 548871) (lf 9298023787849274884120) (lf 548871) (lf 548871)) (node (lf 1466535) (lf 1062934181702926362) (lf 1466535) (lf 1466535)) (lf 794717) (lf 9482770506747171700928)) (node (node (lf 1204243) (lf 131954818531374) (lf 1204243) (lf 1204243)) (node (lf 9298023808194401697948) (lf 8781541995173441486908) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 136904835899593) (lf 3178833)) (node (node (lf 103914386186381) (lf 135805524607024) (lf 103914386186381) (lf 103914386186381)) (lf 1794187) (lf 111830139851395718072385586) (lf 16107307075)) (node (node (lf 15637749897) (lf 8191246156226359771144) (lf 15637749897) (lf 15637749897)) (lf 6241869907) (lf 114852675792889672658419772) (lf 131952670801960))) (node (node (node (lf 319495) (lf 1080969474154692636) (lf 319495) (lf 319495)) (node (lf 3825541145) (lf 1062934181703188506) (lf 3825541145) (lf 3825541145)) (lf 15504007331) (lf 3211535)) (node (node (lf 116560313385106) (lf 131956832010342) (lf 116560313385106) (lf 116560313385106)) (node (lf 17114325167) (lf 9445795918614033694780) (lf 17114325167) (lf 17114325167)) (lf 15906726115) (lf 3342687)) (node (node (lf 122608365592731) (lf 1112510067527876678) (lf 122608365592731) (lf 122608365592731)) (lf 647239) (lf 8389566565) (lf 1116998270033264704)) (node (node (lf 33538393350157) (lf 693631313797922828) (lf 33538393350157) (lf 33538393350157)) (lf 68725987057749) (lf 9445872513900345131228) (lf 1116988374764159022))) (node (node (node (lf 110512261111943) (lf 9150359772062875484200) (lf 110512261111943) (lf 110512261111943)) (node (lf 138001394393243) (lf 1071960072789655600) (lf 138001394393243) (lf 138001394393243)) (lf 15906709733) (lf 3162411)) (node (node (lf 12416393353) (lf 98415418146824) (lf 12416393353) (lf 12416393353)) (node (lf 581699) (lf 9445732873716808532038) (lf 581699) (lf 581699)) (lf 139104127590573) (lf 3506547)) (node (node (lf 1297089471254331416) (lf 1153042462899437660) (lf 1297089471254331416) (lf 1297089471254331416)) (lf 14295916691) (lf 2089207) (lf 1134990678645768216)) (node (node (lf 12752117926) (lf 846753701128798220) (lf 12752117926) (lf 12752117926)) (lf 9298167940976811278492) (lf 9445881521099734106302) (lf 963875883037933632))) (node (node (node (lf 1206988891270258692) (lf 1117024660258488360) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 68723839311925) (lf 1062970465587003440) (lf 68723839311925) (lf 68723839311925)) (lf 131407143297191) (lf 3391803)) (node (node (lf 8043618171440365453450) (lf 846775146571595802) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13490512009) (lf 8560289170271767347292) (lf 13490512009) (lf 13490512009)) (lf 140203773452495) (lf 3309953)) (node (node (lf 125355869667490) (lf 8117261021547782684680) (lf 125355869667490) (lf 125355869667490)) (lf 122609976631495) (lf 16980599019) (lf 1144000076923781148)) (node (node (lf 1387141674337476658) (lf 1071933684510752780) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 140202699579551) (lf 141304359002337) (lf 1117015862554853472)))) (node (node (node (node (lf 1138823) (lf 1080950782456741916) (lf 1138823) (lf 1138823)) (node (lf 2023615) (lf 846761397710192666) (lf 2023615) (lf 2023615)) (lf 794705) (lf 3383707)) (node (node (lf 10537345171) (lf 1080987067951611956) (lf 10537345171) (lf 10537345171)) (node (lf 4362592287) (lf 1044938474622943292) (lf 4362592287) (lf 4362592287)) (lf 132506789159081) (lf 3293521)) (node (node (lf 14832345229) (lf 140746079264816) (lf 14832345229) (lf 14832345229)) (lf 1941709) (lf 2056439) (lf 1134990678310223896)) (node (node (lf 1342104577880981538) (lf 999873890375827464) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 104576584825608357357961242) (lf 139105067180253) (lf 109962706681900))) (node (node (node (lf 13355786375) (lf 9298167905236374257692) (lf 13355786375) (lf 13355786375)) (node (lf 16711622837) (lf 8707854079378573721626) (lf 16711622837) (lf 16711622837)) (lf 64328745951333) (lf 3326223)) (node (node (lf 10268893331) (lf 1080990369707769956) (lf 10268893331) (lf 10268893331)) (node (lf 4362575929) (lf 1044943972181082182) (lf 4362575929) (lf 4362575929)) (lf 1941613) (lf 3457381)) (node (node (lf 122058542669978) (lf 122052099571763) (lf 122058542669978) (lf 122058542669978)) (lf 14966972615) (lf 16980582645) (lf 131956428857440)) (node (node (lf 12684992653) (lf 8707556834106585333772) (lf 12684992653) (lf 12684992653)) (lf 12839492374438441811996) (lf 9335178535360133824700) (lf 864790094165835828))) (node (node (node (lf 110512261243017) (lf 9150368779262130241576) (lf 110512261243017) (lf 110512261243017)) (node (lf 9224227824150620029082) (lf 999907975236206640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16443613413) (lf 3178801)) (node (node (lf 50029859676187) (lf 1044933528968298504) (lf 50029859676187) (lf 50029859676187)) (node (lf 15302557896) (lf 1044956066809086032) (lf 15302557896) (lf 15302557896)) (lf 8855504637150434525356) (lf 3449251)) (node (node (lf 1368227) (lf 6936606350433440595976) (lf 1368227) (lf 1368227)) (lf 6241820755) (lf 113643749955258445950943288) (lf 774704907478728732)) (node (node (lf 26941189365801) (lf 9445579719443640451084) (lf 26941189365801) (lf 26941189365801)) (lf 69825498701911) (lf 70927023841401) (lf 1135012668878323776))) (node (node (node (lf 918828891648401546) (lf 8264979109117012951084) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103916399665325) (lf 1062971565098647600) (lf 103916399665325) (lf 103916399665325)) (lf 9076870068535266164902) (lf 3408193)) (node (node (lf 4093878299) (lf 108863664209968) (lf 4093878299) (lf 4093878299)) (node (lf 745551) (lf 8707908158857985982556) (lf 745551) (lf 745551)) (lf 9372026984762365821102) (lf 92368641548328)) (node (node (lf 6912548903) (lf 74772159791112) (lf 6912548903) (lf 6912548903)) (lf 1108003719927611542) (lf 17114816731) (lf 963857191340261406)) (node (node (lf 12685090997) (lf 8781641047976964751372) (lf 12685090997) (lf 12685090997)) (lf 9371950412022486253726) (lf 141304358904033) (lf 131956831551590)))) (node (node (node (node (lf 1335435) (lf 9150341751067296202780) (lf 1335435) (lf 1335435)) (node (lf 9076653869361316282518) (lf 9445579727140221845530) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 140752589668572) (lf 3260681)) (node (node (lf 14295474323) (lf 9298167921729048674362) (lf 14295474323) (lf 14295474323)) (node (lf 8523341855) (lf 8191345264005464424508) (lf 8523341855) (lf 8523341855)) (lf 9150634525732254580904) (lf 3195229)) (node (node (lf 1302559) (lf 1062952878165819452) (lf 1302559) (lf 1302559)) (lf 15906480269) (lf 2056371) (lf 1116979578335592478)) (node (node (lf 1342130966965370914) (lf 1152996279988125704) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 14832853147) (lf 141304224719037) (lf 810743600102408238))) (node (node (node (lf 1122313) (lf 6641584558137745408030) (lf 1122313) (lf 1122313)) (node (lf 12416524441) (lf 8781695098869074690074) (lf 12416524441) (lf 12416524441)) (lf 130307766132963) (lf 3326235)) (node (node (lf 14429642899) (lf 1112466082901360648) (lf 14429642899) (lf 14429642899)) (node (lf 4362543153) (lf 8191345269503022563398) (lf 4362543153) (lf 4362543153)) (lf 13429788191944845590572) (lf 3195245)) (node (node (lf 6509813789) (lf 127555362160720) (lf 6509813789) (lf 6509813789)) (lf 184724396580942) (lf 16980549861) (lf 136355549110392)) (node (node (lf 129754989961356) (lf 76971183046668) (lf 129754989961356) (lf 129754989961356)) (lf 139103322218709) (lf 115457138711704186634747998) (lf 131953476108340))) (node (node (node (lf 900812294652502150) (lf 900825489865179176) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 35738222026797) (lf 120952453726256) (lf 35738222026797) (lf 35738222026797)) (lf 61029942616163) (lf 3375413)) (node (node (lf 10404369013426501156891) (lf 891789696731340812) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12027736546106338197510) (lf 1044957166320730192) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1957999) (lf 3416479)) (node (node (lf 15369314467) (lf 8190984947447971807240) (lf 15369314467) (lf 15369314467)) (lf 1745107) (lf 1121531563521933496) (lf 864776900026302492)) (node (node (lf 1369129474381430828) (lf 8560181039900245147660) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 69825364418591) (lf 70927023808577) (lf 16107765904))) (node (node (node (lf 148439304617990) (lf 9298023798844391161900) (lf 148439304617990) (lf 148439304617990)) (node (lf 139101174472885) (lf 1153049056546455600) (lf 139101174472885) (lf 139101174472885)) (lf 57731273498665) (lf 3162439)) (node (node (lf 51131384569883) (lf 7986610224) (lf 51131384569883) (lf 51131384569883)) (node (lf 1695949) (lf 8781713150650979549278) (lf 1695949) (lf 1695949)) (lf 141303419363565) (lf 102264246198330)) (node (node (lf 15503515811) (lf 1071931485487235080) (lf 15503515811) (lf 15503515811)) (lf 5839167513) (lf 9372081034554964132026) (lf 1134993977180651550)) (node (node (lf 2007221) (lf 8781713105571002810380) (lf 2007221) (lf 2007221)) (lf 70925010329693) (lf 141304224751809) (lf 1135043455203901560))))) (node (node (node (node (node (lf 548869) (lf 7084360455804573614104) (lf 548869) (lf 548869)) (node (lf 1515671) (lf 990876586591256602) (lf 1515671) (lf 1515671)) (lf 6510338129) (lf 141303956250817)) (node (node (lf 1187980) (lf 1117024660526923820) (lf 1187980) (lf 1187980)) (node (lf 139100905971885) (lf 8117459208518689669180) (lf 139100905971885) (lf 139100905971885)) (lf 132506789404841) (lf 3162443)) (node (node (lf 10537361549) (lf 127555362160688) (lf 10537361549) (lf 10537361549)) (lf 1925327) (lf 140753663541480) (lf 123154967126112)) (node (node (lf 11342766217) (lf 8707709954294892953608) (lf 11342766217) (lf 11342766217)) (lf 8120868889) (lf 70926889361469) (lf 837761899331797032))) (node (node (node (lf 73735) (lf 7084387479601361141788) (lf 73735) (lf 73735)) (node (lf 4362543145) (lf 9445624763136495632410) (lf 4362543145) (lf 4362543145)) (lf 6913040483) (lf 3293453)) (node (node (lf 14295670941) (lf 1135039060378615872) (lf 14295670941) (lf 14295670941)) (node (lf 12819325087) (lf 9445732868219250393148) (lf 12819325087) (lf 12819325087)) (lf 909419) (lf 3211615)) (node (node (lf 778271) (lf 1153057306910392380) (lf 778271) (lf 778271)) (lf 663631) (lf 8121131109) (lf 131953878720570)) (node (node (lf 4094009357) (lf 693631311650439180) (lf 4094009357) (lf 4094009357)) (lf 16846119067) (lf 139104664527037) (lf 1026916382216585262))) (node (node (node (lf 110510650499207) (lf 1080987066475216926) (lf 110510650499207) (lf 110510650499207)) (node (lf 8254873627) (lf 999902477677985840) (lf 8254873627) (lf 8254873627)) (lf 1876195) (lf 3293473)) (node (node (lf 1253401) (lf 846775145363636232) (lf 1253401) (lf 1253401)) (node (lf 140750441922748) (lf 8560289158177139441734) (lf 140750441922748) (lf 140750441922748)) (lf 139104396091597) (lf 3482023)) (node (node (lf 6510092317) (lf 135805658841168) (lf 6510092317) (lf 6510092317)) (lf 6107619411) (lf 1040503) (lf 1008889889079164952)) (node (node (lf 385063) (lf 1071933684510490636) (lf 385063) (lf 385063)) (lf 9298167940976811344076) (lf 141304358887647) (lf 1008908580776837178))) (node (node (node (lf 147336437276676) (lf 9150593959243499175976) (lf 147336437276676) (lf 147336437276676)) (node (lf 68723570860085) (lf 140746078945328) (lf 68723570860085) (lf 68723570860085)) (lf 131407277777123) (lf 3424567)) (node (node (lf 6862900449933387776138) (lf 1062947927746248716) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1035945575462789254) (lf 1071986461069115472) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 140203907735787) (lf 3408255)) (node (node (lf 15369347241) (lf 693629112627183624) (lf 15369347241) (lf 15369347241)) (lf 1761367) (lf 8389615675) (lf 131951865495580)) (node (node (lf 1532083) (lf 999876089399083020) (lf 1532083) (lf 1532083)) (lf 140202833862863) (lf 70926620958785) (lf 1144031962760986710)))) (node (node (node (node (lf 286739) (lf 1008916277895102488) (lf 286739) (lf 286739)) (node (lf 1466519) (lf 1071941381091885082) (lf 1466519) (lf 1466519)) (lf 6510321745) (lf 9482770506746634698944)) (node (node (lf 1237139) (lf 8264979113515059462196) (lf 1237139) (lf 1237139)) (node (lf 9298010295745849426076) (lf 9445624781828193304636) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136904835899561) (lf 3211601)) (node (node (lf 121506572230797) (lf 135805658841136) (lf 121506572230797) (lf 121506572230797)) (lf 1925259) (lf 2056437) (lf 136349106659448)) (node (node (lf 128105521160329) (lf 8707754990291166740488) (lf 128105521160329) (lf 128105521160329)) (lf 8255152219) (lf 114852675792889672658288700) (lf 1134999474738790440))) (node (node (node (lf 581639) (lf 9298023790048298139676) (lf 581639) (lf 581639)) (node (lf 8120639513) (lf 1071941381092147226) (lf 8120639513) (lf 8120639513)) (lf 1053968771944571042) (lf 3244303)) (node (node (lf 116560313417874) (lf 139654084493438) (lf 116560313417874) (lf 116560313417874)) (node (lf 17114325151) (lf 9445804925813288452156) (lf 17114325151) (lf 17114325151)) (lf 16846266603) (lf 3514795)) (node (node (lf 104464276209814) (lf 1112519963132674118) (lf 104464276209814) (lf 104464276209814)) (lf 7449862223) (lf 8389566517) (lf 1135012668542779456)) (node (node (lf 59927477755949) (lf 8117261023746805940236) (lf 59927477755949) (lf 59927477755949)) (lf 12839492374438441861204) (lf 9445872513900345131196) (lf 1135002773273673774))) (node (node (node (lf 92919001391241) (lf 7084333443002902364200) (lf 92919001391241) (lf 92919001391241)) (node (lf 138001528610971) (lf 1153024867290284080) (lf 138001528610971) (lf 138001528610971)) (lf 16443580645) (lf 3195179)) (node (node (lf 101165338640520) (lf 74774777298952) (lf 101165338640520) (lf 101165338640520)) (node (lf 15369674953) (lf 8707908146763358076998) (lf 15369674953) (lf 15369674953)) (lf 139104127393965) (lf 3539315)) (node (node (lf 1297089473536049180) (lf 1153057309057876060) (lf 1297089473536049180) (lf 1297089473536049180)) (lf 14430134419) (lf 2023655) (lf 1143997877900525592)) (node (node (lf 130854635823270) (lf 8117414146134136815628) (lf 130854635823270) (lf 130854635823270)) (lf 9298154428528259072156) (lf 9445881521099733975230) (lf 1008911879311720512))) (node (node (node (lf 95118293082253) (lf 1080959579623637036) (lf 95118293082253) (lf 95118293082253)) (node (lf 68723839311917) (lf 1071977664975962160) (lf 68723839311917) (lf 68723839311917)) (lf 9076870068535266394310) (lf 3522875)) (node (node (lf 8043618172539877081226) (lf 98416626106394) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 128106595147913) (lf 8707863122861712195676) (lf 128106595147913) (lf 128106595147913)) (lf 9372026984762366017742) (lf 83572548526104)) (node (node (lf 125356406538402) (lf 8707556831907562078216) (lf 125356406538402) (lf 125356406538402)) (lf 122609976533143) (lf 16980599003) (lf 756691608480841758)) (node (node (lf 11363716799950966136882) (lf 1152998479011381260) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 9371954918371161194702) (lf 141304359002305) (lf 1135030261064368224)))) (node (node (node (node (lf 1204359) (lf 6641584557038233780252) (lf 1204359) (lf 1204359)) (node (lf 1368215) (lf 8117414153830718210074) (lf 1368215) (lf 1368215)) (lf 1056865) (lf 3178761)) (node (node (lf 12147957907) (lf 9298167918430513791028) (lf 12147957907) (lf 12147957907)) (node (lf 8523358271) (lf 1062952873400860732) (lf 8523358271) (lf 8523358271)) (lf 136904835670185) (lf 3342673)) (node (node (lf 14832607389) (lf 891816092325429308) (lf 14832607389) (lf 14832607389)) (lf 1679501) (lf 2023651) (lf 1134992877333479452)) (node (node (lf 1342130966160048162) (lf 1044909887320621064) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 14967087323) (lf 139105067180221) (lf 1008900884195442732))) (node (node (node (lf 13355901063) (lf 1080989265364287516) (lf 13355901063) (lf 13355901063)) (node (lf 12953526441) (lf 8781641055673546145818) (lf 12953526441) (lf 12953526441)) (lf 1603340847951945826) (lf 3162395)) (node (node (lf 10671562903) (lf 1117024664285020260) (lf 10671562903) (lf 10671562903)) (node (lf 4362575921) (lf 1062958370958999622) (lf 4362575921) (lf 4362575921)) (lf 1639378441399517284) (lf 3408231)) (node (node (lf 122058542669974) (lf 122057803939920) (lf 122058542669974) (lf 122058542669974)) (lf 16040714439) (lf 16712114405) (lf 1117015862219309152)) (node (node (lf 15906349229) (lf 8781343810401557757964) (lf 15906349229) (lf 15906349229)) (lf 123709890978005) (lf 9445872510601273245884) (lf 109963243552820))) (node (node (node (lf 756688309946753158) (lf 7084360464600666636328) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1126003273486450842) (lf 1062958370958917680) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1941733) (lf 3211569)) (node (node (lf 50031738724379) (lf 1112518859460280328) (lf 50031738724379) (lf 50031738724379)) (node (lf 15302557900) (lf 1062970465587003472) (lf 15302557900) (lf 15302557900)) (lf 9298240007368015970476) (lf 3187075)) (node (node (lf 1859747) (lf 7305541231908302716936) (lf 1859747) (lf 1859747)) (lf 7852499029) (lf 1153058410315284712) (lf 783712106733486108)) (node (node (lf 35737416622125) (lf 891789697402585100) (lf 35737416622125) (lf 35737416622125)) (lf 53332690001951) (lf 70927023841377) (lf 1144019868133081152))) (node (node (node (lf 918828892453707914) (lf 900825490133614636) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 139100906021045) (lf 1071978764487606320) (lf 139100906021045) (lf 139100906021045)) (lf 9076870067985174806694) (lf 3440961)) (node (node (lf 6241361947) (lf 135802974158896) (lf 6241361947) (lf 6241361947)) (node (lf 876623) (lf 9445777921807710224476) (lf 876623) (lf 876623)) (lf 9372026984762097385646) (lf 94567664803884)) (node (node (lf 6912598055) (lf 990866690986606600) (lf 6912598055) (lf 6912598055)) (lf 1108007568553853078) (lf 17114816699) (lf 1008893187614048286)) (node (node (lf 1515701) (lf 8560289126291302236172) (lf 1515701) (lf 1515701)) (lf 1843297) (lf 141304358904001) (lf 136355549151352)))) (node (node (node (node (lf 1335443) (lf 8264925057125391384604) (lf 1335443) (lf 1335443)) (node (lf 4362543157) (lf 891797393983979546) (lf 4362543157) (lf 4362543157)) (lf 15101313244) (lf 3326217)) (node (node (lf 14295670931) (lf 131954818678848) (lf 14295670931) (lf 14295670931)) (node (lf 12953575611) (lf 8707854098070271393852) (lf 12953575611) (lf 12953575611)) (lf 1925227) (lf 3277149)) (node (node (lf 253979) (lf 1112518862949941308) (lf 253979) (lf 253979)) (lf 1695823) (lf 1859763) (lf 1134993976845107230)) (node (node (lf 1417261) (lf 8707854069482969071624) (lf 1417261) (lf 1417261)) (lf 14967070931) (lf 141304224653533) (lf 837765197866680366))) (node (node (node (lf 1188963496369373188) (lf 9150341752166807830558) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16711622825) (lf 8781713113267584204826) (lf 16711622825) (lf 16711622825)) (lf 15638241507) (lf 3178785)) (node (node (lf 10671546503) (lf 806229004821676040) (lf 10671546503) (lf 10671546503)) (node (lf 8657575985) (lf 8560280150977884684358) (lf 8657575985) (lf 8657575985)) (lf 1639378441399468076) (lf 3309933)) (node (node (lf 4362330137) (lf 135805256138832) (lf 4362330137) (lf 4362330137)) (lf 22549241934) (lf 16980549845) (lf 1144050654123114616)) (node (node (lf 1433647) (lf 990868890009862156) (lf 1433647) (lf 1433647)) (lf 123709890928797) (lf 115457138711704186634747966) (lf 1116991673299042356))) (node (node (node (lf 900812294652559497) (lf 7822284270745919422504) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 35738222026781) (lf 122052099571760) (lf 35738222026781) (lf 35738222026781)) (lf 61029942616135) (lf 3391797)) (node (node (lf 10404369013426366930962) (lf 891789700019830796) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 127008023060679) (lf 1062971565098647632) (lf 127008023060679) (lf 127008023060679)) (lf 69826438324271) (lf 3441021)) (node (node (lf 12148121763) (lf 8559919828922833928200) (lf 12148121763) (lf 12148121763)) (lf 16443482325) (lf 1153058410315186360) (lf 109961632940060)) (node (node (lf 1369129474381414440) (lf 8707754992490189996044) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 105784551419033653416149022) (lf 70927023611969) (lf 138551888052348))) (node (node (node (lf 148439304618014) (lf 1135017068803883052) (lf 148439304618014) (lf 148439304618014)) (node (lf 106115557073053) (lf 1071986461069115440) (lf 106115557073053) (lf 106115557073053)) (lf 66527500754985) (lf 3227975)) (node (node (lf 4093878285) (lf 16576544816) (lf 4093878285) (lf 4093878285)) (node (lf 1794253) (lf 8781713156148537688168) (lf 1794253) (lf 1794253)) (lf 141303419363561) (lf 105562781081664)) (node (node (lf 15503581351) (lf 1152996279987863560) (lf 15503581351) (lf 15503581351)) (lf 8120967255) (lf 2072701) (lf 1144001176435408926)) (node (node (lf 93696104730989123072213014) (lf 9445795892225754628108) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6510338141) (lf 141304224686305) (lf 1144050654458658936))))))
set_option maxRecDepth 524288 in
private def p20052 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4410a813107a608bc05985c108361b8c48a86e50de219cc5c0422f8ba6090439e422b875a088c115822f04f62444397427b8166088c186830904f608b41fa829516e21c4a14ac5dd16e2154439c870f04821c4213dc7210e3e177438e854b04821c52117c22b01660eb4186830907e608b438d87190bbe1c82115c3ad061a0c2411583f3048d08ae030866d0e2a174c111806300c2021c123822f16ce1c4420d8295023609ec2fd80a30142096437e870f0e061bec1158529160619d633a81ee8e2b018404387388bdb1c5439743ad844601841d6873b010e1c442f6891081031c440408732875b018404383ac922301840438b69084909061208b208103018402880808e0b018c15180c1025d0eb659c86fe86c70a942fb82c88447088c03080870e0e0d8c1d687050ddd0eb648880a30759091e0318131048d1c16030808700c6050411782a3025e03041c087049223018404382230afe0c3418186f10bcb0f3448a43ad8446018404387070afe0c3418183c70e060eb420a8a5c86c7088c03080870e0e1bfc2f28b3916d605240a386ef12221bc2111c061044619b41868b75166e0b241528215016615fc181806116fa03c448a83cf06c6021c2ad870f0baa1c4a5becb75058e10940308117010e1bc259bcb75016608ec11c8b37045a0184043870f0dde175438983e316f70e0c3824b37966e08ba5bac22300c22dd4336491580c6018448a89a716ef04045034b758c160184043870a8493078c1244b378446018c030813107ca2cdc04387050dfe0a8c304812f0e1e02dc1c186ee966f088c03082290cdb021c37f449380c60b061038203025d08a60318b7a8447018411180b30bb208a439d80870e2508a6249822e8447174c249822300c60184043822f0e7604c41e987130a8e158c33682970b821bbc371814504521b94378867302360964160466d8e26158c2a3806302620f4c03080b7025e0a4415386fd122217040f182610de21b9c36e866d0492245607980f7137d244603180b7025e0a4409883d30e262e042a385630b8219cc299c6e50dc5124e11182b100c6018408e82950926174c043873916ce046c12c80a101461bec381821f0a661c060f786750581124e212822380c2088c249841b010e02cc39c85d90bc61c2c389870f0a9a2cdc24887008927088c123c22d045f01845be422d80c6049c08f8a088447018c030873b0262106c04380b30bb21c4a0e4c3930252036a0e3c213059102ce0308087122a2444187806306122dfc379824716ea1be40e481c703962a0c5bb86f10e7604c438984f507a60f942e187050dc61ba437286d50ce6199c5c086ef016607fc117822d04461c3c37a84930df52e0603180b7014204bc37d82a705461bf458186fe96eb2dfc379806316e92dfe031811f14212df604386f2848f018c5b882470dfe2dee15182c9040e04ba123cb7116ee1bc4031813107a62454508830d06122ce438983ef052e030409782a705561bf437c8247048a072c0c985bd149e1bdc37182850dca1bec3398b028abf2c443104497892e157a5bcc0c106920dd25bbc0631422018407989c896eb0aac0e68217025d2dce33f86d10c5d2dc6030808696df1a9436b868c96db0cb4017806b162a01ea59cc063003a00541848b6b02620fb4157812f16721c1c0a486ee96d71bcc0a187068e731bcc09f86ee8cc31b54330466b8dca19aa38ac73902921c525b4c3c316cf1bc45b386f296af09dc5a6473d8dfe1c3c2ee87128e630a8439847358a9608fc5ab473182f20732249c4930d910ab615684f28e5b1cd439e85e70e551ca611b82a50589199639687290e61184e309866483df07840f74b6782761bfa5aac3c300c601845aa4b658e22178c37f464b8d8e192a39dc06307d604c2398c7310bce1cea5adc53d0b611ca62ed85dd0e511b4e03181e716b5197e262816e826b197c36941318262084c09a4b63829a2d863118b5f8db219025aec5410b6119e6309867896b70a7c12846b98d8e1ae2364c54b0a7608d42ac46158c2a1b242864b59885211ca33ac6750cbf1b7432f4b578a6a15625aac28302352d4e2b5852296a3079c2a685770a452d3e0d581d3894a12ea0e8c1d10422074a2dbc39d01d116ce2db850f0b65206640c885704ca216a5a6c1e70ae2095a5a5c55101760d241b94b3b8a9614dc59d4b4983ce09425a2c54b16892d1e29f85b4966b152c59a42cb8a9e05f42168470858f0b2c10182c6968b08fc29c855c910b21e42ee8884968708f40c84b41814601ce0308072967f01840dc831d00e92cf610882c48e7f0c6c08a80728e6f018418b80748abf08fc2af472d8e7e1cdc2ef872c88eb05ec23a4b3b847e157259cc0b7016a0fc41868020966f09042af4b3584821572599c5370aad2cc60348b2f83b6188c36c86568c9b1b5c326469f8c4a1946361869e8c2318443284b2d873e148a327c6d90c9d2cae0178b29838a01f2593c07d161f2c3c3274b2587460c42591c4a70386065a590c5350ab519f636b867c963f129425c4b1d8c9a1b5c3104b1b805e01f258cc18d00b52c5e17b8196962b1884589c6d70c552c4636b8636961f1b643164b0d8d7e1aac3134b0b812a0082584c54f02f60872583c15d004122e618b82d290db22e423e886c960b05ec2384b03843e096c1604463884e118a580c1590041) (ReplayFast.packedGroup 6 0x1ce60e0807e8ddb1294371c1c1033115de0c6805c855315dc15482528dbb071431546db8252072436cc00900f51b5e00f80a889cb12840e284e48dab11a417246d1805e0b6a367cb1300f91b3603e800b032d1b2e0e0862a8b8b009c2e0c1c100f9145628a8b9e8aab0c8419f44638a92118a232c54908c915162a285548a8f151c2e045c38a8e170a2dec5470b7916fe2a385c485bb151c2df41f1859a0b720f0c1e103e107b60f081ec85b70b3416d46c785262c0a357c1e7166119ee19b86e28ce30ce439c466f8cf619ba333c6d50ccd194e33886528c7b19c431e46358ce218d217dc6d905f50e5635783948d6b1b1c35a46b38dba1b6a355c6dd0d651a9635586ec8cff1b4433f46698dae19a234cc6d70d491436367850c8d131b3428646878d9614321cac69907290bee34482fa8cd31a1c17d41ff8cd207fa333c66703fd18ae1968b1a8b9f0184315434f869e173a394c54f16b117de2fb87288b6f018c2db4b338a962cca23ac54f08e903ae03180ea81cf018c07340ed80c603b2077c06301dd095e0f382568b9b15342e640e980c603a203bc06100ed01c603080708abb152c2ae45598a9615622abc54b0aad17462a685d088e7153c23944778a9e11da237c54f08dd2c162a78b0480eb018403a43718aa20dc21b9c55106e50dde2a8837688e31464238448f891e2cea5e8c1f701512f3e189835f179b116416b4bcb866e0c421ccc39b07312f261788a94978f0bf418283c88d8b1aac362444f887e113c2914bc586262e4e17982d280670c4c16c8b93178100c60188032978706ac0344bc185e619ca019c03304392efe19f868f0c471b643118bbd835601aa30fc6710c3d16be2b6853d8a7a16ba5ddc58b07652ee6064840d02a12e8e0148ba284730b0c118823901510e661cc8522976f003c06f4bb582361d525c6c0ff17192ece12287c68c731b6431c4b5f820603d451446c3803e02b2322c6450d8600fa34ecb5f0d39285e0c681729353285c4d480f7139d285e0798101142d2ec60c18040975f1b643114bad974a019a38cc0630e3128c651889f101fa26c2518c0f9020a28c22bac57504e92eae2c584ba973b0a8c5ce813696cf0adc5b3425583ce0a9c12a4ba980522e9e0118ba58c461b6430c8ba3819200fa5d0c0ff01ea040c4d74b9f8a3612cc23984f88bb71f5c3e785db0fa52e7610382c297370adc0ee465b8ce2196a5ccc3490a451c3e387882e97232e4406f4b97820e02440574b95803205b25c9c36108a20b5a5c8c00f03352e3e002819a971b03d44d64b8b85e219ca361c6c30c392e2620683b0970f04845c2c405019205325c1c73d0d1d1c5e347866c8d7b1af436c868e878f103c080871680870c4c1e34041808600040204b8184260b0a39fc0610e7d2dfe1b082d6878f2dec1e34b7d8c4a21f40a84b7b86be0d645ba4b798aa22de2403c80704ce202a129c1e704a518de31b86d70c7d1926338864896eb0c445b5c4b30962148a5b4c2b7029d1966355865916412d9e0de879296cb069425d4b5580c60c4259cc0c701552cde0e08790966315c41294b2183820772586c23905852bce1b080aa95b706f43cc4915835e06b44ef46298ce218a2488c0f900d521f636186448e7b1b6434e43758aa20dd239dc41506891ce61cb85c708360fca399c10307651cbe18b872188a20b4a38fc063012216da38ec68f0e37104c1a2471981220e8c074471780d61c5631486710d2e0d12387c87d00de1f52383c02300d11c161a281df0d7e1a5231dc5510a9a0fd228fc5510a9a0fba238c20d0a3e11c22cec6c30c75164e2c9859d0a451c0e01a82ed05c91bee0e684f88de7162c0d9810509762c3403546ef86061bae0f581e900411b96011818316611b8e23482eb05c91afe35586588cf31a5c351833d05ea0ec2201c4030cf21a2e200840915e519e62018adb07f22b8a201c4030826102c569418f831e033402e467386260d84168446382ea118a336c40f0689199635586be8c570c5c03b423d847a033a30dc30706160fc2273c4eb09ce0c422e7c0bd06e509d62a685ce84a3079c13a825102be17ee0488020847f08fc0c8424183ce09022f6c07b0bcb00fc2adc62b0dae185a294cb650e1d125e013849380d2188c36c8619007d0f9619383ad80d20a5631486710d2e0cfa148c68b05f509ee19e82478c5219c434b4241854e0942117c54b0ab508b62a5849684531b4430d42238e1e178438340c1839a05fc277408184462dc4388822901020a0c06082c6845308b45b88081048208a4060c22f010217bc0608246848308bc111830d0606179438b422f96e2088c388822d16e20204301822984521bca116cb710102088c00d822d048208bc09e89150e221c1c20d83bd058e09f40574241845a2dc404082230482030438882830bde0b1a120cb710102088c5aa8710845f2dc437840c1861a0c241f9870507dd0206111822f018202042f6422b8c5a052636c86bc81830eb41158493045e0904030808700c60c34098830907de030409782a705220f4c38386ff0e261bf40a381490a8e15a437886ef0b821bac33c8b808483174c1208664845f018404382230e2208bc115806302620f9424983ad04f602cc2fd870f16f61bba13dc5d30e7a09062a58b20845f0eb4389822b00c602dc09782a70dfa15a42a382230e22)) (q (ReplayFast.packedGroup 6 0x31ee25281a5032d31e60e08c77894a065a63ac0ed180a03a2639c00f032d2ca61998b288a8b08942a24c71839618aa637c2a701d9319e1788c6688a72a140178a9914860714315862f0cfe319c39781528887110c229852298d30d9c2e383f498cf188c54a4c659802316431a86a298c3047c5ac4c5b804e318261dc45102dd30be176867297ff01440554bd1823a2f62354c0cd17a11a9e079839302420f7c35386a90c7219fc06d800905b52f7e0058b2297af0df40a64bc982162e9e04880ec96732ce45d14617974600a4194836b0c2d2d5618880ed0af2094a59cc619175e2f5258ec09306da0d42337c45116fd058e0b180208a1b0924337850c939b2f9c16b462386562f7a0a9c9cd1232246c5aa8a910202054c5eb86230002000c18a8c2308ae309461782f105ae2a1454a835306ca0d74196862b081a30ec625859d0c5a2a6450a873d00c62ffc1d8462397ae054c4e68b551522040403386250ca2188c58e8a85006a103448c891b062a0b4c168845306a630041d88a9307120e4419a8a1505c6018c1b68c4b18852c763118c6518822a52311ca910202188c5d38a848c4731945e44153939a2d5454881011232246c54b8623150a2e9c2068bd7006a054c0028001000631740638c61152618dc50a806301222c741d1802101de04b462d46378722047c06d86370299054e3118a8517ae00d45aa8a91081a27340808a97174e019c312887d1672018c048802102a604740a680c718b9054e548840d02022e9c0a9841f1526049c422415382a60e8c6334b398c4a194443e862116222d54548840d139a040450a811b0722047c06d83b1029a023459c4bd796aa2a444e6810113022f5c5d4c023174b009c5d24623952e27345aa8a910202246448d832d005e31a45d480030b3a285431182ff074e0e945f382d28c4727345aa8a9102022ea4002832d005e000c2ce8a15163a0244077811d0c4601ea2cec391023e167406d4ba9939a2d545488101175231a4017832d162a019c6328a150c422c4c03d8c59023a2a4c1d18bd9152a11440c682d50146029c62e8c6d803205ba635cb6b164931a64e68b55152204045d482f1152a31940028c690c47188c3164c69805e0cb403d8c59023a047c5498a1507460244633c0ef163b090c25281ab03362c740354c65805e0cb45488101162a019c50a8621162619f403d8c5905b607c408e8a9306ce117c1d18a990672318e1fa83f10b8e10925d4c98117522f5a630c127080a31640a6887d0c61317e5898c5898b731740aa80cd18b53176043805898b7032c10e4c598662049c03d4b15805e0cb408f80f300f62c540334c57894212e25aac673139a315c5aa4c3f89562c960318b24985f07045214c11879e03b4602c2a70d5d2d565aa8a85139a301454b802f065a0c6448c891b06c22dfc5ed844308a618bc1cc867f079e0b6c2ca8367187e148a5aac9cd180a2a5c5428b550c4203c4608806a96ab00bc1968319162618ac03d8c2f0396047c0938a99142a2a4c255833916a930166028a8518af2e9c07880f3142a0e745ec809104670bb41b080ab015e02dc11980ce980f032401f4ba785da301c1768981174e2f5a602cc57065a0b3425281ab06263164316814905f60e241b08b7f079e10c46024c59805e0cb45edcc2f00f6047408f8bda98af03c4017832d035601ac3108b1300f6047c0858a148dab0cdc36a4c5587fa0eba629c31d037201da628c4ab1795313e0318091015231360ad802084ab15c412a4c4b895e12b42914c4983e206fc22d84f2988f0dac16d4c4588962dfa621c31506212ce61a98b3898830c5422582d298470c546114c2f872e0e745498a15066230ba61fc09306a130f600f816c986f070461b862a98770cb422f81cb187307c45b9862a986f008c3168baf186b068c03444c1862a110c22982cf07320f3c260831098670e942914c318b4a0e641884c2f825201ea616cb13166130ae22b8b7e98530c64613c59f09a11b3631386210c222c4c3664c25862a0bb4611c45705a530863658c1f8c5a2ebc0354c1d88ae0b5a598c33316611ae617e830709a907fe35c81fe98370d241b94c19814e05ca5f8c33317e1304e25584fb09a90dbe008869a81bf0e4406f40c586de0312600c38b180130460cf8c131821305e18a845309b214fc16b4c158a7e16c2609c3151232246c25784ad179e115c291835905ad304618a845709b20f1416b4c0f801601e2606c2ed006a0162605c5c707dd3026589807a8b3b1674318807a980f009c4c04c058afe12f2601c46905c130061fc83b0964b0ce45924bff87120e2c188833915252ff62c184ba97f72d2c1714bf98382004c316807c8027193c25281c100260bea30bc6170cfa0b6a593c1c1164e1bb25fbc35305a12fd6329829097e70c5c0394bf1804e2ca2220c15708812fbe0aa802097db0d742914beb89762fa617c83b297cf111c22c85228c1f171c3074be583961b142714be3806a0bb402d401196220e4400880da8ccf199c3744be196220e4406f8011802219a25efc45f03e11a0e3628682807f009c01f4bdd8486066a5edca1517b302440744bd793022f56011806696ff0c4c5bf4bd386d61b425cfc2eb0ce5004e009819696b3009c03d4b3b866e0b8a220c44108ce10ba598c027039601f258dcb130e712c0e034800100f9) (q (ReplayFast.packedGroup 6 0x6d403a4bb9856e040c5dc4d45836a01da667c4a7199d350e3468b1318e13506017862297c309142538be09a7f2e0c1d94d3d82162f62091c02b024601ea69dc6850c6a31c200cc01905960b9269cc03505c911be214846e9a6f031c0204d35838a2cbc0354079823e053c320863f0c722c4c03f807905ea002406d4d3382062da2698c1f902d534be0c3815502d534b607d80da8d3f1a7c035434387f60d0a65dc2ff197511960ba842708c934ae19283408da30cb43684d15882a3452609c44d063a06e46094c49805e2c4c33e8c4900f92a665e9802f15321a12694c39101ee036a693c10307fe0e2c5dd406d81fe01b2692c1a5094a0d0435e84b899d30bc41694c8187161a6458983ff18b2049c0128c808da319f4589802f0da201ec1b38ce89a4700a40f84d21836201a259cc10116711d8e20a80c90ec51c8617587209a3f157c0334d1d8b42134a672cce500d5346e1758c228b7b158c2de4d19862e0b4268bc2470aa91b0e36181709a2709ec03346439a26190a68ac3450d22344e1148c0698070cdc6014763808208a434883448ec31da43b0837b0ec5124e0138023092534460f88c91067d343e20a833c9a1b0c4c16b4d0b865a1b42684c3270679341e08b80b08ba30abc2e84d058636046403b415386ea054c1b947c98132008202ac055092a0bca05cc7bd0fa2096c3e440b5817202d40104d03864e01f22f2c0270bca01f2680c1e503d602ba1e5c5a3079533fe346833e8db72c4458983310db5330e27e8cc299fb00bc66240bd817a008267dc30b060a33e62a7854d09f1332e01380788dcf158c665858f0d671acc3734cf7864e01fa67ac40106870c8c1a14cf386160bfc27e84d08a8b14ac2a24cf18a9e15342774cef806e0b92641c0b1015607946414ced80620172675c4a1064a19a2674c11d07e1339e36c80da99cb1a7c1d84ce38d1e325a1e8c02f03e10f2e1e582ff07a1303e0d281c103ba195c32a864f1626303c63d4ce183ba195c32a8baf162601a4000807899bf03cc0d8806a99b72ebc5898cdb00cd337618e807299b7000403d4cd9894a066a66bc02905b5136e5c1834089a7134c18084da99ab0e8c075456d8ada15bc1884cd385360b72668c01902e1333e0e181988dab0bbc01a86d4999b0c4c1884b45891e2d1416a4ccb8ac60b72664c26d03dd331e27385cc998b0c9c19f8c9d00f9330e25584d699830e5c19c8310997f0c9419f4cbd8c4632442aa46638202323c64b464b8c96198a637cc6f17b132ee18584d499730c2c1e44cb788362f7265ac11500ed32ce1b28bec996302245f94caf874632b60838bd89957324c654c247192d324e0118c0b8202019a5d1c4151746324c19e461b8b8e109430d4bdd8672302a5c7c64f175e12940d582fb00d20e240028bdd01d9035e3278baf094a06ac17d806b00d2035c5c74ca78a961262652c44b1825328e25784ad06be32861ac85229813325c08f8c090d19327e207811f064e326c19e4c9d8c6a1a5a64dc68d16262d6264cc11f00f5325e207833c992b1a3419d4c938c3e1a5a5e2c4571789324633f8690991f091c0334c8d97060ed2644c4a5029212e25edc39105f52a465898654885710ac214802105ce0b9419a834e94871afc0ef4a1588360f324c0c00b18f5054e19a82e4802332244c08a43006a054c00880f100c2173c176867311722a4407b8a15164f02440b08020950b2c4c4224a4394862a1254bc3a3026d290e196802f002203c40a98c53152e2f6c50a8091148606945938bf904860e240764bdb802203c40a98c53152e03dc548831b00ee067c5ed8a430c5a2c9c06b801282d305a40584c8982a6322418e8a97002203c418d8a9105fe03dc50a8bd9012203b4121811d14861bb60d280270dda0704308863300f1322e0d2832d164d322601e801101e2054c0448072852318d41484c8786b20dca549c67315262dfa642c18b030e2c04641c08f043931ce175872e98cf094c2bc831098b715fc26c4c41818e02b2451c55311452ffe214852297132e24320814c971318e43278c7301b52a4e22882f292330e841cf84428023054c18b8010908b00bc196807a8983022439f401182a601840088a930c8a260442281070122173c2608a9107162e2448c8a84908b00445498645130210140938a1502620e4c5c48a8505da30bc20f88449713101409386ad866200bc1b583df0d5a2a6631a8c5892372e5c0b485ce8c8b032462d4453894a0bea008c15300c219140088a15020e02442e78453123300d4176802102c222e2229c64502a6004450a809109822a4420683a3020e2f6408e8a431232246c542802f0d9618bc318867f10fa053406380ab06ca0d746358a9918ce114a54ac2f1188116be2e384ee898319cc1b0811517fe1cfa008c11f02a6018448c891b09822a1401a82ed066a30bc17282e311720b44548842906da150c1a98391081a148c1d883a10d360c4424f84b300220ccc54c44c1823e00bc196807b0c5a18bc318873d0cfe21f42608a9505e219cc1688a9106a60e445c444c182a6246448d862305b62a6419c84c115220e442068bd707611306030867306c22dfc1cb811507920f3c2608311083616ba322c153011201cc39f81071522285408f8981004e10340648637029a000c3224c8187be0d9c1714c7f866e2dd263ec1c500fd) (ReplayFast.packedGroup 6 0xe543444d95837e13c26c9c57904ad057e0af80209b23055c2174b65894a2d926c7c1a1164536360cf89d49b17091407a8826942b0e5c50a4d89835e162c6c3c4a109752fae0d7858b0b93040c5f5457d8b9215f26c2c31b022a0f3a6c1c2b7038606840ee4ba7820e2e9a620c14d011a31026c0c64f18ed35fe0f281e902dd01c60da80709afb07ac0f280ac9af7103c5344d79800634a2038c11300e107d6065808f0155033606681f51a0d35de38f89b49aeb062c0c3821c9ae71c7c4d34d71821203b25cdc1af173535b60908d229ad71a543628be09acb05246714d5983f2045c02880b0832b06840ca4d3d883e22a25f0c4a717c1348e07a8b689a1f06d40084ce3834a2c7a65ac39119692e5e0a8869d07690f965cb810706360e744ea8d6b07c932d607b83b099530c6c6ac4ca7836a34c2645c39d079d065615b80f5048a07740ca865498bf024408480a89867043c1ce80ea98230e8c6234be18386138a5efc2a305852f4e0838bb697a3040c1ff8d270d3a2da25e4c39d17912dd60f281e902e12dbe623811a96af0bfc18584d696570c9419089909637153c1744b0582023002581c1eb03ce03b2557c10917a12ab6048810903f202ba555c3a718652a9e1928c969547101c191827a8ae315c42a08b570e3e16c254dc15502d907ce0f981729533153c65345d7834e059a242c2f709090a5e2eb82968cef03f45f0451784c619da215c5170855167607b859c8c6f03dc31b46a786521a9a119c2330ce5004e0d28012951f0c9c581455f81f6157a527c32d153128761908c969237246c4c44911805e322a112c22502691b861968bd280db008c036453b83662442062c037018901d618e807488fb089437043d1865a0f4214cc2990a75119623e846488c711f423149d5863632d24c4c31705ad11062588440869f15441a7480183f205ca3ebc7ff0fae178c400498186323592493c0b7026d249615f81dc89bf063402f43df87160f7a242c38b07f6137c1a18b6f07c10ab615684ee885310a42428b0492471a3464b471f82161c7a407c2ed05a51fd61908d228d9f0e7408883ce80eb06ec03a4373805e0cb41b98b2a82cf059c54d4247992e091c6ad46b588be1fd20b3c6b513aa059c551840f12461a3c5d786cf101e356a491c1670cda2a8a367c6b513aa04044938923175e1cf46ad819f062a307422b835306ca0d741da8c4b18b5059e0b38989064e105419e868d162619f46178a8f005e2f4c03d8aa7023a047c1cb8d3d14391ad60088327082a0cf435a8a1d023e00441938b1b149d1ad60838011064e343c00886b515460c6c5278077033e1a3c346864f16261b3c5578bdf1651248619a83108d9f1a3458980110d6a2a8c18d8a4f073a0c9c3678aad0e8f1a34589868f0c9e07044c085c08d9f01846288b748d6b35b41938ce3081e193c1938a4f034a07041a08c770d1a002c3674687804e316230fc38b07650f9618d811501220e746088cac868f06e426c416782ce00f4044417b89ee12e20b3c3e502ce22e4228861f02ce14243ee41678c3e0d1c1758aab07ca1cdc01e8a4f0a12060c3c68167045a1fcc3fb847b0fea0b7c0bd87e516860e0c3a4434787ca1cdc30f8011007a2a3c01483210aaa1a3c34681490cfa348c16d8011155a2a3c19082cd033e248449284a50cd212e425d8565068e14b421386870d6a10e423c82f28aaf1d1c1c187e28a7314e42ab4b758d962a3a1dbc359076e2dd2407c1ab15590f964ea80110046187c55681ab07c9187e22b801118562a8c407861f151e0c8462f8409067a1a3c5d78c93019227540208181037230646294c5f862a0b5a407c61f151e004419082290d22343a33cc0291669187e6158aa30022187c18f8335154e0fec19e861f004e0cd45538c5f0d19136e1d8832309b5187e60e8ca913aa30ac551801108120d4c6b986790c3e35c405180a7084a03243a38041101e01bc0c082cf02e535ce0788d719952314c4ea4ca998562a8c0088ca908120c544938923004630741ae836518960c4438a806917aa067c07d8a1d074e16c422184d899530044030806313aa287419380fb19522f52640c3311901307618a8c1c9adf0bb41684c9b864e326c64b4d6d98a62ab26b4c1c1064e0cfc662868f001634b63278c7a988f02440774b1783822c5c2e0454586920dc227bc43116fd13c627b830709e104d637081350a892fbe18e8076976f02440734b7180722fba59ac329188d163e2b3858e9353018c030830f974226a2060c30f061203040e84af383f205c2384cb710e1119de33b866103d91b8629581ee8493159c124461383821be229bc5371669151e07b8078852f158c14b865d0c2614cc370854707fe163a0cac64d162206640ca82f9176d157e1c88d2d0abe01aa2b4c01b15e514ee2b48546846b14ec11a40db9ad2036a11ac2350ab931261968c489ad70a1c1e74d6985ea01ea6b3c59f037935962d584d69843068c6104d638aa61fb26b0c02f06e72dcc311421384260dca682c1b51a09357e03f8a9103b9357668b806a96372c6c3464d5b820201aa113c1db044e07726acc10f00ed355e0d6810500d53556589868d0aa9354e01180691aa32ebc3478cbe8b5316a42914d379a6e02a2039c10700e5353e2e08cff962633fa6a6c3270b81352e2e08a9103b535260e081da9a8f)))) (q (q (ReplayFast.packedGroup 6 0x236408e811f17a623aa025c081009623d4077c0350dd5012e19080451202325c34b81e703d618d431e86d9108a23ac08e83a301dd01160f0820b040207940f5841b0592244c0258045018e16a40544045808a07841fb81e7179223ac11788f1057603d40a28265022a0efc46c81510c822ebc29d8c1d121509964178267104d08be106820b040214640f381e5022e2f5c6e34145841a082c100851903ca0f0c1de8dc6809708040f0841b0a2608bc489820b05920e5c02280810a3a083c46180cf01920514478804b0e8a1d2c2f185dd0e9a1d3c1e08748828b079c0f282bb100e202c40682650786200a025c87501150116025826b1226082c10082c903c202040f28045098504fe0888824808b09a4135820b04020b240f280871122244c04081e903ca07ac0108045101202040f481eb00420c9c01282bb11e2051409f807b16261a340f2866d104604644804269810209a428b452186420cf4542868c8a2f09ac489820b04020b240f0808103ca130e3da81e50a3a144c1058201045e108c21287bf072e178c2ee87c10f861ef41e0c3c1198d09ae135804b8112012a135c26b0096130c28b89050416083c0f28137024e210a28bc0511af9130e135890500960784040820b041e07941a985171202130c4758133024209a442145178a4203c407b851711d51486482808103d207ac63280250041145e105820f03ce07ac09b80e689870efc412426b8096078404081e503d6106c48080890dd601140438327192e1a3c34680a90c722c4c08386d911d509a602386ea80970204134804b0dd509a6100820f03ca230c06780c90e85012e28982010a42083c0f2803506ea1ee43db804b05e21d0c2ae83830f7d0786134826b098610540f042838a5e163a0f0c20b04020b242e982c304b223640f381e50f8e1eec14187ef0ace14bc2d6827f0a2e12d42c686df0cc207822d6c765020203cc480882511d5145e48581ab0f2d0a0e2d18283120204043b244c384d6236413481e703ca20a447888790e3a240420781010f8e1eec3b2821f0b9a1fbc14587970cea130c28b86c68987147428985d30b5a130c3f546758e3a2404207826904d623640808765105223c443c85cd0fde0a2c5ba45cd83ca1eec10f81e70f8e240428e85130416080433a86c70ba6160c2f185d912161fac3f687f10ab213ec2e646758a5e19d238ec26904d6236441488f103ce079420a871d0afe045c146471d8fde168c2d5891312161c740a48b4e90f310543e7482984d609a40f381e504b220a43e287b50f9e098c1338419081e1e4c3ea89131ace2402414c269082a079c0f287c704b61eea135c2690a3a144c105820103ce20a416188f10e7e2404207826b0b6a33740838bb311d520a6038826984d2021c41488758402083c0f281eb0226033c054487383762fba414c08103ca07ac08980a9008a1baa412c39d160509a620a826884d7079c0f2826b104a227412d8896904b079c0f2826104da223a135c1e703ca224c44c8267114909a6478820b04020b0c0f381e504d2224c44c826504c620ac6f5887884d3079c0f28825111e09ac13488291bd621d2412c1e504b6097c12e8873104a37ae037808686770c9419d4ddd801a33aa6b8c63f02990936048824d1ae135460818ddc8bd307e4698842902e1161e2c382bb0bd111d607f8295852a01aa237cd5100d5066e23a846f033537a6048811a9bcf024c0574d87860a0f3a19dc1a9081e162c6c3833a9bcb15fc1da4ba380462e8a6f1c2f3184537860488d709b6f160c6db4ddf801e06726eec58b0769376e0028c768ccf312c1ca42b5856a199a6ecc0a502e5375e0838bf28cef19dc3464dd5883e1f6a6e4c0bb06ed1af635e8c568b530efc05645998b3216a2442cdc90021220e44288829ba70d6c04980aa9ba30404079896c83370b2c0b640dd81b2037400782f90335373e6e780f9020a28d26e7ca1b01f62a7a6e6c0f301fe286a694ca9701d91b6608f86d91a51372e07f8101153d066612181cb0331372620c81669b8f07d405781eb04392e965d280669b8b161c1da4dc3866217b213bc277015d37062c88522872b16ac18c84d886d30da41ca4dbf824e21126cac45b1b2936f615284f499ff04245ec4c8b99fe2112602c0ff0202260a5eac71f17923014645414180d22ebc347862116260c9c24b8b5902823422307c41b0c1d2d865b080668273091466c800f01b100fe193868f0d1a1a445d78b1304522f545ac8139007d36ee0638c5e8f2b06ac3ca45df8b72176c2ee85df0fd936e601a82e69b6f128425b45ed804e17b26dac54d09e136ce1c583ae8daf07e436b4db1864e1cec64e807e8daf1b5c6984daf8c9e065a6d6c3210675361e34781491b0d36ae5b8821c9b53072c366c6cd00d1369e55580ee988301a431386210c222c4c6204d9f8c5e19fc3704c419b3e01f20e4c1c90242310262fc1f918bd322e0858c8a97af0ef4146437986f22f5a6d2c0f30299187e1ff861e8797045c1e54273853e09cc3574d1f81e6347c0e44837890220da0e4c0f303912cbe5978d209b3b0c946ce4da3890e140a6d0c32315f9367e0058c769b3b128427140b183ee02c264ac3251929366e67a8c91166936662c580fd076512fe35e84be9b2f0a841624ca784862f22344c1f9022602c405780c7003e01040c08ca6872b) (ReplayFast.packedGroup 6 0xeda38bc06316a919160d28bf88ae715cc18845b7881a33922bcc0f10c890e2600889050e5e261c1768673120a1cbc4c382ed006a2a7c20785b713a6018445c87170cda1a3c39e838901ee2c9c50d438985da22e468c854306a600d4030842b062e2a7c48f891d18020ec414b838907220cd41888a1b05c60d242918579174d1c5e2db89d3153e173c33683270d1e1a3431c8b130db2244a2dbc72f130e247448f85b70e2e23d403547178e2e2a7a397c415068a24143478baf01921a4411480410e5e292a489c10714351cbe0c18aa905d62e7c3978a9f1926274a1e1c32107861b722dbc0f1122637346e585b716fe0d845e480630d5202bc153803102c524860e58d02920b2a2c20a8904922f024408383a3023a03a2489c0911b99242e08e8cac920b0c9c19e868d16261b2c5254901805e171c19c84f509de06fc22d8c388f7b0c9c3de466986622c4c334800d18b123d60d581a31495236e0008005162d231e5898d4c90870c9c0e081a30286325a14bc0111086236c54e8297154a1024684868d162630944638a88852f004446d8a9d064e0a5a46dc011082a23d400889011512236c4e88d090d1a2c4c422811d0e3e03cc50c48f58022236c4e88d090d1e2ebc0358361183a23d2480cc2f108523d60d58aa491db0bb401a818d08a2017440782d505fa2fea475c0351631236e008832711b623ac19f48db91b6275454e48eb80220c9c52381b90e8e2a92473c2f10e5d236e00883270022236c5528c53020e0f0450c47718d1e1dc434648db80220a5e2078297148d231e3658a4691230c7422b8c1317251d8e0c1876290f306e44ea46e982ae11ac3744717975e1c5a43accbf185a1a32421ca47130a051c008482f83721352414c2ad0399209e15f81668ab7156c5d84825866631f224bc0230356125a411c1ab1b51203669d8d40901733bc60d4809836606b4540468396e6342a195cd410d06117c250832b09c504a61c883f902521ab2403c2210309200e11b8d968fab0cb46a547c386c20f9239cc62d0e711efe582810118ca1a8c0008629181509361d3824c8d9f07bc36747bd88020cf464886e089b70fec1c584da8d27194434983428f7310c44c444cd9312173c26683ce8f630e8c67f47af867213e427985c70a111ace0d881c118810c1e2578307006a35bc359834905c51e7e5b78cd48f230e8c03189208ee318e458986d88e9f0cd43a6c03505ca10a402d430b873e0e8418583390b8e13f466184d509de166c5ff474b881e325c347873d02922faa0ddc1bb0e8b16846614715884a1f6a325c40f0e2a324a216c10d1a8905f60be842d08e512f608f884484ef2fa425e41ef822e024413b8bc8830b07bc32581848e8717543ea471d8bbe1fc2374c4ad085d1b1e6c0862c8d67110c4074661872e2f745bc86708cab0c4c660465388ae05b231ec0890e6d17b6013811f0b3a000c2f640d5864232aa069c63d0ca62e42003c32701ae18b425281ab178601ac0028001000e01ec06980d517ea336214ccbaf064e06ac5e1806b000e03c45c740d7975e2f0c00380d685170834100828b053211340c845c5997e1a3c1d6864f0ac70014591429983d207940dc8170851707a40f281b902d50a0e6a18cbe828f0c9c0138d4e827f12ac18c8cc0808b01140e0813e82871a3c3468baf16262a3a09fc5c50d8e011409f81a50346239a09fc6c70b8a021c106820b039a1e440de87ab027e1afc34a81470ba60d1412c86c7010e1e440f3879f03ca1e74100840f080e050c3d0828106c61ebc3d882830d660a620a1c6551626050c67b4147827e195c5d7820d04160734363808704020b243d085630d8e011415f814700d623a209fc0450d8e021c106820b039a17143c881bd041e07741458563124a103c38e894d027e04ba2b1c045057e1714022895105bb0c9c14bc74706810a2e02285c50d8e021c106820b039a07943ce8791037a09643d5822703ba0a5c26e81e70f3e0a4c2e9828b0f4a17d430285ff0f621eb43d7856305ba11f42f8c6610dd10a2e2e984dd008a1b1c04381e70f3e077414982590f2207943ce820b041e051c207871d0eae04dc14585c70f5e1ec429786e6852f140c28284790ba608943d685f90be218143d787b10f4a14bc14b81ee8e3b07740a187708dd7012401045c584d6171233ac1b71301112e18a844b09a1038e071811a8b8b01142e282b70d8e1c7410582010586021c33a84c90fa1184e5c18c968b8b1b1c02288db0b8a184c48b8c2101e203cc1df88ec8c27083410580ef010e073430945c58d8e236c02286eb118e1c1c3108b13064e171238ec0450d8e1bac106820b010e073459b46eb8d8e011413581a30342236a135c1b704d51b7e0db844d142d1b1e022858d004a0704662467583ce07942e6c7b50f8a099c3ea45ad95222e6a2d4c1c119f9163e03080ee8b1b018437545678356008c1d6453b8d1e336c34641418046050228cc3270a2f06ac12343c18782130e346866c87ef1a3439d43c39626248a1e0cb1316221b621dfc20b041e079c0f580e7152e2c0a135c1e903ca115c0b8426980463452132c1e903ca30ea117c3211745078618c8c508013008c68f80f300122eb20a2c3531839011604086eb008a24140f083f7004a3164589868d1a11012e08a8d00808b012c461804512020c9c0f38cab1936)) (q (ReplayFast.packedGroup 6 0x24c4158801102320a320a0c3bb028223ec4718949119a1c1c31386bf038224920a0c14111d2236445d80271a9a2c4c38dc68d0e3505063e0814111851f063f187c111921f2e01787ca8fc719ec01287cb864e07042e086b30c5a001469647c1864e008c3594755831a0992227c7c104b61f2a169c2eb18060c0425982d105a60d2422745d58fda1fbc2ea87f08ea71d5c3a987548fb3064c3ad42c985420b220c3c187153501260248c4c8bc317843b447b78c060b1a3a9c1d50ea51dd61c481a113891d3e17e8d868e03055c29143f3880e0b721eec96d12b603e44c143d785fa0bfc1f943d587ba0f5c3bf83d50ee90f66518829687af0f5c1ec87e68db30a840e646bd88061d92356c3330942208a311cb8d0021187e17e82e487bb1fc43f183dd0eed0b2e6dc82e3066e0b2a073c2a301cd14f65d0816681cf04bc69480e687830f0443688b687cf15546488d0a87030e046854199823e1b6c6b840598e9e247a01fc011082a00fc5208321067a1a345898059148a12f44208844807f06644dc801100b2291439d8c2f12e2008c01f419980b229140cc873e80b301640084357824e0ffc1c586ac80b3066402c866d050e1a3c5008baf1bae26e46498c0b12e2000417682f107ce290202cc327033201644b88287195628046eb89b880b306641ab805900be30340128a41031a0f9e0408199149219b4143891b0d1e1a345008297175e19f46eb83a30c4626e45268d5b04de23d21abc327081e0eac0cc80c707ce26e4080866d0fb61d7c34b853b084a028c0508649024a174c3ec87b702a20d5c10f870087cf0c5c30f41998a7a1a345898011064e0f9c522868f0c721b645008087062e19f404488f311e21ba41b2835d03320bb41788a41149200bc3708623052e31ac5264199810e14f43468b1300220c9c1f38a450d1e18e436c8a01020e173c0cf86e906ba0d9418b864f11e623c435e829718d60e8c5268ba7094e066235ec3e7148a14f4346838b149e19a452084a719020cdc526453d80220f9c3368a4489c31af465f43e789c229341f3829710e626e4008840118560e245bf84311b1a2542270c87313720c6c03088f311e21384520853d1a3222e41af835918fe0e6c5f3453d89c22904176808882f71a3c0a4817a89c30f9c14b87bd00210f9e43989b907ce2934266c33909990f9e43989b9099a225c008853d1482106c0b3871b0d1a19f458984dd07ce022431583d11a82138452482f1152a1414457489790e626e408a8361178e133229ec87313720cd4266c3970636018408a8b7f06c213341e48d85083615b429e487380ca021a435c1271b8521a60178cbc9083047438f8a009063324c0808b7c90130c9c604471580f6130e58984c28d27049c412429981220a6221ec501087919562078645991a325a321c327023e322a224c301197110f621e8c4b0b361124269443d89aa135c224843d1b8104e631c864f027118de0938a388c3f2d0468c432b83960caa25fc365131111fe44b825b114909de39e814904ed0f061e0886908f621aa1e0c48108fe22d20e9c11310e505361c58331004e1912004c00914cd034e06986a2828b03dc31b811f0006190c0a640b3874632b45d3812d085a319a004c0b3001229e418b81d3028a29c408a8361072e13320a2c1d3016606e405985cf081e0d1405981071422103c1c880f103a61a3c39e814507610a1e19383c083a702cc540828714e2074c2e780f10226041c0b38a110b160e442078d3f0cd9074e1438a71064e2a04059819f067e1a3c0a481b502ce162c0e94287950202cc18b800914f2275408a836116fe0e5c0cf8431079e1cec2bf84be81ab0a1c6f340d182263512059c61f14b627240598a7101a2299c20780d5010e25fc17887148c3f034453382eb016629c4043840f0e2909be25583391885034653e80b314e2272408080d115020c54137840d14ce308c1768a5b0642325c347868d175e1cf433e806700d600040cf86231506115c60e84ab09b20d4c6f2426f939202cc1378a7081a329c4068826f92fe07be5d48c9281a30344538840d096a142421288a881a312d4538810105da296c5338321192e1a3c5d7894100d502ce4e4800914f219cc1b08397062630ac0598117079e07bc50880f30cde14243b38d59011502ce4e48c2b1502002453c80b316fe10c40b380ff101201ac313866518ae2a0c32a849f097100260048a7114ce0c8c09380d11392040429d8c9681a300245388a6707f60f4c21080d114220c8c1c5810704de040c0b3887315021294334892284df00245388a6707f60f4c21080d11422041c0488765011209bc600835301560144418426f94ce00243498a7081a3049c1e980d101ee1b6c098863f0d361ddc409814f0c3e021c0378113108209bc0b3469181ee2e1a344c3151add15de01a82ef0aed002653389d3142204844c38a5b19ea1a4434b82290c920d84617897f00122e144e480f50d12059a4e9c98714b608ce048871f021608ca4e8cceb1929261e3de8a66930b358425e49518d7a34aa4a6cb6b0ca925060d58a80819f081410b80ce923f00d41768c0d00b62d2c2148db8923b022459f491b98b2327467a491385da00d402e48f5834e23d2374c1071235139619984e4888b11143744905812231ba0ddc31d03751cbe1cf8b1c877701144a043b78776) (q (ReplayFast.packedGroup 6 0xa4589867d1a0636543fa47e3872e32da3eac9d506c204540b48b7e8f8304145dd47b98a220ea23c8c53505e51e3e19f868f02920a223c4c5cf014e2622256c4ad1885176603183a718fd09462a18b98817f107c3f540b781222e9c0748905026e02dc05f8251015116762ec85dd0ff915d6017832d0b3a000c58a430185da0c043c84573993a1a4a13ac5750ae609d23c3c3211a2112063f984810fed1e160798c1f09791e060798b76836703fc0d9806a8eab2b3c57d87bd15c91ca60bc84f28e4b350c3364723840e2e0238ac05303211c1e4b78287133d0a0614082c68877113421d470196be0042110c1090261061611081848c1b152c2a6860c842f081c10b8190801f03cc007443b895e10ea1a3c31d068d0b2e01a82ca8a6b0c54652422b8a6a08aa152c3370549072607981c8860f0cb4480430186020c1a185c2ff0615198620d86608df7124429c42a1854236f210fc205167907ae10f81ea8ddf0d8c11b82c909f11b3e19681968bcb008c2f240db8a9e085410c854d0df5003e007800b16222c4c06d41c7840e071a35dc1cb19ed1ade16e89be8d67018c1ce81e08d571b7464e8cbe81b7047c06d45fd82fe1ca4277422b8bfa08aa108c21108e60ab2073c1b101ce07140008b2e8ccf0bac60143c5878a30521b1c23706c5197e1508b0c8c9b06d42e743cd872e0f32298c01b01510616298818485830b045ef417f89de05fc27a4629862a115c26a461982fa0082208c4111b89142e0d68388887714042c884d0832f06c40e086b3094a00140008197161e170221bc4370a1610ea300c1b70ccd0f3e5bf80af17cd0e6e1cd856d079d178e0788dd101fe25a446088bf16fe0d8418980af17ce111c2cc839b079d16362cb85a7183a115c1ae87010a390a36291824b05190c363f787ed0bc61f3a170c3131ade0d641af880f006a0bb4182830d07360b84077842b0a45160e59985391a1909ee13d8d2085c315442a782e08adf11ac6c8456387320d645b58ccc8ab30c4c1b086ce84df2464137452f809e02b228ec1b715e5144e17c84b6898b0e2c2c18c5488e30c74044807288db0844101819088730c9c38a43df874603a21dbc4a1064e06ac0e586cd000a00043778c76870b06c462b86bb0d822c4c3148b29000234821adc03505de017217bc09118e90b966aa8844815f024c08b81f906b602ba162c1830f050a9601c846d05c90a2625281a917550996589892084b70d7c1db40698d1e1a345d7864f1626236c03442418346158c61a423b8ade31d2115c23b0ab10896152857483d714bc66440e185122d72061c0e1048102f606180bc82a70d240a941e78342333a0edc3530f7102ae05580ad03f2046a012c02503b6068c35041db83b60eec01281a50d41076e022802511f6238c0d081d30021073e0228928828301144a2413d87fe0f7a073c1c50666352a012c04511f600944a280e7030207141998d4b03b60004013802f0cae23344948baf0b1e01a447141358d6e1aac21c40e781ce0094132865f0a05039e350804501ce0adc00882bd056200940e7850308f225140a085d303ce079409e828d0b4617fc2fc8931081a216409a8866827b03c40898d3511c5039e01281cf0a06050411580e70922181c42e40e788f200442e981e504b6174c10781e703ca07ac30582251096216413f8817027a039c41e4225841e079c0f58225109a219c13f881d027a039c41f425b90ae0894431422b828208ac12d86070bf2219212dc141039e08ac12c851d0a26079c0f2825b1032219443185ff0b6a21841e2838510bd096e12c820b04020b0a115c2590416080416181e703ca215c133885a839f00944a281410a0224f4012850108e2144c106820b0402070c0e7884910a61314428847b0aba21520a0c025041a082c1008505008a251447d8949039e070c42481b7058a050400840258c9a1c1c14580250775050615c884e804b1c1c0a0820d04020644012890711aa24f401383271afe10c4671822b0b81009638382f70c9a1c1c0a080250d421424100820d0322079c0f281830f021e143c38045036a004412d82670f1218043c74025840208340c8802511f60c9c19f8d7f0d1e10c46444025840208340c881e903ca35fc0b5843100de16340128619119a338c46386ba8c33060c3918d650c311c8e0f281eb1a6d1c1e02288fb0c9a163c38380451252070432f802f0fa91c1e2c781e903ca0eec0228929038200bc196862b1a9618cc0c086bf02d62e6c687464d8d421c1c0e080450c9a24a4017832d0d96352c316865f175e193c1dd8ddb1a41193635087550e0e0114106820b039a1932377cb0f1a05193601a81c103ce03bc37780630e461c944778245002206dc1dd864d0862203a3aac6a10eaa238c0a388ba8eab1a840a0804505ee1b9449e4707808a238a326cce30d761b04589864d0c52236c69046e583821b92350c04511f5197e0f481e50302197c0b543af832235fa17bc04511990506022814085eb2c4c68141418eaa233427f894911f613ec0a081e903ca070401382f500fa352c31981810d7e077415c8d0f02d50bd647d81c10eaa233427f894909f605041dd82f5065a24a417b86a1075e18cc498870719950ebe2c1840b075e0c5c1758bf68e0f04740f38c33023e23ba17bc2f703ce079433286bf09762ff40ee857f0b0a) (ReplayFast.packedGroup 6 0x4e2116c38f0951015602a822d0aae1fb216dc4131ac50a3633887e3023a0d9c341884483e319f468583671626211408e83390519078e19082cd0aaa06ac252868f0d1a0eb417d81490c9e035c33e800500022d3c25c8cd903e20b6c2b284350866078c2a483688933040432a449589fa3472248c6cb08cf196431940dd83420372172c2e508c61304172446388c61cfa06ec11f048a03d406e44638ce601443ea442785b20f6a1f3c40f093d0f6e18b8490865710c458f42e588c60b9408385a90c86281a172c46308ce125418b802f084e018419082cd0b9e067c2d486a114da240c2aa82e5198a0cac25283e70f0e1a3c0df8a6f05f6116c0a483db097229a421887af04b612fa24ac31d084e0b64248cc53167e06e422b8c23183a2e4c0298c1888c7118c24885550d1e1cf40a4831701a2103c24f8724892300bc1908c97123610e4143868d023a2c4c24881070965124631581c1091b217c506446780ca0b64041446380ca0b640418321192e1a3433e8b130d2a1a9420781d3005e10e4143891b0c5635041e8811d037e116c62981070d9600fc3268a0909560ce418384f9001216e42c340b18162320a213c06505b211e404144118672096c42785b108ce16ba1fbc3530dd1096e19c849a82730e8418840bf92fa15ec4d0408381060fdc12d8139017e28743468b130d96270a1d9c1b7100102fe05f866c82ef15340488da705522d44556834b19fd02fe043868d162618ac0df867d081e0f4422d81770766063401e80bf084a04d43ed878b04b207e424687bb0fda14ac40340bf89fe13c42e380be87671a342078b130c5619f41e8817708b6021c0df818d007a0ecc21281350f161fa412c81f9030a1eea1d9c4ff09e212642f987ea826b109416382bb0f9d020e1fb825b02720c84017808312be287464d8c9f12361a3408e89b313ee19f419c83a319ae0d9c1d9408384b604e41fb8411010619b4190874712a5020e1fb8a1d0d1a19f43fa8c9b023a096c09c84510106103c26e8427083e04d43f54427864219f466b83670fea0ce4213861a88230c842318961095614d460e81b706a61042231c02f0642287464d8c9f12361a3408e867d19ae0d9c23189b513f20ce41d18c6288c712ac27d853518921f9c0db830506720aa462389b087670fd41d98c10884f114426e84ff084a04d63ed87e90922125421387ed0f16149c09a846287ef096c09c83f716261b2c4df43b399fe0aa209cc139076600bc404840f0eaa129416e8855141629cc1d1840f121614823aac8e70642022418b845117e6351c4c480f106a619542c587259ad200fa31dc42d007d04e61d9813911ce18ea09cc08917e603c46eb8d690e4a04e4503463b9ad229aa1d9c63b0766103c42487550a420a1c08e8caf1475212631d83b318a60c8464b82870d1a2c4c08386cb141518ee1d983211826239c64b868d16260a1c0448dd709671b2c50643b387662bd418e802f12362bb461f830714662bdc08f84190a41126e1d084b306210ece609885084b70ecc24d863b081e212c20782dd138d017e22882f105aa0634043884904b6017a24fc49f03b7076c6a84725862e034401f449b8936103c392884b9a8634aa392c49b081e148408e802f123620242bd864d941e32bc53b449b8506105424d43b3876618ec392802f064228743468b130b82271a31dc28313e90f0e0448dd6876718ec1d9864d15fe0f0c53d464d98a6193462983c3050e041c505464d850e041c51e43b387661c9442d43b38e4a1134629840f06420b3450e868f0d1a0ecc58986cb020e283a31dc63b05062be231dc4150c76314c6d686950d1a1afc58981d3020e21346c1884a8c7716a4537411382261932289c0d1052d127e2c585130a190ece39e8c5301e22f6c1c8849f076615fc1a3421b84360854097863a90c71c7c4db444986720e5c28f831b00c2330408a8b7b0891209e2558c26827306a409c42f385e619ca15dc82700120aec01f42f3988a0bca430c73b13e21a3419c8b130cfa12f44228d0b135e04741b383a3051b0a341fa45c98b16103c64b868f0e7a05242e446138c26349a42fc09107be29d242ec1cd09e1216e017840f0a42246c143811d15fa32bc51f4859816e173a09cc4bd023e04e2428c02f12362bbc2aa868d162612f4428884490af0434658485586420b341c582911b7d1cce20782dc8c371f9c30d8c488a1b162c399438d871a1432429c1070e2f0244482871690a3245c51a45ad8dba07142d644bf8962262425f8bec895312a417d441188222552427c3390ada181a426cc711541104664b868f0e7a040c208865512ca15fc280844a909712f4503449b805e148448d849b15e1209e15b88268c0f0ce467885f9965a0c4224ec10301ee25a224dc11d023e32bc51b44778382050a146c5c7084a1b420c7c54f0a9612720aac2f1031a017422882d50146063c3e4836506ba032c052815502ae05cc23b81bd09361274282854b0c0e17e4146821c89bf0bc4228818d1092137c16a825b814a31b2021c25b008521261788b18908306dc2c684d8827304e4316483f997e1a3c120cbaf0c9e090241ec30f1769208e0be84f8903b367c3654819837232a240bccbf0ffb1a3c346864f16262ca40058d8e8af7130c3654307895613f418342578af6095a3f9c50118511fc62a78db48fcf))))) (q (q (q (ReplayFast.packedGroup 6 0xe3e013891a816313f4058437f89aa2d6c5ab4379820e2fba137c31504de13421a8c3970a460db41ac835085d30fb41744321811610843c540fd81fa1b6a188c9e90aa627ba185c0f7023e0cc41ff83071ad904f6312865110fa188434c8101024e0cc409e8b04860f190431f86391626339a17fc2450e4d0bd6193866d0cc61a3400082f485e70e8c1eb82a90f3d0b961a282d9834611da15cca53050e280a09ec37902790a6667a8acc80d3068c034428384861b8a125c68f0e7a0e3a0f9c4ab06720c2c188419b836e07ca094c56d16b903e607c8c1310f204a207cc19b053203e4141824b00ca021c16c84ab183a115c2a2849b03e214e421182bb058e1f4c3e6837f0f9d0a6607c828300ca021c259428f89560c646608c1d08ae19840f884ae849703e41418065095613ec043844d093607c414740f98496000c0408975004612ac18a80f91982185c52f40f98496000c4ba8023167203e2125c0650116092c07c82d917820c6425584fb089a13443f985ab051f0aec25f424b800630dc46888cd049509be13782d681f304a400180f91826279207cc00301f22972141ca95025109be2b68cb28377096c303419387fa27ba094c0030252064c52e412984de064c18a80030376281407d83910252297c1838009081623fc3508c1d0a560d4c00881a719c906ee0018c3f037509be18a81930d42000c47f8a6103360a0c03081d304de0c1c16b8539081a002415d82c7084a228a141c193000606ee5278a5e81070c542558c1709aa136427e80828327109c0dd819b01f3000c4998931062a00bc19685c1184218bc33f8b3515a630fc51480f90325092e6108105032501d60448074837706ec0cd8101184106ee00182830376004415b824a8507074c141428d820216da141c00300220aec125c1a1092108be0e98c1483c700cc60a8c1c837f018c2fd419b800626f40cd800311c62394017832d0b821244317867f0dc2279c18389ef0572064a0cdc8e311ca06840c9c52b0021063e23385c082ab0ffc3f54135905213ca058c56d0f7216c2056c0ad1bd202c205fc16f02fa0f02041c56d0b61000e041822f000500ce25581b70c51000e0198002800f0edc4be40038aaa001c001868d162631c405f40078aaa04d4001808305ca0b64347868d175e2c4c3158845023a001c5de829902a9001e0c784410382231435082db000d063e0df81c10d42063c003c00712cd04d62aa82e500060214017808306420b64347868d175e2c4c422811d0269063e67f824d155a0bfc1a58cfb031d04d609a891b0326308c0db879083271c1c3d889a28067000c019418f97ce2e4a0aac5e301f60f7209ac13500d603fc60282f3071104d602281350a1625ea09ac19f08ae307418a835318560d745c98415026a140421e84d311a615fc24c40678b32148c10e824b051d000e00182e500bd000e0aa80030106063c01f873b0d1a2c4c0c988451b7e12f4080811d00ce03c43c0871914d1064e001873b0d1e2ebc5de8082831f000c0c7808280cf15640338a0a831f345c0d9415581061f2c00140678aaa1a3c5d7808303c614845e1400380ce2e2c1418003032621a453d40678506000c26e804501060b9416c806705e20634228818f19d20b5418182ff02aa2e54636819f03f207dc05280a719da24146e7846e80cf0a0c04180670336040457a419b80ce03c4141800309ba140c041832105b2117c65e8001075a067c0cd86b5115a014c02886d711e9019e141800301060c8403380df14f50a0e615800301062a54146819310d20a0a146cc1d06ca0d741a98315152a115c001804501060c8403380df14d6242462584090a4e13fa141c10114d5064e355800281bf068c2e24067810632f465f8001191d000e0228283000616a453f4003808a0a0c04182e5000616a408080668007011414182e5096e000c033ca6d171629ec3de8a75051a160c28480090aa6021c3fb40038106000c47a8d5d0105000e04183210f7a19b4347868d0a762ebc31c8b13023a01ac033862b0326000c06f8a0d0212123216dc24d19662ab2141cc2b050630741a9831508ae020c16d85a914de00fc487866d081204143478baf0e7a0d741b2806b076a312c0cf8c5a85b716a4487852a850730ac16d8315010616a401f8283020a03e450387bd187e29a2141c2db0b5200fc041832105050b6e255831508ae06dc0f8849509b2020c190857f183a2a5429c82da8a5730741b2835d18960c5422b88408a4f15fc32245218002366a27fc4d9033e0a5227cc41d0806015216dc353084a126454a845718460ecc2c6805312960b6c4a744bf858e1f4225bcc2101050bee0d684748507069c14a408385060bec04184b705ca00bc27c82e5005e246c6b489c081070c8425b8083051a12fc19f868d1626211408e84bd05ca35a46b944f9923627e225fc08305ca27fc20c8521023a047c6bb43cf8ab22f521cdc39b079d12de017891b05ca12dc2d489c0896f0b94043808309670a3409f8395095f0aec16386fe872b12ac22b81f1836e0e52041c1f1005e0b640418cbd05f507c601782e5123621841908c970d1a0a1c01782e5123616a44d389c1074607c221ac589086a12da254c1b70929126e18c84fd104d104e5e78d0d1b2232821c7c3fb1b650da61c88d9886cf0d6460e42fb85ca16a44e34139895e) (ReplayFast.packedGroup 6 0x5c01c813f004a039409984fd0c1d04ce0ad8017007204fc030808502d500960308085004a1c2a072c337002e00e409f801500ae006c22285a50b2a0d4201cc017095600e407282010416009433a82c281cb005c22283370956039427e849b19e205da072c01700720cdc25582c7036e34144c0808b0242016c10482c919f1016e25582c703e211540db84450732016c0f082c901c904860e3846d046e2c243774039802e1acc01c820f0402082c106828b008a1a84466893711de04cc0c8808b127a060c090876e8073005c222803909fa126c2cf860d02ef022422a83990e16078201cc0170632111419b84ab02b600e40bc8177186105e600b815b007211142558179068e022c0c98bcf0731064e0b581e082f300e42228455073207840bbc061010e05ae15d86fe82b70e5400b40ed8542079201cc2150071016e222820104620e640b581e080730cdc2558219039a33e200bcc25002e115c254842501da005c0db844509560c5422b84d509b200942d3859700b600e4291405b866e0db41cf83f117960fbc00a805a81c711540db8445066e12ac07184d7037609f40b5412d846e066a094c2230e2103b618a8129002e06dc255845709b2165c07684ab1796007428e4129802e06dc22284ab00c6314401c83a5074e04a45558443075904a60db81e9040208340c88d3081db0ea41a58c1c8187176c2ef871d0bce1ffa058c5e10ed5013e2038d7a802f111419b84ab002e018418e8b3f0372314407680350b1e015c05881f3073e096c1bf84430a460d1c0fe853f0186013c36140b1802e0c740308c5103720cdc1bc845703720c7403084ab068e02c426a40ed923a005a074c337006a015c02e8b3b02ba02f46ba40e58dee020437a81d50df1038e236823707f9005e22b8016818b1f443fb85dd0ff5030e26484c7025205ca056c87710e209b443f40a58fae16743a187d281430c9c27f408f874215f202dc33709d20ba202bc5511635005e612801680730cdc06d401780ae13f40128445066e12ac045801703fa07dc02d8015007206445ca80db0996314455582570236028202dc05709fa005c36481fd01160b1c012844500b60854236808f014a046c04d80a700c605dc6d3815f049e15c4291872f0159029616380e90149023e02d846d042a015c27e80170d9207f404582c7004a111425582af054e028408d80e30136018c0968bcb02be1084263808e81430b1c0528091155603b202dc01703ee022c02b8025088a016c10b815b02ca06440df883d043205e408d812f061e1d5c0eb87d880b7015c27e80170d9207dc0fe808b058e009422283370956016c06d80c30236026c050806302ee2dc46d3815f043a1abc06280ad884a023e201826f015a002202dc4fd0d920cdc255805b0236038c0318c4280b7022c27e82c7004a111419b84ab01b6016c0728b49025e0c3c047875d0eb61bc40af825d107903960fb81fd01160b1c031809115562dc40af8c7501da073410e82a90256108413780090ea602b434580ff032502b6210808b06421f3c0ec879680b7009400881670832016c18784250ec9016e0088167083207dc0fe82c700c602445558b7101da0874154812b08421c7200bc08b00ae13f416383370956099c236805b002e0054668803901b6132c5a1823f18a202b4054811b084a30fc1d380e504ea100c130871d02cd016e133846d0116015c27e8025088a0cdc255805b01b6030c078811b00c602445808b71168602b41a98253084209c4131426f8bbe1f5a131c4210116004444282630f2d094e21282f31649030e04582c70186075e1298b490a1e03a604880e881872edc052c30f05761d7202dc267042e11b4045805709fa0b1c2558137025e018c0488b2516e22c042638b43039a313c21280c3014a016c01f816708321f3c3d281d70f2d099e02b817302de132c00e8c51011613f40128445066e12ac06d8425183a0d946598aab04b6046c18786bc84c3100c1e2826084c700fc14b84db04c50986130847f11390986130826d04ce2262130c88f04c2224a02bcc2500ad030620a87ea8127004414b832309b60a544e7405780ae024c0538c1c81270304255833708da024c678844502de007413740c181260302155c4810f19098e0d189ce8127083404941e582fe073427a40a58b9a113c130826d0f65024e10083ae80b7004415d87930f6a098c3e24057866e12ac678844507ba07940fe840b055a0aac213805b0122024c04b85230b9600d4043830f00ae31740b282df09a632ec1fa8591083e1af202dc3dd03ca0cdc2558cf1084e00d420582ab055a07f422280e900b6015e187805680b7056c0b280210606135202bc087046a00d402d805705be02943b04427881612ac19b82ab07ba07f46788445011610f40488426887b022c0f280e9084d102e1ee81e501830cdc2558cf1088a0c5460e826f09a20d741f680c109e90ff610b83fd03210f7661283dd1afe102a213c30f0ecd0aae15782ab09e9102e19b84ab19e2111418a8c1d101e09bc268835d003a14c41f6816f02fe2d0a1fecb090e510fb629f8b5287bb022c3b3830f135202440548b71168509c62018270832727940c989e681d32aac074416b803a05aa1ebc8b31162177445043b5903620dc41c42718f761e5c13882630fde1abc3e343ad8b4e1362125c24b0685)) (q (ReplayFast.packedGroup 6 0x6bc25281c1181e07740ca811d0cae28ac32782831865010e0218a5f13ce2b7c0d8808715b5010e56f808f15c6297c4f381b115ba02942d189e714be021c189893b126e1c2c0cb86cf063e2acc17080431add029e56f89e714be0ccc0cb408f811e2b4c52f8adf014e0a5c56980b315bd02e62da8b47179902ce15b81af05121b0432d8b208163356c379862505f21944206850c814f15fc52f811313ce06c46ad86270cca2d92047c08f15be2b4c14b858b14be040c41d81af111206f403787f8811f107c0478ad2814b1b944ca40938d9e2aca047cadd02262b7c52f89e70362356c31286510c4e199408089351272338c5b2852d0866160420688331102103412c827f04f20a14450889b112a0acc0f5865d0cd6185412483551969020e18a880f00621a2202cc1d10382222a02ac2c705762282029c32300670cf4346801f96261a1a00ec1d10f55005e0e88820802b005c27d84ab0896007c60e801501f2073c220801d0b2232ca00ec01709f6007401982c6809b0e44185404784d614aa01cc55104a100c61678058804b018c059401d802e110427d80f9002a073c2558c1d089614fc00e83590b2a148c00fc219003d007600b84ab09f6112c60e853f18262a5404280f9002a00cc18a8441089a11e425a81cf09ba00741e98339187e10446788b4d0e121bfc37e843706ba32cc14986b107da158429985bf0e25007600b84fb183a304c54a808501f2005418a8441039e007421d80250312007c659402581f2005400b8c1d09f60c5400e843b088211340e78a991965007600e8016803f08540e687f0803b13ec00dc41d08061faa00bcc230956006c27e8457183a0d4c07c8015039e005c2cf8629003a17bc2bf80ed06120ce40528025003e0482012c4ab003a03e400a81cf002e006c2cf85ef09fa03b419c8c1d08ae02942a28309060a0c7c07d827318460d4c31486030b4215fc39880530fe200c415183d516de03ac5598abd07b2195200fc22b017e0aac04f804702bd007607c8015039e005c00d84fd0b42115c00e80a5095603ec2cf8315183a308c3148053009a007c61f830f02361d9a00fc15902ca0d4c02d870b0bf62d3405c80b10125007600e84ab003613f422b80fb01f200540e780170b42167c2bf80a501c6007c60e8c2306a604841e082ab017e05f402381bf013e029c5a6815f076a02c4393825f0e55007e07c8015039e005c00d84fd08ae029407184cf095603ec2d0859f187e0c3c08d80870ecd007622b80f9002a073c00b801b0bd613f42cd82350aba05bc102820302fa217200dc45700722dfc19c831508ae006c07c8015039e005c01284c9003a378c0c3801e8073115c5bf80f9002a115c60e801b039e005c01284c91bc6061c20e84030a8a0b1c2648c2308ae04b413e81730e2a0152012c1e30066146c2b5821f08e600e200fc01f04fa0d8c047401f8992200c2fb851516ba023a00dc01b004a0c7419c806101f200540e78017027204fc11784570372314c0708171003e05cc59f852f123a009600d8315187e3074611853908ae03e400a81cf002e00945e285ab027e0ef45a6805b0106132400e80530ded020e3968a2705fe059a012cc2301f200540e7801708ae006c18a8339187e020c264801d014a014c25580db0b1a0092041c4ab03c6146c2b5821103c9009602d883c803b0ce4255817302da150406d801d02ae04e42fc401b802a009400d8b3f1846014c448401b81f200540e78017004a1cd422b84ab183a308c00d8bc50b2a16ac1dc83bd00a6016c07280c30a9a104c27484ed0e5a333200dcc23183a03e400a81cf002e009439a8083033e06dc2648c150ad6378c00d80530189020e0128015095618a46118c1d1bc6014c2a284f8804b115c00a8b7f07b603e400a81cf002e04a42648653003a115c0b986c90266020c02d802509d6107420188828267115c1d9412988ae03e400a81cf002e12ac0198629033e03ec0728c1d0a7214fc5bf85b1083a100c2b583d682432afc55a824b158d03ee18e882e81c712ac35c84d5187a2e5418181870c3204d2050c0870fd5005e25580170672028407184fd0b8e03b2071c0a109560c5422b84d9036e0b1a058c9cb142603ec54340a1802e0ce400a84ab014213f42e385fd02fe13bc67984d108e60c0c25640a181f200542558457068e005c18a8c1d187e136429c81b7010e0a3c21280a102360c3c058830c81432aec4f1853d0141029600a8de2802f12ac00b84fd08ae0c542684031831600c46424017802e21e407181b701f200540cf80e5058e0292072cabb13c600240e081430531029600b83190956115c2688087183a0d7c2c180a50a9a13ac2748d910a52158a071c017063212ac22b84d8802f12ac00b8457068d005e07181b708ae005407c84ab010e0c5460e8c2309a21bec20e8403004a04a42ea80170619038e22b84ab062a1362047c4ab02e21cc4411405b80b600fc0d189ca80b706840d389ba80731b64278402593c6175c00dcabb158a278c5668167020a0c8c14a4017844a139a00acd1b184a005c01c813f00c2021400a82010416083402286a1119a07040c881cd058a24f200ac025002e00e409f8061010a0cdc00a80570036111425580e500b61b4c047835108aa126c163405b866e04fc00a8057063212ac0db81f10e8a038c090805a804b) (q (ReplayFast.packedGroup 6 0x30bc4ba808901922fcc078810f03322812016c029003a00b4001804f00da107c029813314a501b6016801d071601b2016c01f0052007447e88f914ba0ffc01681270022107c0458131108d022e18b842c80db0c8c67a891b0d1e00342294053880e014a016c33107fe0e2c693802d0d361284334402d824e0e2c69381030d361a8c58986990cd2192462c812300fe0f84251814f005a334c14d82b4806721d4537401f8052007400f832300da101c045803312a5022e203800301c626ea036c01d003e01b4052808b0182049c094405380a625da052c01d005201b400f8401010e029461782ed1ba902960018401024e0294094c55902621de2052c12714a6107c080877704421d92020cc0d006a0bb436a80a505fa0104171401f80da00a4004801f0b460c4c04088ff0d420d8408b874f0735007e00e802900da04a44ba89bd14ba007c6494129937a021c09c89bd14ba04041ff841f0eca04240944139985e2944202836b0ab21a9c502406d8052007401f813900da050c04581a915b5050e01f8003185e050c4dd414d8a9e0b9a036c139007e26f40d5814d12ea01b400fc01f0c41053601f89bd01fe06ac03586211626049c4228c2f14a104e601f81390646053430989be829b00fc0a1caa3036504e601f8a5d137a0e2c0d583ff006d00ae35f86c5162600aa09bc6a91b550136203804c820b101406d40e7873a044438f8905124e317a06dc331072603d41838d2280d32f6448281f5026d01362b9834480870004594401386620e2c09380130e7100a600e8029009a01a406d804308c6100400189df00060c8c39d82fb0d1e1a5c1c486390c920d842ac81f90392288a021c069009a00740148043062e000c56083fb06861a5c3248287024e04e451140db80d22a4c06d4069803a00a40348c2f05da101c69e409d806a027405180e680d301a426080db81b600a2061c5cf02d22622034c043185e010c5cf8029009a01a44b0876313f501a6014801d0646100403483408087010c014404d803a0fcc01440418e9a030a014c01d005204140208463009a2adc1ab8ad6809b0c5c407844708b230bc18b80610776250c56b80d100220134516813f820e2aac42c4021806a0d341a482cb004104e6699813880830c5c4cc8041156e19e4340887d152604fc56b4041862e1c845728183080a0324020861d10fa04fc56b8d05002235b43e18a2c827f03445dc8010827310b41c44105805227ac00e80eb020a2adc202836b0d4e28b4096c36106260f3a082c9eb185e2664064802310d503ae00e8087025902f617e8d6e8143068c6a44037820a1a7c3e040298052028439f80370111028600e8037011204b201bc029003a00dc617841f080a02840cf81b500220cc40754037805200dc00e405f824e2f4201bc0370e7e04b201bc463083e017c1fc80a1036a01bc0088103106500a6014801d017a022c01b89e912b2060c3c6821712b208f40648748826b0324249413385da22a205ec0bd185e02f4176801d083e101445440bd82660d840998029003a021c05e8a4f13ad02f60d88d0d0e161f8405e87e506fa0dec3a485370fed02f61b885111b920ddc10380bd0aba05844438387100904ce00e841f010e055402fca4f156100a60998c7300be00745498135005205345584029826a0ca401486790d0a18d42e04135903a262a099c05f003a04cc175845105aa029c5cf803712b227b44f2832f09420e2c042870d05222fc2099c05f003a022c549812d883e10143f541298262049c3bb405f91ce017a070c03505e2123c244861f19d100de1988196803b007401b8a7501c204a40968415068a1a3c0a489d516fe067c195412d862e29a4027866d0d1e1cf40a4849f0a2504a64bc8269138103860018a55185e000c52a82ed01c104862b180fb96d615ba07cc2d90e7503b608f8d2281d70adc25281c1031e2e6c0058daf0cad039e583891281c70bb40734037803a00dc0718afb01d61d8c4d140eb803a038c0018ac905da1054073c8a9185e107a072c327032d030e5a582d4814f0bac23483371016199a01bc01d006e030c0538a6901ca25e40448c9f1bae2822072c00314aa0bbc070c04f1a79030e01b80c301c2038c26086d515fa07141778d05031a0a5c1ad82b7111a197c44f40e39ad20072070c01d000635a456440c3803a036c00e80c305de107c20a88a881b70224060c41f0181030e0018abd0e662b22050c1a5110100de00e803714ea270405080a780062e7c52a40a18a3229a201bc01d006e27e405080a715dd02fe17788ea814f000c5cf8ac8814b33a436a8031806235ba050c32700062b2420781011a26008c47689a2812706c41e34037803a024c0438003006e2e2c05082eb0fb900de1898b8b014a0bac33d8c03006e321c16840a58006276c134898c81432b2c4ed898d0362354a049c01d0087107c20a80a0805706c425081c506660e140738b2909ca1b74412822709c605d4232802b053a07fa00ec01d0cde010a047cb9f1525010e00e8adf00862b4c52f88e7132a044c14b858b056e040c18b845105ae0d4c20680c9172d010e02180a715c1010e56f8a5f13ce0074049893b126e11a419b82d305d60a9409a401d811e010c570801d1a0a297c14b81c3032a1f0c515401d94be2b8404381c50039010e0478a5f0086341456f8297056e) (ReplayFast.packedGroup 6 0x72c35d84351b3a340c092845d001600346ee819d045a0e3200cc0990032026c0208af9003629b457780870d260174589871b0039026e04c8019008204fc207800705da006c1a080870d1e018468c805d0e7a0d4c00e8cb50ba6108402a809b060a027c07885cf016e04c431b8846813f136c419810d1471026e1768d19117200d438182e30852027a00cc041000e021406c801915f227cc41f8a6c8033010406c809b0032210c53f4019800e036404d832505da0cd438180c30032091c0cf85e911e9030e192800708a206342bb80c3033e091a04dc09b01b3001c04280870105026e0038085082a0cd4381845b008227f44e28325013502666128006808302641938041096a013c1a0868f0e7a052400d808700ba007406c85d314de29a421085bb024e211c2e888b281b312d402e801d000e0bb468c835301b2131453b401b8036001a06cc4b5000e0bb445c805d086236dc00e40998082026453780d9000e0bb401a83350e06021425a8c5d010e2f8c3a681011b460b54051876681b3001c04280990082271a061c2ed1bb20b5204cc3250942001c19a870308b610546958be50d29010604c84b5000e030c043801b8082140c00d85d30039030e04c8327096a001c17688b90862017400e84191a49017600382ed1a3222e401a8503021e120c02e8b4b1b71027e5a5805c813735ac6954099800e02141768035066a1c0c25a81a5010e30345f1874d1b460b5404c870b16021e62042c2ed006a0cd4381806111723464214805d01461f240b085ce80eb028c1684007800e35a404280750286000c48e801500ea02144c88b2b000e037c4ab4085810a13040614085810a01d406c89a501860c5c4cf809f13460d0c34688d7008a044c1c480fd12de1ba41ae83650bb2026a04fc08500ea030c18b806111ae011406c809f1349036604280750186267c0038aa702261ff41c440c3810a01d44b080f9000d021648e80c3002a01d40228007010a0c9c1b38bcf08ae036408588bd12ba180420089550ffa0d12085c0df000d02160038085002a0cd41cb81d1183a2e7c06c81c50df21eac62185071946106c28f40c3923a01d400a80071a36036419280c301be256a061c015000e036419281d108ae021465f80c30d2a257c20486c5038a2f843d587a508b6141c30280d281b3001c07c896281a71e9c3d6847b0f51030e41f800680eb051c0034033873a042c38b40278c5a18e43278ddf01b1002625280c2800f009c003806100ea25dc18988c50d420c9c0018973179e341443c8721007e25ec0d484a5067e1a3c0a484bb097215fc2c2843113120d64004833702410026004897d03a2140c0e5801d0f5621bc0378a14800f009c4a988c500ea25dc3508327000625cc003801512f60cfc347814902b2018c0194007804e254c03a8977000e30ac4bd4007804e001a019cbcf094a0c4c5bf8431088e12e41cc81a918fe02bc01f402781a613040698075004e00cc0a6891b14d105360018a5312060c5c03086a1013d034e0a680d3002a056c13489c482b70c9c2b38327067e1a345898b59023a31846b9414d80ea26fc1938033002a159c536403380ea00ca0a1c003131d01f6363807c813f096c04f413f864a3682069c07504d2009c19380d310ea0cfc3468b1300f60474630886281f715440a640d390ea27d203ac14300ea03ec193831701a600544bd878f0c7503ee0a1807512a6005428c897a80eb050c07d897d027e259c1c8807502ca25ea03ac967064a01d40ad803e827f25f4192863d033e06e44bd885702e103ee0a18953027e25f2069c28712cd030e07b83910352034a04fc155013727345f3836501f632ca04bc15f0136025c04f80c282bf057c0b18788828705ac0a1808902da00540b98737033e0c5c1938d4702e105ce1438a0c82e3172401f416d8786050a0b5c14301120c5c143807310ea283a0a1c1430c9605ac00a89c5004e246c4e083a3064e10e408e8cff0f1e00fa0b5cc9f134d050e3258143138d05a61d1833910a5053e589814e82cf2ebc31c8d79181505660d58baf01ae178c035414f824e05640a74165881234ac4e8868d001a09920adc6770cd905662428cf682ab0d7439740d381a61432053c2eb117210fc68c831700c2199c053825b0071054e1d18852829f0e2c33440d3848a034a0a1c4c3166104fe0e582f48037038400d41399b120714360865b173504ce0d681af13d504a614f82a31821039600180e51581048e00189d8806f06ac01b40bd85da00d43818db902a602f2087c48709161c0c17e880e806f1bcc17c803681d724541c481b11395038e0d288f50ee9038628480150a0d00ae313802b0c41028635f80a0814b0604050406d93560394511406981c22d12029c0031585010e0e28333094e068c12086cd0c5a010a00fc1c51b61007600e8029003e298c034806d00a61302036ca63080e0c8c536838b062e01b44bd8c970d1e1a5c39e86490d222834216803f02060fdc1d8406d94da0c5c531840700c22434350806d14ae00d41768d6f101e0d4c2a1842b014a283407b86db01831a6c65a40a580c204fa036c00314c501a600e8029003e03ac034897b071e298a034ca6300a7000c6178a56805b042c034401f803e00a400e802d00a613046178003024e341401f87c3022a04c450180f51029014e2028a4f14a2)))) (q (q (ReplayFast.packedGroup 6 0xea021c0430041050e010810b09ee0e12099c1cb0bc902fe093809a811f074428187aa80ff2034027402d809e261403d40198032037a013c39d0059006600c808f003a0714043801908f2137401e818d017e015c36e862d0c5e0524327867f07a211840e88783004e09640fc86df0f3a04940c28ce2804f129c0e283330022009c65381e68063047408f871f0241009e00881210286047c122802700fd006600c84dd0626021c00e837300ae00c40918bf10192156a018c031101d000e0018132829b000c188414780061c020a1c0030c4504fe00188ca8277000c57341378006250a008c003002104ae00189ec824b000c4f5412380062562090c0031359043e00189ee821b000c4a3410b8006266207ec003156d03ee0018ade81f3000c57440f18006298a075c00314c903a60018a5c81cb000c47f40df8006279206dc00315ad0366001893081af000c56a40cd80062b4a061c00313cd030600189948177000c57040af8006266a056c00315b102a60018aea8143000c52f409f800628b204ec003145d026e0018a2a8133000c5144097800625aa049c003143d01ee0018a0480db000c53040678006265a030c003127d01760018ab880b7000c55940578006275a029c0031561013e0018a50809b000c495404980062aea022c003132500e6001899c8043000c4ba401f8006233a00ec0031379006600189e8801b000c472400b818e0102003c035066a015c0308107195e02441d18905025604da001c0070006002c022801b010e10545f18181001a0064193834101421a5200dc3370e0611ac01a82ed16761b5403083171172346401c802104b62d2c10980e8801b006c0058003000e0cdc381846b006a0bb407d8b3b0daa00341938045002a325c143868d1902007403083171172346422c80390042096c2ec8a38803b006c003800305da002c19b8327192e1a3464082870756105400c870308d600d407d8b3b001a011400a808718ba26d44fc8be30176018c6ba87db0fba0b6c0488129084a17fc1c48b010092038c056401b882a00640058003000e0cdc381846b006a0bb407d8b3b0daa003402280150036018418b88b91a32044c22c803900420e242b1825b0bb22bbc51a812701b5006e001800d000e002c00a8c2f13e500660038003006a0bb4005800d002a020400c89c5010e31745f18c2f14da04043af8b0b0146057416a4019800e003400580150102000c19b870308d600d417680fb16761b5402283171172346422c803906a600842b1825b0bb229b40278a75141a32040604003882a00340058015000600644ef82e514ad006618b800d00160054001801f158200642168287144500660058015001a0e24001801f1582295c20a8003064e325c143869714461924699811d024e32bc564400d800e0034032808700362f8c0c08327082a00640d8827b0682000434786950d1a2ebc35f8b1300d6077c09d807a8033001c006801b006a0bb40058c2f008a03ec19b870308d60c9c00c82db0f022efa00dc00d0016005400d801d0126039200ec01b001a000c193851714a5006e20a801b001a019400183270016005400e83410d1e2ebc66f855900d9007600d800d00060c9c19f868f0ab2035c501401b882a003419383410d1e2ebc0d9801a803306ac23a803e801b002c0068007066e1c0c235803505da03ec02284150032044c61782db0d6e0b7414389a68033002c0068007066e1c0c235803505da2cec022804d082a0034003808717c630bc0c0801905ba002c0038c2f05da005401f858b0fbe00743ed85ff0fb9006620a89bf139e0adc0d78704801b0034089841500060b744dd400d864e003419f868f02921cf420a8327003600643a580528033105416e8003000e118c529400d80060c9c0058015001a0064091405387ce00fa026c061062e22e468c803904b602741a78b4b012e02a2020c11f1b4900762d984251155006600580151396277c25281a902f61cea005c00b1856006400e800314b235a4568401d80060074615800a803b001c0058019003a295c39d84630d1e09044ef401d8016007400fc463000d00760058bcf0032001c022801d003e2dfc1b0844709c2067c07581b1022e02bc0fc80cd11c207d46978066803f26ec20a81ab12a1007627b800a8033001c617800a801b26ec4e5874b13bd002e00c800b00a6002c006801900062a1c40b8a52801b002c00c80530032002c0068003125a011a006c0190016000c529800d01ca2762006c003062e10b4510811f003d002e00c800d0016103c1938003151a040c52c8287192e28943478697175e19246ab8b6913c204740938caf1595002e006800b0032000c4978046801b002c00c800d064a000c00e806500b6091a00ec325192e00340038a9507b6000c4dd87fd139500361928003192e1a3458981d3001a198c0008b2911ee011a006c003154e0a1c34689ab1626053c4ed83a3155e1aea005c40f0032000c0058a5905ba2b42005c003081e0064192800b14ae0d1402687710d1e1a345648a23175e2c4c4128b29023a00046058caf13bd002e00c800b081e34ac34781490e7a127c18b8003003610b4006401b85ba00fa006c2dd0571002e0438019001a0edc005400d89be001a005c287064a103c1a0868d16261a54362868f0c9e052400188df11ba277c4ee84a10676) (q (ReplayFast.packedGroup 6 0x11ac01d401d8eca00d420f401b8032002400e80250022051c00f801b005a1034017809f01fa047c1c880ed065a0c1a017c0b3002100b615b809900a6047c25e862f0c6219fc43e8d230702052a00fc14700220024043811b0006007c3a8811f0132027c0588120804b044c00e80190012021c012840d005a049404f80430aea031c60680fc805b002400e8019010e0094043840d005a01b40008031034a012c166832d005e1b3c02081208097103402b8093023e0e4402180398abe0184146403587a61d643b284250ba6171c3b680350eba0af415981ed0be2170a01ac60b0ecd00c619c8703006a2f8c60682ed02aa153c235806905c600c403a809501460c0c58382d4806307e41e982590de21d643b2876901de10941f1847d0ba6164c3b6865d0ed614cc2de402581be036c04c81b10f0a337c029862717c61afc052401d8032002400e83170036041c03b803100221ba40b482b7083e009405a83a7168e00e4081882b106a2e742c58813024e03ea01cc053149e0332018c08b003b0024043803100220adc0018039081a040c02581251ab6189443e8151018e303400e404b8022000c15b80870093162c0de87930f2e1edc3cd4039801200c400880030032037c06d80ff00d6189c35f81c1173500c608483bf007204dc0184039801204241df8c5f0062032c2a7800d017a1b3c02640318122018c16d81f918be111c0ab86eb02dd00ae03e810a802f037c06d8017008900861b4869d01d9007e008814705820adc3ae4019803e2a4c1d5801f0012022439f803100560d845cf80390b06008415f8019024a027c08f81c10346338200cc0e100321fdc3f081b10aa60e1c249806680731cfc20d804e80570024044802b080a030407d8017018500c61198a92804f049404f80230215008607c8039002e043a00fc0090ce60d840138339072e007c10d80310e7e13340258051004100c619c8313003e2e2c6178361010e01cc2c18049057e00c402d8117058e01e60de80e30f25016e0708087072e07d41e4805b025e0fac15180c480630afc08f8031013e06c403c405b81c21de2024c0f900921b3c0874027985e0d841d5802708c60024043802b080a030c07d809b00b606c43c240798922024a039c08708361984027c67107960044160800316cd00ae098802b001200043bb84230ba600a401fc5d3005604c43bb86050bfe182c2fa877b0efa1dcc3bf8525056e0acc3734033827a356a012c405081a033200ecc2101f90066070814d0fed005e0d88134801300040758009003a005c1d58018802f0074004801701020c6c66084b1072e0ce407286a1022a27542248b7b08360f946c28281004a03542cc402580f600fc6c982bb1b15005e00e80a10036005a00ec033003900861b081171a0e374c2b481fb1299007e189801e801303a40198001003a03ac00480a10042006c1ab804e80430224010857917e50026019801d062e03c400080eb081a0ce401280d1001201ea020c4a5016d00260048010804703cc064802316c20102032c02317490186063808d06a602aa023cb6300d5002e000800b013900ce078803300ca021c023807b00c203a4617804f03561e12030c40d0aea010c02780c71819011e0328087010200040758091008e013c52780a1074606ac030812d01d1018608083ab0672356c5b68621023a19f43688d0b18d21092023c2ed006a2f8c58087948087047c0b386410081002e08f8001081a15d40b3805d0c82002c489403381e200840648496803f15640194005881a041c40c81d3063a0044081881f083e32bc1f48004802f293c027400583a6054a000c0170002007c0e281d300220adc01e81d3000a11c40398097093a103403c401f8002005c26e8087000a007c0218a95010630ac06b880d00a5010e6158044803f021c0e2800509ba007c54a808308ae30741ae81d10086011c2a7854b01a60182021c3ab081a1e942128011056e040c3d087570e46182405183750f5a1d041c187a2803f010c0914017803e00040e280050666137418b80d100220adc00b807308c6036c2d681af1abe014c0938085019901ce044873f0089005e18b80d10022071400284dd081a01cc081807f11ce041c281801680ff071415b81390a8e027a039c10b011204e46a38010803f0004002801f010e071426e84df011d01b607b8101024100b620f81310eee00ae08f80be803f042c091813f003e06c401581431ab60112000c02d00020014010803d952a30941ed402d800200b4002802108c603a2016c0f109420c5c0028021066613741d5840d01a2239c008850300da040c2c5803d005a01ec6b78353029100f618b80d1020e024441d823b01710006000800509ba00840438a95010601fc0364001803a0004078401981121cfc0744005826600f4044800507561cfc00c4005819200f404484dd000a2cfc60e8019003a00340e281d10e82011c051801102061d5a002c03d011201cc5f8862d0c5e193c1148c07000a053c39b819f1645053e5f8862d0c9e071463d812480e7032401e8089066603a400e85ed062e01cc03d413381920ccc099407d8192103441840018666072c35681ab000a000403e403b80c600ec0df414981ee047c1b78cb4816f2f6c3168c98816b041c05a40078b1e001a00dc58f003501a61768068816b018c05b403b816a) (ReplayFast.packedGroup 4 0x3600180090002001c006850501520afc02c40078002000c0568007013a044c000800302761034004812b010e06c43c28043004601740638c0d015d001e0008003027602b4004800f002602ec1d18cff1bc2047412186ed122202bc003805c801f0004001813b081a002409581b10066040400780ba801b168c00d800d0636046450a400d8006000400c809d0276002409581b119be189c0068620803700641d585d30002000c00480bb0052101401f8d05010d00662d1811101ce0c4c50a4017823e0412007c09102120f7c08e8dbb008d0036308800f18f1000e00480190036022400680110006375c39b8147033e005c206801d0c8218e4327801f01ba027a00fc73d0b16076c13b401d881a2ee40768096802f0adc06c8045013200b4064811f014e052c06b86470306290a001c009001a004415b801b0032005c001802b0249000e00680090036022400882b70006006400b840d0091005e00880df008a03fc032400d80360224038801b0032002400b840d001a009c00680090032006c00b806d081a006c00c8009034a007408f8391003e00e4023401f823e069409180c9094a07045c4401d812e04d4090400d8012006400d8017081a000408483bf049a096404481f9155a317c1b2835d019e0074080800d17ce0b6c5b58157085e))) (q (ReplayFast.packedGroup 3 0x54001c0030012000409d800d001e02b4003840d0022017c05d80130032024409481070471004e09d8011081a00dc095400f801a0ac4000800302760024007809d023e303a007c00d05620004001813b00121c7c08e8c0e801b0004001813b0012003400882b7035e004c056840d0206017c2c580bb001e1c3c00b80198042027200bc3a3020e0bda009c001000604ec004800d002206bc15b800f0026141405484170b0a01543e8887b114e01bc1de882d01ea0f9404e4013801e0c6c004800d00220adc00080030026027408f80f5002e02ec20d811510220f3412a8d8a80271f0c007c009001a004415b808700f1) (q (ReplayFast.packedGroup 2 0x203c19a84291a710026064840d0289001600480070006000440c80ad01d607440e080048013001c004800d000204ac05781ef015900260018007001a0044000810d028204ac05680090202017461080ea802300340018007001f000409580bb015a0d5c3df805d06a61a22006cc2b0005002618a8300800f) (ReplayFast.packedGroup 1 0xd0006001c0028001013a02b400480ae8007000c01e800d0006001c00283150002027409580ad001e002c2ba805d05da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20052 : (runProg 6 (evenMask 217) (s20052,get4 s20052 0) p20052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h7 h8 h16 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h88 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s20052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4903 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1378 91),(R Z7332 u88 88),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u44 Z2440 44),Z3305⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),(R Z5490 u56 56),(R (R (R Z400 u71 71) u80 80) u88 88),(R (R (R Z400 u71 71) u80 80) u88 88)⟩,⟨Z1541,(R Z7686 u88 88),Z1541,Z1541⟩,Z2662,Z3647⟩,⟨⟨(R u16 Z686 16),(R Z6470 u88 88),(R u16 Z686 16),(R u16 Z686 16)⟩,(R u101 Z1892 101),Z2896,(R (R Z4010 u8 8) u36 36)⟩,⟨⟨Z989,(R Z6831 u104 104),Z989,Z989⟩,(R u44 Z2230 44),Z3166,(R Z4784 u8 8)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z5111 u56 56),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u27 Z1396 27),Z7364,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R Z2485 u80 80) u104 104),Z3372⟩,⟨⟨(R u74 Z497 74),(R Z5734 u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1584 91),Z7721,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2703 37),Z3747⟩,⟨⟨(R u16 Z728 16),Z6529,(R u16 Z728 16),(R u16 Z728 16)⟩,(R u37 Z1959 37),(R u121 Z2944 121),Z4250⟩,⟨⟨(R u21 Z1097 21),Z6872,(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u101 Z2316 101),Z3199,(R Z4815 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5215,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1430 91),(R Z7634 u88 88),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u82 Z2571 82),Z3470⟩,⟨⟨(R u91 Z557 91),Z5968,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1628,Z7784,Z1628,Z1628⟩,Z2784,Z3817⟩,⟨⟨(R u16 Z784 16),(R Z6618 u104 104),(R u16 Z784 16),(R u16 Z784 16)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u121 Z2979 121),(R Z4737 u8 8)⟩,⟨⟨(R u21 (R u7 Z1151 7) 21),(R Z6977 u88 88),(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,Z2369,Z3234,(R Z4836 u8 8)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5366,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1504,(R (R Z7663 u88 88) u104 104),Z1504,Z1504⟩,Z2613,Z3566⟩,⟨⟨Z647,Z6068,Z647,Z647⟩,⟨(R Z1812 u97 97),(R Z7810 u104 104),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2824,Z3879⟩,⟨⟨(R u82 Z916 82),Z6728,(R u82 Z916 82),(R u82 Z916 82)⟩,(R u98 (R u74 Z2161 74) 98),Z3105,(R Z4759 u8 8)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z7007,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2406,Z3276,(R (R Z4872 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4981 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1382 91),(R Z7338 u88 88),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u44 Z2446 44),Z3309⟩,⟨⟨(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104),(R Z5504 u56 56),(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104),(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104)⟩,⟨Z1545,Z7700,Z1545,Z1545⟩,Z2682,Z3663⟩,⟨⟨(R u74 Z703 74),(R Z6480 u88 88),(R u74 Z703 74),(R u74 Z703 74)⟩,(R u101 Z1897 101),(R (R Z2911 u88 88) u104 104),(R Z4026 u8 8)⟩,⟨⟨(R u82 Z1019 82),Z6838,(R u82 Z1019 82),(R u82 Z1019 82)⟩,Z2276,Z3175,(R Z4788 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5131,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1400 27),(R Z7371 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u121 Z2516 121),Z3380⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R (R Z5770 u36 36) u56 56),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1592 91),Z7727,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 (R u21 Z2720 21) 37),Z3753⟩,⟨⟨(R u7 Z739 7),(R Z6570 u104 104),(R u7 Z739 7),(R u7 Z739 7)⟩,(R u37 Z1969 37),(R u57 Z2949 57),Z4526⟩,⟨⟨(R u21 Z1104 21),Z6921,(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2325,Z3203,(R Z4821 u8 8)⟩⟩,⟨⟨⟨Z175,Z5313,Z175,Z175⟩,⟨Z1470,(R Z7639 u88 88),Z1470,Z1470⟩,Z2578,Z3475⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z5994,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R (R Z1657 u80 80) u88 88),Z7788,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2794,Z3833⟩,⟨⟨(R u16 Z796 16),(R Z6626 u104 104),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u121 Z2093 121),(R u57 (R u27 Z3014 27) 57),(R (R Z4747 u8 8) u56 56)⟩,⟨⟨(R u21 (R u7 Z1162 7) 21),(R Z6981 u88 88),(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,Z2377,Z3251,(R (R Z4845 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5404 u56 56),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1511,(R Z7673 u88 88),Z1511,Z1511⟩,Z2626,Z3577⟩,⟨⟨Z666,Z6098,Z666,Z666⟩,⟨(R Z1817 u97 97),(R Z7816 u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2837,Z3883⟩,⟨⟨(R u82 Z927 82),Z6768,(R u82 Z927 82),(R u82 Z927 82)⟩,(R u44 Z2172 44),(R u57 Z3118 57),(R Z4765 u8 8)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z7012 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2417,(R Z3288 u56 56),(R Z4883 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5062,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1387 91),(R Z7342 u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u16 Z2451 16),Z3326⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5598 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1553,(R Z7706 u104 104),Z1553,Z1553⟩,Z2690,Z3691⟩,⟨⟨Z707,(R Z6489 u88 88),Z707,Z707⟩,(R u101 (R Z1904 u97 97) 101),(R u121 Z2933 121),(R Z4042 u8 8)⟩,⟨⟨(R Z1040 u88 88),Z6854,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u37 Z2285 37),Z3186,(R Z4799 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5150 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1421 91),Z7383,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2541,Z3386⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z5847 u56 56),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1606,(R Z7770 u104 104),Z1606,Z1606⟩,(R u101 Z2738 101),Z3775⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z6606 u104 104),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,(R u37 (R u7 Z1973 7) 37),(R u57 Z2955 57),Z4550⟩,⟨⟨Z1111,Z6927,Z1111,Z1111⟩,(R Z2351 u38 38),Z3207,(R Z4825 u8 8)⟩⟩,⟨⟨⟨Z185,Z5334,Z185,Z185⟩,⟨(R Z1494 u85 85),(R (R Z7652 u88 88) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u98 (R u82 Z2583 82) 98),Z3524⟩,⟨⟨Z618,(R Z6000 u104 104),Z618,Z618⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z7794,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,Z2800,Z3854⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z6706,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,(R Z2112 u97 97),(R u121 (R u91 Z3041 91) 121),(R Z4751 u8 8)⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z6987,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,Z2381,Z3262,(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z5433 u36 36),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1518,(R Z7677 u88 88),Z1518,Z1518⟩,Z2642,Z3613⟩,⟨⟨Z671,(R Z6450 u88 88),Z671,Z671⟩,⟨(R u98 Z1860 98),Z7835,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2854,(R Z3978 u8 8)⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z6818 u88 88),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,(R Z2217 u108 108),(R u121 Z3138 121),(R Z4770 u8 8)⟩,⟨⟨(R (R Z1332 u10 10) u18 18),Z7022,(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,Z2430,Z3295,(R Z4888 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5077,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1391 91),Z7348,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u16 Z2455 16),Z3352⟩,⟨⟨(R u74 Z489 74),Z5656,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1566 27),(R Z7710 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2695,Z3739⟩,⟨⟨Z717,(R Z6502 u104 104),Z717,Z717⟩,(R u101 Z1939 101),(R u121 Z2938 121),Z4210⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z6860 u104 104),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u101 Z2307 101),Z3194,(R (R Z4809 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5187 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1426 91),Z7389,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R Z2565 u18 18) u34 34),Z3443⟩,⟨⟨(R u91 Z546 91),(R Z5863 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1621,(R Z7774 u104 104),Z1621,Z1621⟩,(R (R Z2776 u38 38) u56 56),Z3789⟩,⟨⟨(R u16 Z778 16),(R Z6611 u104 104),(R u16 Z778 16),(R u16 Z778 16)⟩,(R u101 Z1998 101),(R u121 Z2975 121),Z4666⟩,⟨⟨(R u82 Z1140 82),(R Z6971 u88 88),(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2361,Z3211,(R Z4830 u8 8)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5345,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1500,(R Z7658 u88 88),Z1500,Z1500⟩,(R u98 (R u82 Z2587 82) 98),Z3550⟩,⟨⟨(R Z639 u5 5),(R Z6054 u88 88),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1765,(R Z7806 u104 104),Z1765,Z1765⟩,Z2804,Z3868⟩,⟨⟨(R u82 Z910 82),(R Z6723 u104 104),(R u82 Z910 82),(R u82 Z910 82)⟩,(R u98 Z2148 98),Z3100,(R Z4755 u8 8)⟩,⟨⟨Z1212,Z7003,Z1212,Z1212⟩,Z2392,Z3268,(R (R Z4859 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z5457,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1534,(R Z7681 u88 88),Z1534,Z1534⟩,Z2647,Z3619⟩,⟨⟨Z679,(R (R Z6461 u88 88) u104 104),Z679,Z679⟩,⟨(R u37 Z1885 37),Z7840,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2858,(R Z3994 u8 8)⟩,⟨⟨(R u91 Z967 91),(R Z6824 u88 88),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u44 Z2224 44),(R u121 Z3149 121),(R (R Z4780 u8 8) u56 56)⟩,⟨⟨(R u82 (R u74 Z1350 74) 82),Z7028,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,(R u44 Z2436 44),Z3301,(R (R Z4899 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4910,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1379 91),(R Z7334 u88 88),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u44 Z2441 44),Z3306⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z5491,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨Z1542,(R Z7687 u88 88),Z1542,Z1542⟩,Z2674,Z3649⟩,⟨⟨(R u16 Z687 16),(R Z6472 u88 88),(R u16 Z687 16),(R u16 Z687 16)⟩,(R u101 Z1893 101),(R (R Z2908 u88 88) u104 104),(R Z4014 u8 8)⟩,⟨⟨Z1008,Z6833,Z1008,Z1008⟩,(R u44 Z2233 44),Z3172,(R Z4785 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5117 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z1397 27),Z7367,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R (R Z2486 u80 80) u104 104) u108 108),Z3373⟩,⟨⟨(R u74 Z498 74),Z5735,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1585 91),Z7722,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 Z2708 37),Z3749⟩,⟨⟨(R u16 (R u7 Z729 7) 16),Z6530,(R u16 (R u7 Z729 7) 16),(R u16 (R u7 Z729 7) 16)⟩,(R u37 Z1960 37),(R u121 Z2945 121),Z4314⟩,⟨⟨(R u21 Z1098 21),Z6875,(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u101 Z2317 101),Z3200,(R Z4818 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5237 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1447,(R (R Z7635 u88 88) u104 104),Z1447,Z1447⟩,(R u98 Z2573 98),Z3471⟩,⟨⟨(R u91 Z558 91),(R Z5982 u88 88),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1653 u80 80) u88 88),Z7785,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2790,Z3823⟩,⟨⟨(R u16 Z787 16),(R Z6620 u104 104),(R u16 Z787 16),(R u16 Z787 16)⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),(R u121 Z2980 121),(R Z4738 u8 8)⟩,⟨⟨(R u21 Z1152 21),(R Z6978 u88 88),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2371,Z3236,(R Z4837 u8 8)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5370,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1505,(R (R Z7664 u88 88) u104 104),Z1505,Z1505⟩,Z2616,Z3568⟩,⟨⟨Z648,(R Z6070 u104 104),Z648,Z648⟩,⟨(R Z1813 u97 97),(R Z7811 u104 104),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R Z2829 u56 56),Z3880⟩,⟨⟨(R u82 Z918 82),Z6729,(R u82 Z918 82),(R u82 Z918 82)⟩,(R u74 Z2162 74),(R u57 Z3106 57),(R Z4760 u8 8)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z7008,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2414,Z3277,(R Z4876 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4991,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1383 91),(R Z7339 u88 88),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u44 Z2447 44),Z3310⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5538 u56 56),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1546,Z7702,Z1546,Z1546⟩,Z2686,Z3670⟩,⟨⟨(R u74 Z704 74),(R Z6482 u88 88),(R u74 Z704 74),(R u74 Z704 74)⟩,(R u101 Z1901 101),(R u57 Z2916 57),(R (R Z4034 u8 8) u56 56)⟩,⟨⟨(R u82 Z1029 82),(R Z6848 u104 104),(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u37 Z2278 37),Z3178,(R Z4792 u8 8)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5141,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z1401 27),(R Z7372 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2523 121),Z3382⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z5772 u36 36),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1596 91),Z7729,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2729 101),Z3756⟩,⟨⟨Z763,(R Z6572 u104 104),Z763,Z763⟩,(R u37 Z1970 37),(R u57 Z2950 57),(R Z4538 u56 56)⟩,⟨⟨(R u21 Z1105 21),Z6923,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2329,Z3204,(R (R Z4822 u8 8) u56 56)⟩⟩,⟨⟨⟨Z176,Z5314,Z176,Z176⟩,⟨Z1477,(R Z7640 u88 88),Z1477,Z1477⟩,(R u98 Z2579 98),Z3512⟩,⟨⟨(R u74 Z593 74),(R Z5997 u104 104),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R Z1658 u80 80) u88 88),Z7789,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2795,Z3839⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z6660,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,(R u121 Z2096 121),(R u121 (R u91 Z3029 91) 121),(R Z4748 u8 8)⟩,⟨⟨(R u21 (R u7 Z1164 7) 21),Z6983,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,Z2378,Z3252,(R Z4847 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5408 u56 56),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1512,(R Z7674 u88 88),Z1512,Z1512⟩,Z2632,Z3589⟩,⟨⟨Z668,(R Z6246 u88 88),Z668,Z668⟩,⟨(R u98 Z1847 98),(R Z7817 u104 104),(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2840,Z3886⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R Z6771 u104 104),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,(R u44 Z2175 44),(R u121 Z3132 121),(R Z4766 u8 8)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z7013 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2418,Z3291,(R (R Z4885 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5066,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z1388 91),Z7344,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u44 Z2452 44),Z3339⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5601,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1554 27),(R Z7707 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2691,Z3692⟩,⟨⟨(R u74 Z714 74),(R Z6490 u88 88),(R u74 Z714 74),(R u74 Z714 74)⟩,(R u101 (R u98 Z1936 98) 101),(R u121 Z2934 121),(R Z4046 u8 8)⟩,⟨⟨(R u21 Z1044 21),(R Z6857 u104 104),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z2291 37),Z3188,(R Z4802 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5174 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1423 91),Z7384,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2542,Z3388⟩,⟨⟨(R u27 Z522 27),(R Z5849 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u16 Z1614 16),(R Z7771 u104 104),(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u101 Z2740 101),Z3776⟩,⟨⟨(R Z773 u80 80),(R Z6608 u104 104),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u37 (R u7 Z1974 7) 37),(R u57 Z2956 57),(R Z4582 u36 36)⟩,⟨⟨Z1115,Z6928,Z1115,Z1115⟩,(R Z2353 u38 38),Z3208,(R Z4826 u8 8)⟩⟩,⟨⟨⟨Z186,Z5335,Z186,Z186⟩,⟨(R Z1495 u85 85),(R Z7654 u88 88),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u98 Z2584 98),Z3525⟩,⟨⟨Z621,Z6008,Z621,Z621⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R Z7803 u104 104),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,Z2801,Z3859⟩,⟨⟨Z830,(R Z6719 u88 88),Z830,Z830⟩,Z2117,(R u44 Z3069 44),(R Z4752 u8 8)⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z6989,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,Z2382,Z3264,(R Z4856 u8 8)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5436,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1530,(R Z7678 u88 88),Z1530,Z1530⟩,Z2644,Z3614⟩,⟨⟨(R u16 Z673 16),(R Z6452 u88 88),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R (R Z1869 u104 104) u108 108),Z7836,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2855,(R Z3982 u8 8)⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z6820 u88 88),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,(R Z2219 u108 108),(R u121 Z3142 121),(R Z4773 u8 8)⟩,⟨⟨(R u82 Z1344 82),Z7024,(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2432,Z3296,(R (R Z4890 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5084 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1392 91),Z7350,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2464,Z3353⟩,⟨⟨(R u74 Z491 74),(R Z5689 u56 56),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1571 27),(R Z7711 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2696,Z3742⟩,⟨⟨(R Z721 u80 80),(R Z6504 u104 104),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u101 Z1940 101),(R u121 Z2939 121),Z4226⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z6861 u104 104),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u101 Z2310 101),Z3195,(R Z4811 u8 8)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z5188 u56 56),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u91 Z1427 91),Z7392,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2567 u18 18) u34 34),Z3446⟩,⟨⟨(R u91 Z548 91),Z5954,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u16 Z1622 16),(R Z7775 u104 104),(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R (R Z2777 u38 38) u56 56),Z3810⟩,⟨⟨(R u16 Z780 16),(R Z6612 u104 104),(R u16 Z780 16),(R u16 Z780 16)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),(R u121 Z2976 121),Z4670⟩,⟨⟨Z1141,(R Z6973 u88 88),Z1141,Z1141⟩,Z2366,Z3219,(R Z4831 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5352,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1501,(R Z7659 u88 88),Z1501,Z1501⟩,Z2594,Z3551⟩,⟨⟨(R Z640 u5 5),Z6058,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1787 u36 36),(R Z7807 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2805,Z3874⟩,⟨⟨(R u82 Z911 82),Z6725,(R u82 Z911 82),(R u82 Z911 82)⟩,(R u74 Z2150 74),(R Z3101 u108 108),(R Z4756 u8 8)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z7004,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2395,Z3270,(R (R Z4861 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z5460 u56 56),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1536,(R Z7682 u88 88),Z1536,Z1536⟩,Z2649,Z3620⟩,⟨⟨Z680,(R (R Z6462 u88 88) u104 104),Z680,Z680⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7843,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2886,(R Z3998 u8 8)⟩,⟨⟨(R u91 Z971 91),(R Z6826 u88 88),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2226 44),(R u121 Z3150 121),(R Z4781 u8 8)⟩,⟨⟨(R u74 Z1352 74),Z7031,(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2437,Z3302,(R (R Z4900 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4962 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1380 91),(R (R Z7335 u88 88) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 (R u16 Z2442 16) 44),Z3307⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),Z5493,(R (R (R Z402 u71 71) u88 88) u104 104),(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨Z1543,(R Z7697 u104 104),Z1543,Z1543⟩,Z2677,Z3651⟩,⟨⟨Z691,(R Z6474 u88 88),Z691,Z691⟩,(R u101 Z1895 101),(R (R Z2909 u88 88) u104 104),(R Z4018 u8 8)⟩,⟨⟨(R Z1013 u18 18),Z6834,(R Z1013 u18 18),(R Z1013 u18 18)⟩,(R u44 Z2235 44),Z3173,(R Z4786 u8 8)⟩⟩,⟨⟨⟨Z88,Z5120,Z88,Z88⟩,⟨(R u27 Z1398 27),Z7368,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R (R Z2487 u80 80) u104 104) u108 108),Z3376⟩,⟨⟨(R u74 Z501 74),Z5736,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1586 91),Z7724,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3750⟩,⟨⟨(R u16 (R u7 Z732 7) 16),Z6531,(R u16 (R u7 Z732 7) 16),(R u16 (R u7 Z732 7) 16)⟩,(R u37 Z1961 37),(R u57 Z2947 57),Z4374⟩,⟨⟨(R u21 Z1099 21),Z6881,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u101 Z2320 101),Z3201,(R Z4819 u8 8)⟩⟩,⟨⟨⟨Z172,(R Z5270 u36 36),Z172,Z172⟩,⟨(R u21 Z1455 21),(R Z7637 u88 88),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u82 Z2574 82),Z3472⟩,⟨⟨Z560,(R Z5984 u88 88),Z560,Z560⟩,⟨(R Z1654 u88 88),Z7786,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2792,Z3824⟩,⟨⟨(R u16 Z789 16),(R Z6622 u104 104),(R u16 Z789 16),(R u16 Z789 16)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R u57 (R u27 Z3003 27) 57),(R Z4740 u8 8)⟩,⟨⟨(R u7 Z1158 7),(R Z6979 u88 88),(R u7 Z1158 7),(R u7 Z1158 7)⟩,Z2374,Z3237,(R Z4838 u8 8)⟩⟩,⟨⟨⟨Z247,Z5371,Z247,Z247⟩,⟨Z1506,(R (R Z7665 u88 88) u104 104),Z1506,Z1506⟩,Z2618,Z3570⟩,⟨⟨Z654,(R Z6072 u104 104),Z654,Z654⟩,⟨(R Z1814 u97 97),(R Z7812 u104 104),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R Z2830 u56 56),Z3881⟩,⟨⟨(R u82 Z920 82),Z6730,(R u82 Z920 82),(R u82 Z920 82)⟩,(R u98 (R u74 Z2163 74) 98),(R u57 Z3111 57),(R Z4761 u8 8)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z7010 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2415,Z3280,(R (R Z4879 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5010,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1384 91),(R Z7340 u88 88),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u44 (R u16 Z2448 16) 44),Z3312⟩,⟨⟨Z406,(R (R Z5547 u36 36) u56 56),Z406,Z406⟩,⟨Z1549,Z7703,Z1549,Z1549⟩,Z2687,Z3689⟩,⟨⟨Z705,(R Z6484 u88 88),Z705,Z705⟩,(R u101 Z1902 101),(R u57 Z2929 57),(R (R Z4035 u8 8) u56 56)⟩,⟨⟨(R u82 Z1031 82),Z6851,(R u82 Z1031 82),(R u82 Z1031 82)⟩,(R u37 Z2281 37),Z3180,(R (R Z4795 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5144 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z1402 27),(R Z7374 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u121 Z2529 121),Z3384⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R (R Z5779 u36 36) u56 56),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1597 91),Z7731,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2732 101),Z3757⟩,⟨⟨Z766,Z6580,Z766,Z766⟩,(R u37 (R u7 Z1971 7) 37),(R u57 Z2951 57),Z4542⟩,⟨⟨Z1109,(R Z6924 u104 104),Z1109,Z1109⟩,Z2341,Z3205,(R Z4823 u8 8)⟩⟩,⟨⟨⟨Z177,Z5324,Z177,Z177⟩,⟨Z1483,(R Z7641 u88 88),Z1483,Z1483⟩,(R u82 Z2580 82),Z3517⟩,⟨⟨(R u74 Z605 74),(R Z5998 u104 104),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7790,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2797,Z3840⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z6670,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,(R u121 Z2100 121),(R u121 (R u91 Z3038 91) 121),(R Z4749 u8 8)⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z6984 u104 104),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,Z2379,Z3259,(R Z4851 u8 8)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z5412 u56 56),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1513,(R Z7675 u88 88),Z1513,Z1513⟩,Z2639,Z3591⟩,⟨⟨Z669,Z6250,Z669,Z669⟩,⟨(R u98 Z1848 98),Z7833,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2849,Z3891⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z6773,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,Z2207,(R u121 Z3136 121),(R Z4767 u8 8)⟩,⟨⟨(R (R Z1328 u10 10) u18 18),(R Z7014 u104 104),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,Z2427,Z3293,(R Z4886 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5069 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z1389 91),(R Z7345 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u44 (R u16 Z2453 16) 44),Z3341⟩,⟨⟨(R u74 Z486 74),(R Z5634 u56 56),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1559 27),(R Z7708 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2692,Z3694⟩,⟨⟨(R u74 Z715 74),(R Z6491 u88 88),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u101 (R u98 Z1937 98) 101),(R u121 Z2935 121),Z4114⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z6858 u104 104),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2299,Z3192,(R (R Z4803 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5176,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1424 91),Z7385,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2552,Z3390⟩,⟨⟨(R u91 Z541 91),(R Z5853 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u16 Z1618 16),(R Z7772 u104 104),(R u16 Z1618 16),(R u16 Z1618 16)⟩,Z2753,Z3780⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z6609 u104 104),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,(R u101 Z1995 101),(R u121 Z2973 121),(R Z4658 u56 56)⟩,⟨⟨(R u82 Z1138 82),Z6929,(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R Z2355 u38 38),Z3209,(R Z4827 u8 8)⟩⟩,⟨⟨⟨Z187,Z5337,Z187,Z187⟩,⟨Z1496,(R Z7655 u88 88),Z1496,Z1496⟩,(R u82 Z2585 82),Z3545⟩,⟨⟨Z622,Z6014,Z622,Z622⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z7804 u104 104),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,Z2802,Z3861⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z6720,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u44 Z2118 44),Z3074,(R Z4753 u8 8)⟩,⟨⟨Z1202,Z6991,Z1202,Z1202⟩,Z2388,Z3265,(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5447,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1531,(R Z7679 u88 88),Z1531,Z1531⟩,Z2645,Z3615⟩,⟨⟨(R u16 Z674 16),(R Z6458 u88 88),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u37 Z1879 37),Z7837,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2856,(R Z3986 u8 8)⟩,⟨⟨(R u27 Z945 27),(R (R Z6821 u88 88) u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z2220 u108 108),(R u121 Z3143 121),(R Z4776 u8 8)⟩,⟨⟨(R u74 Z1345 74),Z7025,(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2434,Z3298,(R (R Z4894 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5085,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1393 91),Z7352,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R Z2482 u104 104) u108 108),Z3355⟩,⟨⟨(R u74 Z492 74),Z5691,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1572 27),Z7718,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2697,Z3743⟩,⟨⟨Z724,Z6522,Z724,Z724⟩,(R u101 Z1941 101),(R u121 Z2941 121),Z4242⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z6862 u104 104),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u101 Z2311 101),Z3197,(R Z4813 u8 8)⟩⟩,⟨⟨⟨Z141,Z5195,Z141,Z141⟩,⟨(R u91 Z1428 91),Z7393,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2568,Z3449⟩,⟨⟨(R u91 Z554 91),Z5956,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u16 Z1623 16),Z7782,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R Z2778 u38 38),Z3811⟩,⟨⟨(R u16 Z781 16),(R Z6614 u104 104),(R u16 Z781 16),(R u16 Z781 16)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u121 Z2977 121),(R Z4710 u56 56)⟩,⟨⟨(R (R Z1145 u85 85) u88 88),(R (R Z6974 u88 88) u104 104),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,Z2367,Z3232,(R (R Z4834 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5363 u36 36),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1502,(R (R Z7661 u88 88) u104 104),Z1502,Z1502⟩,Z2595,Z3563⟩,⟨⟨(R Z642 u5 5),Z6065,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1788 u36 36),(R Z7808 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2806,Z3875⟩,⟨⟨(R u82 Z913 82),Z6726,(R u82 Z913 82),(R u82 Z913 82)⟩,(R u98 (R u74 Z2152 74) 98),(R Z3102 u108 108),(R Z4757 u8 8)⟩,⟨⟨(R (R Z1225 u8 8) u56 56),Z7005,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2401,Z3271,(R (R (R Z4864 u8 8) u36 36) u56 56)⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z5462,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1539,(R Z7684 u88 88),Z1539,Z1539⟩,Z2651,Z3642⟩,⟨⟨Z681,(R (R Z6463 u88 88) u104 104),Z681,Z681⟩,⟨(R u101 Z1889 101),Z7846,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2887,(R Z4002 u8 8)⟩,⟨⟨(R u91 Z977 91),(R Z6827 u88 88),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u44 Z2227 44),Z3155,(R Z4782 u8 8)⟩,⟨⟨(R u82 (R u74 Z1353 74) 82),Z7034,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,Z2438,Z3303,(R Z4901 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4980,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1381 91),(R Z7337 u88 88),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u16 Z2444 16),Z3308⟩,⟨⟨(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104),(R Z5503 u56 56),(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104),(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104)⟩,⟨Z1544,Z7699,Z1544,Z1544⟩,Z2680,Z3661⟩,⟨⟨(R u74 Z702 74),(R Z6478 u88 88),(R u74 Z702 74),(R u74 Z702 74)⟩,(R u101 Z1896 101),(R (R Z2910 u88 88) u104 104),(R Z4022 u8 8)⟩,⟨⟨(R u82 Z1018 82),Z6836,(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R u44 Z2239 44),Z3174,(R Z4787 u8 8)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5127,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z1399 27),Z7369,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u57 Z2490 57),Z3378⟩,⟨⟨(R u74 Z504 74),(R Z5748 u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1591 91),Z7726,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3752⟩,⟨⟨(R u16 (R u7 Z733 7) 16),Z6532,(R u16 (R u7 Z733 7) 16),(R u16 (R u7 Z733 7) 16)⟩,(R u37 (R u7 Z1962 7) 37),(R u57 Z2948 57),(R Z4498 u56 56)⟩,⟨⟨(R u21 Z1103 21),(R Z6920 u88 88),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u101 Z2322 101),Z3202,(R Z4820 u8 8)⟩⟩,⟨⟨⟨Z174,(R Z5294 u56 56),Z174,Z174⟩,⟨(R u21 Z1467 21),(R Z7638 u88 88),(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u98 (R u82 Z2577 82) 98),Z3473⟩,⟨⟨Z565,Z5986,Z565,Z565⟩,⟨(R (R Z1656 u80 80) u88 88),Z7787,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2793,Z3830⟩,⟨⟨(R u16 Z793 16),(R Z6624 u104 104),(R u16 Z793 16),(R u16 Z793 16)⟩,(R u57 Z2076 57),(R u57 (R u27 Z3012 27) 57),(R Z4744 u8 8)⟩,⟨⟨(R u21 (R u7 Z1160 7) 21),(R Z6980 u88 88),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,Z2376,Z3245,(R Z4842 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5400,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1507,(R (R Z7666 u88 88) u104 104),Z1507,Z1507⟩,Z2621,Z3575⟩,⟨⟨Z665,Z6090,Z665,Z665⟩,⟨(R Z1815 u97 97),(R Z7815 u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2834,Z3882⟩,⟨⟨(R u82 Z922 82),(R Z6767 u88 88),(R u82 Z922 82),(R u82 Z922 82)⟩,Z2170,(R u57 Z3112 57),(R (R Z4764 u8 8) u56 56)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7011 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2416,Z3283,(R Z4882 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5014 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1385 91),(R Z7341 u88 88),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u16 Z2450 16),Z3314⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5591,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1551,Z7704,Z1551,Z1551⟩,Z2688,Z3690⟩,⟨⟨Z706,(R Z6488 u88 88),Z706,Z706⟩,(R u101 Z1903 101),(R u121 Z2931 121),(R Z4038 u8 8)⟩,⟨⟨Z1035,Z6853,Z1035,Z1035⟩,(R u37 Z2284 37),Z3181,(R Z4797 u8 8)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5146,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z1404 27),(R Z7375 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2537 u97 97),Z3385⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z5785 u36 36) u56 56),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1598 91),Z7732,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2734 101),Z3763⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z6596,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,(R u37 Z1972 37),(R u57 Z2953 57),Z4546⟩,⟨⟨Z1110,Z6926,Z1110,Z1110⟩,(R Z2350 u38 38),Z3206,(R Z4824 u8 8)⟩⟩,⟨⟨⟨Z184,Z5329,Z184,Z184⟩,⟨Z1489,(R Z7642 u88 88),Z1489,Z1489⟩,(R u98 Z2581 98),Z3519⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5999 u104 104),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u98 Z1752 98),Z7791,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2799,Z3841⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z6672,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,(R u121 Z2106 121),(R u121 (R u91 Z3040 91) 121),(R Z4750 u8 8)⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z6986,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,Z2380,Z3260,(R Z4852 u8 8)⟩⟩,⟨⟨⟨Z287,(R Z5427 u56 56),Z287,Z287⟩,⟨Z1515,(R Z7676 u88 88),Z1515,Z1515⟩,Z2641,Z3596⟩,⟨⟨Z670,(R Z6262 u104 104),Z670,Z670⟩,⟨Z1854,Z7834,Z1854,Z1854⟩,Z2853,(R Z3974 u8 8)⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z6776,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,Z2214,(R u121 Z3137 121),(R Z4768 u8 8)⟩,⟨⟨(R Z1330 u10 10),(R Z7015 u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2429,Z3294,(R Z4887 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5075,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1390 91),Z7347,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u44 (R u16 Z2454 16) 44),Z3351⟩,⟨⟨(R u74 Z488 74),Z5636,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1560 27),(R Z7709 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2693,Z3696⟩,⟨⟨(R u74 Z716 74),Z6498,(R u74 Z716 74),(R u74 Z716 74)⟩,(R u101 (R u98 Z1938 98) 101),(R u121 Z2936 121),Z4182⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z6859 u104 104),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u101 Z2304 101),Z3193,(R Z4806 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5179 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1425 91),Z7386,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R Z2564 u18 18) u34 34),Z3441⟩,⟨⟨(R u91 Z544 91),(R Z5857 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u16 Z1620 16),(R Z7773 u104 104),(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R (R Z2774 u38 38) u56 56),Z3786⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z6610 u104 104),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,(R u101 Z1996 101),(R u121 Z2974 121),Z4662⟩,⟨⟨(R u82 Z1139 82),Z6930,(R u82 Z1139 82),(R u82 Z1139 82)⟩,Z2356,Z3210,(R (R Z4828 u8 8) u36 36)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5341,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1498 u85 85),(R Z7657 u88 88),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u98 (R u82 Z2586 82) 98),Z3546⟩,⟨⟨Z628,Z6020,Z628,Z628⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R Z7805 u104 104),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,Z2803,Z3866⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z6722,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u44 Z2129 44),(R Z3099 u108 108),(R Z4754 u8 8)⟩,⟨⟨Z1203,(R Z7001 u104 104),Z1203,Z1203⟩,Z2389,Z3267,(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z5454 u36 36),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1533,(R Z7680 u88 88),Z1533,Z1533⟩,Z2646,Z3616⟩,⟨⟨(R u16 Z675 16),(R Z6460 u88 88),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u37 Z1880 37),Z7839,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2857,(R Z3990 u8 8)⟩,⟨⟨(R u27 Z954 27),(R Z6823 u88 88),(R u27 Z954 27),(R u27 Z954 27)⟩,(R Z2221 u108 108),(R u121 Z3144 121),(R Z4777 u8 8)⟩,⟨⟨(R u82 (R u74 Z1347 74) 82),Z7027,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,Z2435,Z3299,(R (R Z4898 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5108,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1395 27),(R Z7362 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),Z3359⟩,⟨⟨(R u74 Z495 74),(R (R Z5713 u36 36) u56 56),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1580 91),Z7720,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2700,Z3746⟩,⟨⟨(R u16 (R u7 Z726 7) 16),Z6524,(R u16 (R u7 Z726 7) 16),(R u16 (R u7 Z726 7) 16)⟩,Z1958,(R u121 Z2943 121),Z4246⟩,⟨⟨Z1095,Z6871,Z1095,Z1095⟩,(R u101 Z2313 101),Z3198,(R Z4814 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5205,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1429 91),Z7395,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u98 Z2570 98),Z3469⟩,⟨⟨(R u91 Z555 91),Z5966,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u16 Z1626 16),Z7783,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R (R Z2779 u38 38) u56 56),Z3816⟩,⟨⟨(R u16 Z783 16),(R Z6616 u104 104),(R u16 Z783 16),(R u16 Z783 16)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R u121 Z2978 121),Z4726⟩,⟨⟨Z1148,(R Z6976 u88 88),Z1148,Z1148⟩,Z2368,Z3233,(R Z4835 u8 8)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5364,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1503,(R (R Z7662 u88 88) u104 104),Z1503,Z1503⟩,Z2600,Z3564⟩,⟨⟨(R Z643 u5 5),Z6067,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1799,(R Z7809 u104 104),Z1799,Z1799⟩,Z2821,Z3876⟩,⟨⟨(R u82 Z914 82),Z6727,(R u82 Z914 82),(R u82 Z914 82)⟩,(R u98 Z2160 98),(R Z3103 u108 108),(R (R Z4758 u8 8) u36 36)⟩,⟨⟨(R (R Z1227 u8 8) u56 56),Z7006,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2404,Z3274,(R (R Z4866 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z5471 u36 36),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1540,(R Z7685 u88 88),Z1540,Z1540⟩,Z2656,Z3645⟩,⟨⟨(R u16 Z685 16),(R (R Z6464 u88 88) u104 104),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u101 Z1891 101),Z7849,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2890,(R Z4006 u8 8)⟩,⟨⟨(R u91 Z980 91),(R Z6828 u88 88),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2229 44),Z3158,(R Z4783 u8 8)⟩,⟨⟨(R u27 Z1377 27),Z7035,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u16 Z2439 16),Z3304,(R Z4902 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20052 ok20052)
