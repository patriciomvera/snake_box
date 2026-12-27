import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s34996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309953) (lf 882802288551657504) (lf 57349)) (node (lf 2751766537) (lf 139649252048936) (lf 2751766537) (lf 2751766537)) (node (lf 1966280) (lf 6862999537914772619308) (lf 1966280) (lf 1966280)) (node (lf 8121131061) (lf 1071977669606621276) (lf 8121131061) (lf 8121131061))) (node (node (lf 110512261243017) (lf 1116978478823964700) (lf 107763951239216) (lf 110512261243017)) (node (lf 131404458762415) (lf 125359358771296) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709890978005) (lf 9298194943326812946490) (lf 123709890978005) (lf 123709890978005)) (node (lf 1139548161054703836) (lf 107761266884616) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10671546503) (lf 1008913531397734458) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 6346436651858344083484) (lf 1368215) (lf 1368215)) (node (lf 59930162274341) (lf 12013600776) (lf 59930162274341) (lf 59930162274341)) (node (lf 9482770504547611443392) (lf 107761535320076) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 999903581552427150) (lf 1135033563021803622) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114341567) (lf 8855464062964560855070) (lf 17114341567) (lf 17114341567)) (node (lf 139104127590573) (lf 135804584968224) (lf 139104127590573) (lf 139104127590573)) (node (lf 3522871) (lf 130851414065166) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204359) (lf 12886040640) (lf 1071964470836232224) (lf 1204359)) (node (lf 3959808045) (lf 123156980039726) (lf 3959808045) (lf 3959808045)) (node (lf 14832804037) (lf 1035937877001551916) (lf 14832804037) (lf 14832804037)) (node (lf 1040503) (lf 8190984947447971807240) (lf 1040503) (lf 1040503))) (node (node (lf 85771370446980) (lf 1116979578335592478) (lf 13153894460) (lf 85771370446980)) (node (lf 35737416605737) (lf 139654083887216) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332690001951) (lf 1117010368754810966) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445881518900173848766) (lf 9445732839631948070920) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10404369013426501148690) (lf 1116998270033264704) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953526425) (lf 9150359765465805717532) (lf 12953526425) (lf 12953526425)) (node (lf 1108016365720846502) (lf 806241099718197260) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293453) (lf 8781650055176219508748) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 94568200896536) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268288241712) (lf 9371729708147047514152) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140203907735727) (lf 1062947929356861476) (lf 140203907735727) (lf 140203907735727)) (node (lf 3293509) (lf 1071941381091754010) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 16644595832) (lf 7231916400593078714404) (lf 4630814725)) (node (lf 33538393350181) (lf 123157785346106) (lf 33538393350181) (lf 33538393350181)) (node (lf 8120967253) (lf 9372026947921477763116) (lf 8120967253) (lf 8120967253)) (node (lf 2056315) (lf 84671522357256) (lf 2056315) (lf 2056315))) (node (node (lf 1269907) (lf 878304193461829676) (lf 122058944790596) (lf 1269907)) (node (lf 132504104607913) (lf 8486258962213521129496) (lf 132504104607913) (lf 132504104607913)) (node (lf 1144037465621479582) (lf 9371954913417183887446) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70926889525313) (lf 738667307118886924) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 33537051025421) (lf 1008922877850550356) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 8855301932278463594524) (lf 68723839311931) (lf 68723839311931)) (node (lf 1621361844068057128) (lf 1153057303689166860) (lf 1621361844068057128) (lf 1621361844068057128)) (node (lf 3359007) (lf 882783596853854222) (lf 3359007) (lf 3359007))) (node (node (lf 99517413499043) (lf 117658213859356) (lf 99517413499043) (lf 99517413499043)) (node (lf 1459221260487139394) (lf 1117002670025932840) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 70926084186161) (lf 1153018270220443696) (lf 70926084186161) (lf 70926084186161)) (node (lf 3342685) (lf 10335256602) (lf 3342685) (lf 3342685)))) (node (node (node (lf 10134560903) (lf 1116976279800709144) (lf 122056797306916) (lf 10134560903)) (node (lf 1062946280693858444) (lf 15034024032) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16846151899) (lf 9150611976940543574062) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492541) (lf 8191093033839028895752) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14295670941) (lf 878307492130979886) (lf 130856648556636) (lf 14295670941)) (node (lf 11363716799950966136882) (lf 8265096191712208519192) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 17248821471) (lf 9298276031209849946212) (lf 17248821471) (lf 17248821471)) (node (lf 141304358904001) (lf 8707601870102859120652) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 52229017165851) (lf 1080987065200279648) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 8855473069064303984668) (lf 68723570745373) (lf 68723570745373)) (node (lf 68727060930605) (lf 98416625713178) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309867) (lf 8781442890692871716878) (lf 3309867) (lf 3309867))) (node (node (lf 6912548903) (lf 138549069316126) (lf 6912548903) (lf 6912548903)) (node (lf 745539) (lf 8855473075661373751336) (lf 745539) (lf 745539)) (node (lf 2007267) (lf 1153029268759904324) (lf 2007267) (lf 2007267)) (node (lf 3285391) (lf 8707854079378573721626) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 13087506460) (lf 1062946276330831904) (lf 155655)) (node (lf 92919941079177) (lf 105564659515436) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430150867) (lf 7822257251347178405932) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 1071986465699643500) (lf 7852564533) (lf 7852564533))) (node (node (lf 7379454317793297612932) (lf 774706006654812190) (lf 8781532981377116962864) (lf 7379454317793297612932)) (node (lf 855780697969049742) (lf 139653010145376) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121510733455517) (lf 8855446067257749012544) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138711704186634747966) (lf 8781532959386884407304) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1677910025) (lf 1116999922454822970) (lf 1677910025) (lf 1677910025)) (node (lf 1515577) (lf 8264898035527627112476) (lf 1515577) (lf 1515577)) (node (lf 134706081079493) (lf 1062947927477813256) (lf 134706081079493) (lf 134706081079493)) (node (lf 3547567) (lf 8781532961585907662860) (lf 3547567) (lf 3547567))) (node (node (lf 35736342749209) (lf 1135039056821846128) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 900814494748737576) (lf 12819226783) (lf 12819226783)) (node (lf 1135037413930598572) (lf 135805658841120) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3309885) (lf 9445723835731228196878) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1335435) (lf 14228676692) (lf 15838576672) (lf 1335435)) (node (lf 1342130966965354530) (lf 136351119769646) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1761367) (lf 8486457131592242069548) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 6051171642093026263048) (lf 2089207) (lf 2089207))) (node (node (lf 1215997190170861574) (lf 878296496611885096) (lf 1153029265336860732) (lf 1215997190170861574)) (node (lf 11216124826914795126824) (lf 6198808653873847435288) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 105785658228184424664186910) (lf 1117018065336205412) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 70927023841393) (lf 78074720927756) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 120409073885339) (lf 1144019867797536832) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622809) (lf 7084360458003596869660) (lf 16711622809) (lf 16711622809)) (node (lf 7584145509) (lf 882803942651101196) (lf 7584145509) (lf 7584145509)) (node (lf 3244303) (lf 9445804899425009385484) (lf 3244303) (lf 3244303))) (node (node (lf 1017911383462019235) (lf 117657945423896) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115624272048) (lf 900825489865179176) (lf 106115624272048) (lf 106115624272048)) (node (lf 1080995317913796782) (lf 98418102337584) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3244363) (lf 90170288537626) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 17047249022) (lf 8707655926492527198244) (lf 13221568645)) (node (lf 59927477755949) (lf 136351925076026) (lf 59927477755949) (lf 59927477755949)) (node (lf 1549304248956272664) (lf 7084360467899201519662) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 17114833147) (lf 8781343808202534502408) (lf 17114833147) (lf 17114833147))) (node (node (lf 12147957907) (lf 954857688331354156) (lf 8191345268403510935620) (lf 12147957907)) (node (lf 1080969475564880040) (lf 6862963498122637312024) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6510338141) (lf 9150621011627589025888) (lf 6510338141) (lf 6510338141)) (node (lf 70926620958785) (lf 9395503116) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 51129505521677) (lf 1117009268907638868) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064438813) (lf 1035937875927810076) (lf 33539064438813) (lf 33539064438813)) (node (lf 909419) (lf 806241099852414990) (lf 909419) (lf 909419)) (node (lf 3244321) (lf 1152999578522615822) (lf 3244321) (lf 3244321))) (node (node (lf 125905692598437) (lf 131951865233436) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 8265096200508301541416) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507192107185) (lf 1466428) (lf 132507192107185) (lf 132507192107185)) (node (lf 3342687) (lf 107762474844186) (lf 3342687) (lf 3342687)))) (node (node (node (lf 747680011046158471) (lf 756690508633669660) (lf 8191345250811324891172) (lf 747680011046158471)) (node (lf 1433647) (lf 16644636792) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 7084387492795500675124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 7231916385199915925512) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 954862087250788484) (lf 1116988374428614702) (lf 140752387571806) (lf 954862087250788484)) (node (lf 93696104730989123072213014) (lf 8486511163792654336024) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 106993846205060452603936802) (lf 9298276037806919712880) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141304224751809) (lf 7231916387398939181068) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 86440483642843358226989070) (lf 1135030260728823904) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 95509714830349899516968988) (lf 9372026939125384740892) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13429788193594314407980) (lf 1153057304628690970) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3211569) (lf 990869989521588238) (lf 3211569) (lf 3211569))) (node (node (lf 11342766215) (lf 98967321215016) (lf 11342766215) (lf 11342766215)) (node (lf 1794243) (lf 9150666016837537234984) (lf 1794243) (lf 1794243)) (node (lf 2023651) (lf 16577708126) (lf 2023651) (lf 2023651)) (node (lf 3449251) (lf 8781650062872800903194) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 13087637548) (lf 120952453562400) (lf 548883)) (node (lf 101716168319113) (lf 123156845821996) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698569875) (lf 8412580083304722071596) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 5239505895649074839560) (lf 16712114357) (lf 16712114357))) (node (node (lf 1171595) (lf 864777999202385950) (lf 129754184122416) (lf 1171595)) (node (lf 8781505959783715618958) (lf 138553766936676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139103053717661) (lf 9298185939426093072448) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358887647) (lf 130851011411976) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12416393353) (lf 963875882702389312) (lf 12416393353) (lf 12416393353)) (node (lf 4362543129) (lf 9297915703657241051164) (lf 4362543129) (lf 4362543129)) (node (lf 1099008066820260036) (lf 1153057303420731400) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227913) (lf 129751768203276) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293661) (lf 1135043458626453624) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356260913) (lf 9150359772062875484200) (lf 35738356260913) (lf 35738356260913)) (node (lf 69826572574767) (lf 98417297031204) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408193) (lf 738675003700281370) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597603) (lf 15033983072) (lf 1062970465587003424) (lf 1597603)) (node (lf 3288702989) (lf 116560312827956) (lf 3288702989) (lf 3288702989)) (node (lf 135254360342678) (lf 9371909854331165917228) (lf 135254360342678) (lf 135254360342678)) (node (lf 991349) (lf 78074452492296) (lf 991349) (lf 991349))) (node (node (lf 9961593105864873598982) (lf 1008913530189774888) (lf 15972810812) (lf 9961593105864873598982)) (node (lf 106114751783085) (lf 8486204919017992585240) (lf 106114751783085) (lf 106114751783085)) (node (lf 123710025195679) (lf 1135043458961997944) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023808609) (lf 693631312455745548) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8043492070650799079562) (lf 125357748936804) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 94905178124558541550665754) (lf 7896044218846057807900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7584145449) (lf 990890333708189708) (lf 7584145449) (lf 7584145449)) (node (lf 3162395) (lf 693632411967373326) (lf 3162395) (lf 3162395))) (node (node (lf 55528894308389) (lf 136349643374616) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231119024) (lf 8855301938875533361192) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7584211053) (lf 12013928496) (lf 7584211053) (lf 7584211053)) (node (lf 3211609) (lf 7231916395095520575514) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1351813) (lf 109964250251288) (lf 990882084149493796) (lf 1351813)) (node (lf 59926403915789) (lf 117660629778496) (lf 59926403915789) (lf 59926403915789)) (node (lf 8255152219) (lf 8265006131814288850990) (lf 8255152219) (lf 8255152219)) (node (lf 17114816747) (lf 9127067656) (lf 17114816747) (lf 17114816747))) (node (node (lf 14295670931) (lf 1026927928967725100) (lf 8707863109667572662340) (lf 14295670931)) (node (lf 417827) (lf 9150359763266782461976) (lf 417827) (lf 417827)) (node (lf 6510338081) (lf 9298276029010826690656) (lf 6510338081) (lf 6510338081)) (node (lf 141304359002361) (lf 1071933684510359564) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10478164998020239958028) (lf 1035945575126450262) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 35738221977629) (lf 9150539909450900865052) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906726115) (lf 882803942785318926) (lf 15906726115) (lf 15906726115)) (node (lf 3195173) (lf 8117306060842591354894) (lf 3195173) (lf 3195173))) (node (node (lf 125906229436549) (lf 95668115193886) (lf 125906229436549) (lf 125906229436549)) (node (lf 954873085387358340) (lf 8412724196293774934056) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17248952557) (lf 135805524607036) (lf 17248952557) (lf 17248952557)) (node (lf 3178861) (lf 8781532969282489057306) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9740061028098481635332) (lf 109961632899100) (lf 8707863092075386617892) (lf 9740061028098481635332)) (node (lf 61026184060943) (lf 126458065109076) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332555767837) (lf 8265006138411358617658) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180253) (lf 8707655911099364409352) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5838675991) (lf 1008913530995081268) (lf 8707863122861712195676) (lf 5838675991)) (node (lf 1515671) (lf 8855464059666025971736) (lf 1515671) (lf 1515671)) (node (lf 15772475619) (lf 806222407751811080) (lf 15772475619) (lf 15772475619)) (node (lf 141303956250849) (lf 8707655913298387664908) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 122606218076303) (lf 1144037463741677664) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592287) (lf 8412471989217083588638) (lf 4362592287) (lf 4362592287)) (node (lf 139104396091627) (lf 107764152565792) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375413) (lf 8117450176030667472910) (lf 3375413) (lf 3375413))) (node (node (lf 11745419399) (lf 116559507521576) (lf 11745419399) (lf 11745419399)) (node (lf 1925259) (lf 9372080988917983051816) (lf 1925259) (lf 1925259)) (node (lf 2056403) (lf 15973376110) (lf 2056403) (lf 2056403)) (node (lf 3416479) (lf 792723697592205344) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 12080734260) (lf 13153894432) (lf 1204357)) (node (lf 792726454291169416) (lf 138550008840236) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 121510330785989) (lf 9371810775139363586092) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443547861) (lf 630578718649188360) (lf 16443547861) (lf 16443547861))) (node (node (lf 147337511018500) (lf 1008893187278503966) (lf 8707854091473201627184) (lf 147337511018500)) (node (lf 35737416622125) (lf 138553901154406) (lf 35737416622125) (lf 35737416622125)) (node (lf 1135028616763703452) (lf 9372026958916594040896) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 140203773386943) (lf 8781641045777941495816) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10404224882845128286226) (lf 1026927930309902400) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416622761) (lf 7822194192156302082076) (lf 12416622761) (lf 12416622761)) (node (lf 9003074083391570215076) (lf 98415686189068) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178765) (lf 8707854071681992327180) (lf 3178765) (lf 3178765))) (node (node (lf 87046201075363972919820312) (lf 1144052856904466556) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 70922862567473) (lf 8264925063722461151272) (lf 70922862567473) (lf 70922862567473)) (node (lf 140203907735787) (lf 16577232932) (lf 140203907735787) (lf 140203907735787)) (node (lf 3178821) (lf 10335027226) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 15436636262) (lf 1071978764487606304) (lf 2483101701)) (node (lf 7315234853) (lf 136351522422836) (lf 7315234853) (lf 7315234853)) (node (lf 5839167513) (lf 9150611975841031946284) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410315284664) (lf 6051225685288554807304) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 95668115988618) (lf 1116999921246863400) (lf 1071977664975962172) (lf 95668115988618)) (node (lf 132504104607919) (lf 7822176175558769311768) (lf 132504104607919) (lf 132504104607919)) (node (lf 140202699612319) (lf 8855446078252865290324) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889590897) (lf 8191048000041778364428) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1286173) (lf 136352865214584) (lf 1286173) (lf 1286173)) (node (lf 137451504287898) (lf 9150422815860589019164) (lf 137451504287898) (lf 137451504287898)) (node (lf 8120999977) (lf 1062947927746248716) (lf 8120999977) (lf 8120999977)) (node (lf 3293467) (lf 8707556835206096961550) (lf 3293467) (lf 3293467))) (node (node (lf 88255274414894044026257412) (lf 94568469331996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 1008916278968844328) (lf 1614019) (lf 1614019)) (node (lf 7584210993) (lf 1112510066051481648) (lf 7584210993) (lf 7584210993)) (node (lf 3195229) (lf 8707655920994969059354) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1006706695) (lf 1008889888743620632) (lf 8117450188125295378468) (lf 1006706695)) (node (lf 130304007577741) (lf 136352327729216) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832853203) (lf 1035937877135769646) (lf 14832853203) (lf 14832853203)) (node (lf 16846119099) (lf 738665109706276872) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147957893) (lf 1116999921515298860) (lf 9445795923012080205892) (lf 12147957893)) (node (lf 1466515) (lf 963880281621315608) (lf 1466515) (lf 1466515)) (node (lf 70925010313249) (lf 9150621013826612281444) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358969585) (lf 7231862344203410636812) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 14832345229) (lf 1135024766928781398) (lf 14832345229) (lf 14832345229)) (node (lf 68723839311901) (lf 8855446047466539712540) (lf 68723839311901) (lf 68723839311901)) (node (lf 1126030764565946594) (lf 990890333842407438) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3162411) (lf 96766553096206) (lf 3162411) (lf 3162411))) (node (node (lf 8412526037914533249156) (lf 123155906297886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490495625) (lf 8486529186987256873000) (lf 13490495625) (lf 13490495625)) (node (lf 1153054011731837104) (lf 990899682174271556) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3309933) (lf 129752707727386) (lf 3309933) (lf 3309933)))) (node (node (node (lf 110511187370119) (lf 963856091493089308) (lf 882802288551755824) (lf 110511187370119)) (node (lf 91277957943850287122137102) (lf 123159664394326) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12839366271999406669852) (lf 1035937877941076026) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345131228) (lf 990866690986704904) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893319) (lf 1135014320561684532) (lf 9445804943405474496604) (lf 10268893319)) (node (lf 1466519) (lf 6862900449926877265948) (lf 1466519) (lf 1466519)) (node (lf 1876069) (lf 806241099449761800) (lf 1876069) (lf 1876069)) (node (lf 9482770506747171700960) (lf 9395732492) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 855771350710796430) (lf 1135032463510175844) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 8264916051025648255006) (lf 8523341871) (lf 8523341871)) (node (lf 139104127639725) (lf 2023456) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359031) (lf 9445615749340171108366) (lf 3359031) (lf 3359031))) (node (node (lf 1384489) (lf 126455112319016) (lf 1384489) (lf 1384489)) (node (lf 7449731087) (lf 8412499018511429255212) (lf 7449731087) (lf 7449731087)) (node (lf 1728691) (lf 17181892736) (lf 1728691) (lf 1728691)) (node (lf 3408255) (lf 990882084149297184) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 10201686040) (lf 11811553312) (lf 155653)) (node (lf 3288670217) (lf 95669054717996) (lf 3288670217) (lf 3288670217)) (node (lf 1966304) (lf 7084360466799689891884) (lf 1966304) (lf 1966304)) (node (lf 8389566565) (lf 1153057309057876060) (lf 8389566565) (lf 8389566565))) (node (node (lf 756688309476966532) (lf 1116999920441557020) (lf 8117450194722365145136) (lf 756688309476966532)) (node (lf 131403519221903) (lf 131956428636256) (lf 131403519221903) (lf 131403519221903)) (node (lf 139103322218715) (lf 963880284305670208) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609204256988) (lf 8117450172732132589576) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14429708439) (lf 1080966174479351866) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 6862945485923151052828) (lf 2023591) (lf 2023591)) (node (lf 130307497681093) (lf 16577003528) (lf 130307497681093) (lf 130307497681093)) (node (lf 9482761497348356702400) (lf 8117450174931155845132) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8191210140077751713934) (lf 1144040762276560998) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 9150666011339979096094) (lf 12819325103) (lf 12819325103)) (node (lf 1135039063399416036) (lf 129754385448992) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359035) (lf 140747018862606) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 13087801408) (lf 1153029265336860704) (lf 1335431)) (node (lf 1342104577880981538) (lf 125356003328046) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16443482325) (lf 1080973873275338796) (lf 16443482325) (lf 16443482325)) (node (lf 974951) (lf 8781280757807751200776) (lf 974951) (lf 974951))) (node (node (lf 94567463469188) (lf 1116999920575774750) (lf 990899676335603772) (lf 94567463469188)) (node (lf 62126769446953) (lf 138555109113976) (lf 62126769446953) (lf 62126769446953)) (node (lf 69825498701855) (lf 1117015866312949856) (lf 69825498701855) (lf 69825498701855)) (node (lf 9408965512754617893054) (lf 8781713103371979554824) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 87421711769747) (lf 1116999922857476160) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 9297933718055750565916) (lf 16711688377) (lf 16711688377)) (node (lf 135255434215590) (lf 1112485874379390988) (lf 135255434215590) (lf 135255434215590)) (node (lf 3326221) (lf 9445732841830971326476) (lf 3326221) (lf 3326221))) (node (node (lf 303139) (lf 105563317338136) (lf 303139) (lf 303139)) (node (lf 96718788228421268288241696) (lf 900822191330246696) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140203773485231) (lf 1112518861339328548) (lf 140203773485231) (lf 140203773485231)) (node (lf 3342661) (lf 1153006175592382490) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 16912572540) (lf 96768029491236) (lf 9463472261)) (node (lf 26941055082509) (lf 125356808634426) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510256153) (lf 9298276000423524368428) (lf 6510256153) (lf 6510256153)) (node (lf 8523849851) (lf 8117261021547782684680) (lf 8523849851) (lf 8523849851))) (node (node (lf 1728659) (lf 878307491996762156) (lf 129755526299716) (lf 1728659)) (node (lf 864788446912544936) (lf 8855193843688383250456) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1144037465621446814) (lf 9298194958719975735382) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926889394241) (lf 792710503452639244) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 51129237069837) (lf 1026937276360065108) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504365) (lf 9150449837458353291292) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925227) (lf 98415820406798) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 9529720846) (lf 3440927) (lf 3440927))) (node (node (lf 125905692565667) (lf 123155772080156) (lf 125905692565667) (lf 125905692565667)) (node (lf 1459212463387459588) (lf 1135017068535447592) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8657969201) (lf 1153018270221000752) (lf 8657969201) (lf 8657969201)) (node (lf 3162463) (lf 990876586591354906) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11208302727) (lf 1116999920173121560) (lf 129753378816036) (lf 11208302727)) (node (lf 129754184654988) (lf 15302459492) (lf 129754184654988) (lf 129754184654988)) (node (lf 14967070875) (lf 9150620984139798331438) (lf 14967070875) (lf 14967070875)) (node (lf 70926889361469) (lf 8707601867903835865096) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 810733705035399300) (lf 963877534318641198) (lf 140752253354076) (lf 810733705035399300)) (node (lf 12416622757) (lf 9150539907251877609496) (lf 12416622757) (lf 12416622757)) (node (lf 17248821469) (lf 9372063007504822370404) (lf 17248821469) (lf 17248821469)) (node (lf 141304358772929) (lf 8781388846397831544844) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 18144022421519) (lf 1080987068958376032) (lf 18144022421519) (lf 18144022421519)) (node (lf 95507501207548606221221916) (lf 9150620974244193681436) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 68726792429613) (lf 806234503587856410) (lf 68726792429613) (lf 68726792429613)) (node (lf 3326251) (lf 9445525677347623534606) (lf 3326251) (lf 3326251))) (node (node (lf 6912598055) (lf 139648580960286) (lf 6912598055) (lf 6912598055)) (node (lf 876611) (lf 9150620980841263448104) (lf 876611) (lf 876611)) (node (lf 2007251) (lf 1153057307447263300) (lf 2007251) (lf 2007251)) (node (lf 3309935) (lf 8781641055673546145818) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286727) (lf 10604339230) (lf 1153018270220419104) (lf 286727)) (node (lf 97318121824393) (lf 13423181868) (lf 97318121824393) (lf 97318121824393)) (node (lf 14698586323) (lf 8264979109117012951084) (lf 14698586323) (lf 14698586323)) (node (lf 16980582645) (lf 1112519965682810988) (lf 16980582645) (lf 16980582645))) (node (node (lf 900812294652502150) (lf 783713205909569566) (lf 9445615768031868780592) (lf 900812294652502150)) (node (lf 1071961176731410598) (lf 126459138850916) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 139103322218709) (lf 9150593972437638709312) (lf 139103322218709) (lf 139103322218709)) (node (lf 115457138711704186634616894) (lf 120955406614536) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 2214797321) (lf 1144021520219095098) (lf 2214797321) (lf 2214797321)) (node (lf 4362543157) (lf 8486258964412544385052) (lf 4362543157) (lf 4362543157)) (node (lf 134706081079461) (lf 1071955126732570632) (lf 134706081079461) (lf 134706081079461)) (node (lf 3383707) (lf 9445615748240659480588) (lf 3383707) (lf 3383707))) (node (node (lf 53328528793625) (lf 1135039060579942512) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325167) (lf 8264916056523206393896) (lf 17114325167) (lf 17114325167)) (node (lf 1135039063399366828) (lf 140749501890592) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3326269) (lf 8707863079980758712334) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1597579) (lf 14362435670) (lf 15972810784) (lf 1597579)) (node (lf 1417261) (lf 139649654702126) (lf 1417261) (lf 1417261)) (node (lf 6376054867) (lf 9150539918246993887276) (lf 6376054867) (lf 6376054867)) (node (lf 2023655) (lf 6493893499862860808200) (lf 2023655) (lf 2023655))) (node (node (lf 1216014782356905990) (lf 878300894658461736) (lf 14764703804) (lf 1216014782356905990)) (node (lf 11216124835161333678124) (lf 6862891440528599253016) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 105785658228184424664121374) (lf 1080990367828803686) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841377) (lf 8117206980551277395980) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 120407194820755) (lf 1144021520621748288) (lf 120407194820755) (lf 120407194820755)) (node (lf 9150449853405299277976) (lf 9297969746852769595420) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8121016421) (lf 9395658764) (lf 8121016421) (lf 8121016421)) (node (lf 3260687) (lf 693632410088325134) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119024) (lf 7822284270745919422504) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1144046262788374702) (lf 882803945067020336) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3260747) (lf 8707601877799440515098) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1155205) (lf 702645114081869848) (lf 8781442902787499622436) (lf 1155205)) (node (lf 59926672416781) (lf 138550948364346) (lf 59926672416781) (lf 59926672416781)) (node (lf 1549304248956256280) (lf 9297969756748374245422) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980599019) (lf 738665108095631368) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295441555) (lf 954870334929666092) (lf 8707854102468317904964) (lf 14295441555)) (node (lf 1080969475564863656) (lf 7822194189957278826520) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 70925010329693) (lf 9298194964217533874272) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926084087873) (lf 990868890009731084) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 51131384602653) (lf 1135023667417153620) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860077) (lf 1117002669220626460) (lf 68723570860077) (lf 68723570860077)) (node (lf 876643) (lf 792711607729127438) (lf 876643) (lf 876643)) (node (lf 3277089) (lf 6493992582353198022670) (lf 3277089) (lf 3277089))) (node (node (lf 125906229469349) (lf 136349911810076) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111478853765) (lf 9150539916047970631720) (lf 117111478853765) (lf 117111478853765)) (node (lf 17248952559) (lf 2023484) (lf 17248952559) (lf 17248952559)) (node (lf 3514795) (lf 8117450182627737239578) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 878296495806578716) (lf 8707854084876131860516) (lf 1122313)) (node (lf 3288719375) (lf 16913072252) (lf 3288719375) (lf 3288719375)) (node (lf 1810525) (lf 9297996781644673400884) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 96766150443016) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 954862087519223940) (lf 1116999921649516590) (lf 130857722298476) (lf 954862087519223940)) (node (lf 1515699) (lf 9150593950447406153752) (lf 1515699) (lf 1515699)) (node (lf 15504023779) (lf 9372063014101892137072) (lf 15504023779) (lf 15504023779)) (node (lf 141304224686305) (lf 96766418878476) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 86441664369572614550765582) (lf 1135030264486920288) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 9298275991627431346204) (lf 1564735) (lf 1564735)) (node (lf 13429788191944845590572) (lf 12012978208) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244337) (lf 1062927584633257998) (lf 3244337) (lf 3244337))) (node (node (lf 15503532199) (lf 102265856147496) (lf 15503532199) (lf 15503532199)) (node (lf 1925315) (lf 9372026945722454507560) (lf 1925315) (lf 1925315)) (node (lf 2023635) (lf 15838576691) (lf 2023635) (lf 2023635)) (node (lf 3187075) (lf 8781713113267584204826) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 11678081070) (lf 122052099407904) (lf 548899)) (node (lf 101716705222793) (lf 125355869110316) (lf 101716705222793) (lf 101716705222793)) (node (lf 8043744303020015894674) (lf 8855301941074556616748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549861) (lf 5682227753418909384712) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269899) (lf 878307491057238046) (lf 130853695766576) (lf 1269899)) (node (lf 1071961176664227982) (lf 139653278580836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1135030266232520916) (lf 9150620994035402981440) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304358887615) (lf 140746616209416) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 101165338640520) (lf 963877535526600768) (lf 101165338640520) (lf 101165338640520)) (node (lf 8120705081) (lf 6641602571436743295004) (lf 8120705081) (lf 8120705081)) (node (lf 1099008066820260004) (lf 806222408020246540) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260681) (lf 130851279847436) (lf 3260681) (lf 3260681))) (node (node (lf 53330676293657) (lf 1144050654123114616) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356260897) (lf 9297933724652820332584) (lf 35738356260897) (lf 35738356260897)) (node (lf 69826438291503) (lf 135800692375588) (lf 69826438291503) (lf 69826438291503)) (node (lf 3440961) (lf 792718200034033690) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 15301959780) (lf 1071977664975962144) (lf 7158066364012550996100)) (node (lf 7315267629) (lf 123157382692916) (lf 7315267629) (lf 7315267629)) (node (lf 135254830145686) (lf 9150593961442522431532) (lf 135254830145686) (lf 135254830145686)) (node (lf 1056889) (lf 8117206978352254140424) (lf 1056889) (lf 1056889))) (node (node (lf 96217938911367) (lf 1026927928699289640) (lf 17180917820) (lf 96217938911367)) (node (lf 132503030849709) (lf 8855139800492854706200) (lf 132503030849709) (lf 132503030849709)) (node (lf 140202833862871) (lf 1144050658216755320) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023808577) (lf 7231817308207136849932) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8043618172539944263818) (lf 126457260564582) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155454618) (lf 8264979100320919928860) (lf 104466155454618) (lf 104466155454618)) (node (lf 8121016361) (lf 1112510063635562508) (lf 8121016361) (lf 8121016361)) (node (lf 3195163) (lf 7231817309306648477710) (lf 3195163) (lf 3195163))) (node (node (lf 55528894341157) (lf 138548666662936) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441873584) (lf 9150449844055423057960) (lf 140750441873584) (lf 140750441873584)) (node (lf 70926084202605) (lf 11812134960) (lf 70926084202605) (lf 70926084202605)) (node (lf 3227993) (lf 96767358402586) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1613957) (lf 954870333587488792) (lf 1062939679261163556) (lf 1613957)) (node (lf 59927477723149) (lf 123158187999296) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241869851) (lf 9298023799943902789678) (lf 6241869851) (lf 6241869851)) (node (lf 17114816731) (lf 990866690986475528) (lf 17114816731) (lf 17114816731))) (node (node (lf 10537345157) (lf 1035935128222482476) (lf 8781650085962545086532) (lf 10537345157)) (node (lf 1482931) (lf 7084387477402337886232) (lf 1482931) (lf 1482931)) (node (lf 70925010329633) (lf 9372063005305799114848) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304359002353) (lf 1152998479010988044) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10537361549) (lf 1080981571400237142) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311925) (lf 8265105201110486532124) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846266603) (lf 12013649934) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 8707601871202370748430) (lf 3227941) (lf 3227941))) (node (node (lf 6641602578041397330052) (lf 105563719991326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 9150593959243499175976) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141303419347121) (lf 130853897093180) (lf 141303419347121) (lf 141303419347121)) (node (lf 3195245) (lf 9445615755937240875034) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1188972293469052934) (lf 109964250284060) (lf 8781650068370359042084) (lf 1188972293469052934)) (node (lf 3154436111) (lf 131955623329876) (lf 3154436111) (lf 3154436111)) (node (lf 68725987057693) (lf 8855301948771138011194) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 8781442887394336833544) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838725143) (lf 1026927929504596020) (lf 8781650099156684619868) (lf 5838725143)) (node (lf 2023609) (lf 8855473066865280729112) (lf 2023609) (lf 2023609)) (node (lf 15504007331) (lf 1112467182413004808) (lf 15504007331) (lf 15504007331)) (node (lf 141303956250817) (lf 8781442889593360089100) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 122608365592731) (lf 1035953271707844708) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523358271) (lf 7084324430306089467934) (lf 8523358271) (lf 8523358271)) (node (lf 132507057873069) (lf 107760126033952) (lf 132507057873069) (lf 132507057873069)) (node (lf 3391797) (lf 8191237152325639897102) (lf 3391797) (lf 3391797))) (node (node (lf 15503581351) (lf 117659019165736) (lf 15503581351) (lf 15503581351)) (node (lf 128657491771530) (lf 7084333445201925619756) (lf 128657491771530) (lf 128657491771530)) (node (lf 2056371) (lf 15972884590) (lf 2056371) (lf 2056371)) (node (lf 3539325) (lf 90163980304416) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 990899676335603744) (lf 1335429)) (node (lf 828755251310133384) (lf 139649520484396) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14832804051) (lf 954873083708735532) (lf 14832804051) (lf 14832804051)) (node (lf 16443547829) (lf 7231754255613330292744) (lf 16443547829) (lf 16443547829))) (node (node (lf 147337511141389) (lf 1026907585788018718) (lf 8781641067768174051376) (lf 147337511141389)) (node (lf 35737416622121) (lf 139653412798566) (lf 35737416622121) (lf 35737416622121)) (node (lf 1135030266232471708) (lf 9298276011418640646208) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445881521099734106334) (lf 9445723832432693313544) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10404368998033204142098) (lf 1035935129564659776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416622745) (lf 8264916049926136627228) (lf 12416622745) (lf 12416622745)) (node (lf 1099008066820014244) (lf 135799081533452) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195149) (lf 8781641047976964751372) (lf 3195149) (lf 3195149))) (node (node (lf 10625756967207516225564) (lf 85772107743256) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862567457) (lf 8412499016312405999656) (lf 70922862567457) (lf 70922862567457)) (node (lf 132507192090799) (lf 990890335318802468) (lf 132507192090799) (lf 132507192090799)) (node (lf 3195205) (lf 990876586591125530) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 16107266160) (lf 1071986461069115424) (lf 4630585349)) (node (lf 4094009357) (lf 138550545711156) (lf 4094009357) (lf 4094009357)) (node (lf 8120967255) (lf 9298185928430976794668) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315284664) (lf 6493947543058389352456) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 783713206178758790) (lf 1135014319756378152) (lf 1062971565098647612) (lf 783713206178758790)) (node (lf 106114751766697) (lf 7895963151853741735960) (lf 106114751766697) (lf 106114751766697)) (node (lf 140202699579551) (lf 9150593983432754987092) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889590881) (lf 8707556834106585333772) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 18143888236557) (lf 138551888470140) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026805) (lf 9297996768450533867548) (lf 35738222026805) (lf 35738222026805)) (node (lf 8121098281) (lf 1071955127001006092) (lf 8121098281) (lf 8121098281)) (node (lf 3326235) (lf 738668406630514702) (lf 3326235) (lf 3326235))) (node (node (lf 95119098552483) (lf 105563585773596) (lf 95119098552483) (lf 95119098552483)) (node (lf 1728707) (lf 1026930677478359080) (lf 1728707) (lf 1728707)) (node (lf 70926084202545) (lf 1062947930162167856) (lf 70926084202545) (lf 70926084202545)) (node (lf 3244381) (lf 8781442897289941483546) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1543577607) (lf 1008913529116033048) (lf 8191237164420267802660) (lf 1543577607)) (node (lf 130303739076749) (lf 138551351017536) (lf 130303739076749) (lf 130303739076749)) (node (lf 16846135515) (lf 1117002670428586030) (lf 16846135515) (lf 16846135515)) (node (lf 9372081034554964132026) (lf 7231862342004387381256) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14295441541) (lf 1135014320024813612) (lf 9445804930211334963268) (lf 14295441541)) (node (lf 1482805) (lf 1008916277895102488) (lf 1482805) (lf 1482805)) (node (lf 8657838113) (lf 9298194966416557129828) (lf 8657838113) (lf 8657838113)) (node (lf 141304358969569) (lf 90169349013516) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 120956816408716) (lf 1144031962425442390) (lf 120956816408716) (lf 120956816408716)) (node (lf 33538661785629) (lf 9371954881531346681884) (lf 33538661785629) (lf 33538661785629)) (node (lf 1941613) (lf 1062947927880466446) (lf 1941613) (lf 1941613)) (node (lf 3195179) (lf 8117360104038119899150) (lf 3195179) (lf 3195179))) (node (node (lf 8412526040113556504708) (lf 125354929586206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490487432) (lf 8855464068462118993960) (lf 13490487432) (lf 13490487432)) (node (lf 111830139851395718072385586) (lf 999906881429028932) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3342701) (lf 130852219371546) (lf 3342701) (lf 3342701)))) (node (node (node (lf 110512261111943) (lf 963877533110681628) (lf 11811651632) (lf 110512261111943)) (node (lf 97318524477583) (lf 126458199326806) (lf 97318524477583) (lf 97318524477583)) (node (lf 12839492374438441861148) (lf 8486511182484352008250) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606975724) (lf 999873890375663624) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429659287) (lf 1144021519816441908) (lf 8781713150650979549278) (lf 14429659287)) (node (lf 1564839) (lf 7895918118056491204636) (lf 1564839) (lf 1564839)) (node (lf 7315693637) (lf 98415417982984) (lf 7315693637) (lf 7315693637)) (node (lf 9482770506747171700928) (lf 990868890009960460) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 999886538786652302) (lf 1144039662764933220) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575611) (lf 8412490003615593103390) (lf 12953575611) (lf 12953575611)) (node (lf 139104396091621) (lf 120958292295712) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408183) (lf 120955809267726) (lf 3408183) (lf 3408183))) (node (node (lf 2751782921) (lf 131952670539816) (lf 2751782921) (lf 2751782921)) (node (lf 16175079625) (lf 8855220876281263800364) (lf 16175079625) (lf 16175079625)) (node (lf 9224480056518695862450) (lf 999920075568562268) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3441023) (lf 999889283538255904) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 13087473688) (lf 990888681219162144) (lf 286725)) (node (lf 3825541129) (lf 98967589650476) (lf 3825541129) (lf 3825541129)) (node (lf 1728595) (lf 9297969755648862617644) (lf 1728595) (lf 1728595)) (node (lf 8389566549) (lf 1062971569863491678) (lf 8389566549) (lf 8389566549))) (node (node (lf 900803497552822404) (lf 1135014318951071772) (lf 8191237171017337569328) (lf 900803497552822404)) (node (lf 131403384938639) (lf 136354475212896) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709890977949) (lf 1117002671636545600) (lf 123709890977949) (lf 123709890977949)) (node (lf 2089087) (lf 8191237149027105013768) (lf 2089087) (lf 2089087))) (node (node (lf 14429642887) (lf 1080971125435793466) (lf 14429642887) (lf 14429642887)) (node (lf 2023575) (lf 900812294920142876) (lf 2023575) (lf 2023575)) (node (lf 130307497681061) (lf 999897532694511624) (lf 130307497681061) (lf 130307497681061)) (node (lf 3252619) (lf 8191237151226128269324) (lf 3252619) (lf 3252619))) (node (node (lf 35736342749213) (lf 1117024658312331376) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325087) (lf 6420241649148895789096) (lf 12819325087) (lf 12819325087)) (node (lf 1080994218402152620) (lf 135805524607008) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3178813) (lf 8707854072781503954958) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1597575) (lf 1638539) (lf 14764703776) (lf 1597575)) (node (lf 1342130966160048162) (lf 126455514972206) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 16443416773) (lf 1117002670294368300) (lf 16443416773) (lf 16443416773)) (node (lf 974935) (lf 9445363544462503018504) (lf 974935) (lf 974935))) (node (node (lf 94568470126730) (lf 1134993976845107230) (lf 1062957271447273532) (lf 94568470126730)) (node (lf 11215908654132681343016) (lf 139654620758136) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 69825364418591) (lf 1035953272043389028) (lf 69825364418591) (lf 69825364418591)) (node (lf 2105473) (lf 9445795890026731372552) (lf 2105473) (lf 2105473))) (node (node (lf 102815008792731) (lf 1135012668542779456) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524441) (lf 7084333436405832597532) (lf 12416524441) (lf 12416524441)) (node (lf 135255904018598) (lf 98415686418444) (lf 135255904018598) (lf 135255904018598)) (node (lf 3162383) (lf 8781713105571002810380) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 13423018008) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 8855274917277769089064) (lf 141300197744817) (lf 141300197744817)) (node (lf 140203773452463) (lf 1071955128611618852) (lf 140203773452463) (lf 140203773452463)) (node (lf 3162443) (lf 6493992588950267789338) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122437) (lf 16913031292) (lf 8117360116132747804708) (lf 1122437)) (node (lf 59926672416805) (lf 126456320278586) (lf 59926672416805) (lf 59926672416805)) (node (lf 8120868889) (lf 9372062976718496792620) (lf 8120868889) (lf 8120868889)) (node (lf 8389615675) (lf 8191047997842755108872) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 109962706640940) (lf 130855037943876) (lf 14161240211)) (node (lf 1080961229026328744) (lf 9150341748868272947224) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1144036915530088606) (lf 8855464099248444571744) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926621089889) (lf 76969840738316) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 51131384569883) (lf 1080980471888609364) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504349) (lf 9298023790048298139676) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449976939) (lf 806234502782550030) (lf 7449976939) (lf 7449976939)) (node (lf 3178785) (lf 990869989521358862) (lf 3178785) (lf 3178785))) (node (node (lf 125906229436579) (lf 125354795368476) (lf 125906229436579) (lf 125906229436579)) (node (lf 1459221259480481796) (lf 1144024267790204968) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 141303419363565) (lf 107764152565820) (lf 141303419363565) (lf 141303419363565)) (node (lf 3211615) (lf 1062934181703024666) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10134610055) (lf 1134990678310223896) (lf 130852890460196) (lf 10134610055)) (node (lf 129753983254668) (lf 15436677222) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698569883) (lf 9371981913024715604014) (lf 14698569883) (lf 14698569883)) (node (lf 68727329366109) (lf 8781388844198808289288) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 954848893111255172) (lf 1008913530592428078) (lf 129757271130206) (lf 954848893111255172)) (node (lf 16443154597) (lf 8265105198911463276568) (lf 16443154597) (lf 16443154597)) (node (lf 140752589668572) (lf 9150666050922397696102) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224751857) (lf 9445471633052583362572) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 52229017165839) (lf 1117015862219309152) (lf 52229017165839) (lf 52229017165839)) (node (lf 95509714830349899919622172) (lf 9150666010240467468316) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13429788193594314408036) (lf 1112479278249050138) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440943) (lf 882783596854083598) (lf 3440943) (lf 3440943))) (node (node (lf 11342766243) (lf 94569274638376) (lf 11342766243) (lf 11342766243)) (node (lf 876635) (lf 9298194933431208296488) (lf 876635) (lf 876635)) (node (lf 2007219) (lf 14765416540) (lf 2007219) (lf 2007219)) (node (lf 3391859) (lf 9445723842328297963546) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548871) (lf 13087522846) (lf 107756703416352) (lf 548871)) (node (lf 101716705222821) (lf 116559775957036) (lf 101716705222821) (lf 101716705222821)) (node (lf 14698602707) (lf 9150422824656682041388) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 1153051258992459884) (lf 16712114405) (lf 16712114405))) (node (node (lf 900812294652502148) (lf 810734803673841694) (lf 120958090969136) (lf 900812294652502148)) (node (lf 1071953480082833550) (lf 131956697071716) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709890928797) (lf 9298167925027583557696) (lf 123709890928797) (lf 123709890928797)) (node (lf 115457138711701987074490430) (lf 122054918258696) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3825410057) (lf 109964048818240) (lf 3825410057) (lf 3825410057)) (node (lf 3825639449) (lf 8855193845887406506012) (lf 3825639449) (lf 3825639449)) (node (lf 130307497435301) (lf 1112519958971924488) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178761) (lf 120955675049996) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293663) (lf 1144046259834699888) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325151) (lf 8412490009113151242280) (lf 17114325151) (lf 17114325151)) (node (lf 1957999) (lf 140754065293344) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 8781713106670514438158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 14362894422) (lf 17180917792) (lf 1335443)) (node (lf 3288703013) (lf 102266661453876) (lf 3288703013) (lf 3288703013)) (node (lf 135254830145746) (lf 8265105209906579554348) (lf 135254830145746) (lf 135254830145746)) (node (lf 2023639) (lf 639585917903945736) (lf 2023639) (lf 2023639))) (node (node (lf 1216014783430647814) (lf 878307491728326696) (lf 14898937916) (lf 1216014783430647814)) (node (lf 11216124835161333661736) (lf 7084252369413516525592) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123710025195735) (lf 1117019164847833190) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023841345) (lf 693631310576697356) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 120409073901723) (lf 116561655914580) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 7084387479601361141788) (lf 1531963) (lf 1531963)) (node (lf 6913040425) (lf 12013633548) (lf 6913040425) (lf 6913040425)) (node (lf 3293455) (lf 6051225688587089690638) (lf 3293455) (lf 3293455))) (node (node (lf 29140078370853) (lf 126454038577176) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441922744) (lf 7896071247040891846696) (lf 140750441922744) (lf 140750441922744)) (node (lf 1144046262788341934) (lf 1112496871911751728) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3293515) (lf 8781388854094412939290) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074117765) (lf 711652313336627224) (lf 882795691481989156) (lf 11074117765)) (node (lf 33538124849165) (lf 13423345728) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794139) (lf 7084387489496965791790) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 792708304429383688) (lf 16980599003) (lf 16980599003))) (node (node (lf 12147990675) (lf 1008900883859898412) (lf 8781641078763290329156) (lf 12147990675)) (node (lf 434227) (lf 8264916047727113371672) (lf 434227) (lf 434227)) (node (lf 53332690051105) (lf 9150666047623862812768) (lf 53332690051105) (lf 53332690051105)) (node (lf 116061638510497148659695712) (lf 999876089398689804) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 51131384569869) (lf 1008923973604081750) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 8412670146501176623132) (lf 68723570860061) (lf 68723570860061)) (node (lf 1007723) (lf 1112485874513608718) (lf 1007723) (lf 1007723)) (node (lf 3326241) (lf 738668408241160206) (lf 3326241) (lf 3326241))) (node (node (lf 99517413499013) (lf 92369580261406) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571875973) (lf 8265105207707556298792) (lf 125907571875973) (lf 125907571875973)) (node (lf 141303419363505) (lf 120958292295740) (lf 141303419363505) (lf 141303419363505)) (node (lf 3162467) (lf 8191237158922709663770) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1188963496369373188) (lf 878304192388087836) (lf 8781641061171104284708) (lf 1188963496369373188)) (node (lf 7449485359) (lf 17047289982) (lf 7449485359) (lf 7449485359)) (node (lf 68725987057755) (lf 9298023803242437673012) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 8117360100739585015816) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 954862087519273092) (lf 1135002772938129454) (lf 140753327095916) (lf 954862087519273092)) (node (lf 1564857) (lf 9371954879332323426328) (lf 1564857) (lf 1564857)) (node (lf 15772459235) (lf 9372081028500401651824) (lf 15772459235) (lf 15772459235)) (node (lf 141304224686273) (lf 8117360102938608271372) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 87421577519247) (lf 1144037459983581280) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 9372062967922403770396) (lf 4362592315) (lf 4362592315)) (node (lf 13429788193594314358828) (lf 16576380960) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3309873) (lf 1071934784022216718) (lf 3309873) (lf 3309873))) (node (node (lf 11745419427) (lf 105564391079976) (lf 11745419427) (lf 11745419427)) (node (lf 1925339) (lf 9298275998224501112872) (lf 1925339) (lf 1925339)) (node (lf 2023603) (lf 15839158380) (lf 2023603) (lf 2023603)) (node (lf 3219847) (lf 9445795899922336022554) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 11677491246) (lf 129749620326432) (lf 1106053)) (node (lf 6789194545579406164104) (lf 131952938975276) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1744981) (lf 9150449846254446313516) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 6051162634893771505672) (lf 16980549845) (lf 16980549845))) (node (node (lf 1155085) (lf 109961767116830) (lf 140749300564016) (lf 1155085)) (node (lf 1450033) (lf 131956831289446) (lf 1450033) (lf 1450033)) (node (lf 1008927827197329564) (lf 9150666030031676768320) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304358756543) (lf 8191345235418162102280) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 32437673631771) (lf 1008911878976176192) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639513) (lf 6862963500321660567580) (lf 8120639513) (lf 8120639513)) (node (lf 1062975421309026468) (lf 806229005090111500) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293449) (lf 140746884644876) (lf 3293449) (lf 3293449))) (node (node (lf 10625612834976808796184) (lf 1144050657881211000) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738222010417) (lf 9371720700947792756776) (lf 35738222010417) (lf 35738222010417)) (node (lf 110620845065368920025317422) (lf 882803944261713956) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3522881) (lf 84666422132762) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 15302418532) (lf 1153042459476590624) (lf 1089541)) (node (lf 4094009381) (lf 125356405981236) (lf 4094009381) (lf 4094009381)) (node (lf 6510272597) (lf 9371954890327439704108) (lf 6510272597) (lf 6510272597)) (node (lf 991289) (lf 8781289765007005958152) (lf 991289) (lf 991289))) (node (node (lf 86871016292486) (lf 1035935127954047016) (lf 999920069864292412) (lf 86871016292486)) (node (lf 106114751783081) (lf 9150287705672744402968) (lf 106114751783081) (lf 106114751783081)) (node (lf 123710025162911) (lf 8265105231896812109908) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023743041) (lf 84671790792716) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8043618171440365453450) (lf 131954818703472) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 137451705688242) (lf 8412553052910864777244) (lf 137451705688242) (lf 137451705688242)) (node (lf 8121098341) (lf 999897532962947084) (lf 8121098341) (lf 8121098341)) (node (lf 3244315) (lf 84671925010446) (lf 3244315) (lf 3244315))) (node (node (lf 88253503491431971867082756) (lf 86871887822876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 9371810772940340330536) (lf 565315) (lf 565315)) (node (lf 62129856946225) (lf 16577331248) (lf 62129856946225) (lf 62129856946225)) (node (lf 3277145) (lf 8117360110635189665818) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221798021) (lf 963853892469833752) (lf 1071946878650122276) (lf 13221798021)) (node (lf 97318390243469) (lf 125357211287616) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376087579) (lf 1008916279371497518) (lf 6376087579) (lf 6376087579)) (node (lf 17114816699) (lf 1062924286098145288) (lf 17114816699) (lf 17114816699))) (node (node (lf 12147990681) (lf 1080971124496269356) (lf 9445732872617296904260) (lf 12147990681)) (node (lf 1532083) (lf 8264979098121896673304) (lf 1532083) (lf 1532083)) (node (lf 8657838173) (lf 9372081019704308629600) (lf 8657838173) (lf 8657838173)) (node (lf 141304359002337) (lf 6493992581253686394892) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14832345243) (lf 1117010364661170262) (lf 14832345243) (lf 14832345243)) (node (lf 35738221912093) (lf 9371909845535072895004) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040943843) (lf 9530433550) (lf 16040943843) (lf 16040943843)) (node (lf 3309861) (lf 8781388847497343172622) (lf 3309861) (lf 3309861))) (node (node (lf 8412526040113757855906) (lf 13423067166) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670170696942895236) (lf 9298167911833444024360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175177905) (lf 13154803780) (lf 16175177905) (lf 16175177905)) (node (lf 3244397) (lf 120956614574106) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1188972293469052932) (lf 954848892238331932) (lf 9445795905419894161444) (lf 1188972293469052932)) (node (lf 4228243471) (lf 136353669906516) (lf 4228243471) (lf 4228243471)) (node (lf 68725718556701) (lf 9298023806540972556346) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653533) (lf 882780298319200264) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10268893331) (lf 1080971125033140276) (lf 8781713149551467921500) (lf 10268893331)) (node (lf 1564851) (lf 9150620972045170425880) (lf 1564851) (lf 1564851)) (node (lf 15772442787) (lf 806234502379896840) (lf 15772442787) (lf 15772442787)) (node (lf 141303956119745) (lf 9445525676248111906828) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 122606218043535) (lf 1080989267981631588) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 900814494077648926) (lf 4228341807) (lf 4228341807)) (node (lf 139104127639781) (lf 135802839924768) (lf 139104127639781) (lf 139104127639781)) (node (lf 3424565) (lf 8707745986390446866446) (lf 3424565) (lf 3424565))) (node (node (lf 15503515783) (lf 123156577386536) (lf 15503515783) (lf 15503515783)) (node (lf 7449862223) (lf 900815594528817196) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 16577839214) (lf 1859795) (lf 1859795)) (node (lf 3359103) (lf 882795691481792544) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 12483387450) (lf 999906875724562464) (lf 1597573)) (node (lf 828759099802173576) (lf 105564793733166) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14295916741) (lf 963880282963492908) (lf 14295916741) (lf 14295916741)) (node (lf 16443416757) (lf 76974940848136) (lf 16443416757) (lf 16443416757))) (node (node (lf 1206988891270258692) (lf 1080950781316562974) (lf 8707863098672456384560) (lf 1206988891270258692)) (node (lf 62125695688745) (lf 136355548954736) (lf 62125695688745) (lf 62125695688745)) (node (lf 1826911) (lf 1117009269243183188) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 8707863076682223829000) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10404369013426501156891) (lf 1080969473014235200) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622837) (lf 8412490002516081475612) (lf 16711622837) (lf 16711622837)) (node (lf 1892455) (lf 806234502648332300) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 9445723834631716569100) (lf 3244301) (lf 3244301))) (node (node (lf 10625756967207516225560) (lf 86871619387416) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862469153) (lf 9150368779262130241576) (lf 70922862469153) (lf 70922862469153)) (node (lf 140203907735783) (lf 1112510065246175268) (lf 140203907735783) (lf 140203907735783)) (node (lf 3227973) (lf 999883785980084250) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 16107724912) (lf 1153051255569743904) (lf 2483134469)) (node (lf 7315365933) (lf 105565599039546) (lf 7315365933) (lf 7315365933)) (node (lf 6510272537) (lf 9371972904725949218860) (lf 6510272537) (lf 6510272537)) (node (lf 136905708437688) (lf 693629113432489992) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1204243) (lf 1144021519011135528) (lf 1071986461069115452) (lf 1204243)) (node (lf 132503030833321) (lf 8264898033328603856920) (lf 132503030833321) (lf 132503030833321)) (node (lf 1144037465621479638) (lf 9298194957620464107604) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70926889590849) (lf 8781343810401557757964) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 33537319477275) (lf 139651400097918) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026797) (lf 9371783744745506291740) (lf 35738222026797) (lf 35738222026797)) (node (lf 1621361844068073572) (lf 1112519959240359948) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3375389) (lf 792711602964267022) (lf 3375389) (lf 3375389))) (node (node (lf 99517145063587) (lf 13423050780) (lf 99517145063587) (lf 99517145063587)) (node (lf 1859779) (lf 1035937876733116456) (lf 1859779) (lf 1859779)) (node (lf 8657969261) (lf 1112518862144634928) (lf 8657969261) (lf 8657969261)) (node (lf 3277149) (lf 9445525683944693301274) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2617319431) (lf 1035935126880305176) (lf 8707745998485074772004) (lf 2617319431)) (node (lf 96768634421388) (lf 139650862661696) (lf 96768634421388) (lf 96768634421388)) (node (lf 14832853147) (lf 8855446057362144362542) (lf 14832853147) (lf 14832853147)) (node (lf 2072701) (lf 90169080578056) (lf 2072701) (lf 2072701))) (node (node (lf 14295670937) (lf 1144021519279570988) (lf 122060555403356) (lf 14295670937)) (node (lf 11363464596172608782372) (lf 1117002668952191000) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 15101321437) (lf 9371981942711529554020) (lf 15101321437) (lf 15101321437)) (node (lf 141304358969537) (lf 8117306059743079727116) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1302559) (lf 1026943873429831776) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 8486529180390187106332) (lf 68723570810925) (lf 68723570810925)) (node (lf 68727060930667) (lf 1071955127135223822) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244331) (lf 8191147080333092323342) (lf 3244331) (lf 3244331))) (node (node (lf 8412526040113757855876) (lf 131951999451166) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745551) (lf 9150611973642008690728) (lf 745551) (lf 745551)) (node (lf 2023669) (lf 1062957276212330564) (lf 2023669) (lf 2023669)) (node (lf 3162479) (lf 140747824168986) (lf 3162479) (lf 3162479)))) (node (node (node (lf 92919001325701) (lf 1035913685531148316) (lf 1062946276330930224) (lf 92919001325701)) (node (lf 131403519221927) (lf 131955757547606) (lf 131403519221927) (lf 131403519221927)) (node (lf 12839492372788973043740) (lf 8486529196882861523002) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609606975708) (lf 1062924286098374664) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10671546515) (lf 878307492936286266) (lf 9445804944504986124382) (lf 10671546515)) (node (lf 1564823) (lf 8264852999531353325596) (lf 1564823) (lf 1564823)) (node (lf 7315693605) (lf 135798813327368) (lf 7315693605) (lf 7315693605)) (node (lf 9482770506747171569856) (lf 1062926485121630220) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 999903581552459926) (lf 1080990367493259366) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 9371720695450234617886) (lf 12953575599) (lf 12953575599)) (node (lf 132507057823917) (lf 135804450734112) (lf 132507057823917) (lf 132507057823917)) (node (lf 3424567) (lf 122055320911886) (lf 3424567) (lf 3424567))) (node (node (lf 26940786647049) (lf 136350717116456) (lf 26940786647049) (lf 26940786647049)) (node (lf 16107962568) (lf 9150368781461153497132) (lf 16107962568) (lf 16107962568)) (node (lf 2007157) (lf 1112511168515915868) (lf 2007157) (lf 2007157)) (node (lf 3539327) (lf 1062939679260966944) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 548869) (lf 10470121500) (lf 999895880608120864) (lf 548869)) (node (lf 97318121824421) (lf 102266124582956) (lf 97318121824421) (lf 97318121824421)) (node (lf 5839167571) (lf 7084387488397454164012) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 1112518865231642718) (lf 8389566517) (lf 8389566517))) (node (node (lf 900812293645844612) (lf 756691608145297438) (lf 8707746005082144538672) (lf 900812293645844612)) (node (lf 131404458745999) (lf 138553498501216) (lf 131404458745999) (lf 131404458745999)) (node (lf 139103053766869) (lf 1135017070146060352) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023726687) (lf 8707745983091911983112) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1253401) (lf 1116994971498381370) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 7822176177757792567324) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 125909316706469) (lf 1112511162878771208) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 8707745985290935238668) (lf 3318163) (lf 3318163))) (node (node (lf 53328528793629) (lf 1117024662070427760) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325179) (lf 7084324435803647606824) (lf 17114325179) (lf 17114325179)) (node (lf 1135039063399415980) (lf 130853897093152) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3277117) (lf 8781641049076476379150) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1204363) (lf 1638595) (lf 14898937888) (lf 1204363)) (node (lf 1342130966965370924) (lf 131953073193006) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1098999269653364932) (lf 8265096202707324796972) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2040055) (lf 639585916024897544) (lf 2040055) (lf 2040055))) (node (node (lf 1171471) (lf 1144001176099864606) (lf 1071964470836232252) (lf 1171471)) (node (lf 91882494649641645491191848) (lf 139654889193596) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 105784551419033653416149022) (lf 1080989268317175908) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841401) (lf 9445804897225986129928) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 120407194837147) (lf 1135014321366990912) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622825) (lf 6862999529118679597084) (lf 16711622825) (lf 16711622825)) (node (lf 1108016365720846502) (lf 135799081762828) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211535) (lf 9445795892225754628108) (lf 3211535) (lf 3211535))) (node (node (lf 15235063971) (lf 116558433779736) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 9297996775047603634216) (lf 141300197695665) (lf 141300197695665)) (node (lf 1144046262788374758) (lf 1153019921904435236) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3195211) (lf 738675005310926874) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 17046790270) (lf 8191147092427720228900) (lf 11074084997)) (node (lf 33538393350157) (lf 131953878499386) (lf 33538393350157) (lf 33538393350157)) (node (lf 8120967193) (lf 9372080991117006307372) (lf 8120967193) (lf 8120967193)) (node (lf 8523833403) (lf 8707556831907562078216) (lf 8523833403) (lf 8523833403))) (node (node (lf 10537345171) (lf 109964250415148) (lf 140750642741316) (lf 10537345171)) (node (lf 1080969475564880044) (lf 6420241640352802766872) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1843297) (lf 9150612004428334268512) (lf 1843297) (lf 1843297)) (node (lf 70926621089857) (lf 882782497342226444) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 33537319477261) (lf 1117009265149542484) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860085) (lf 963880281889751068) (lf 68723570860085) (lf 68723570860085)) (node (lf 893035) (lf 792711603165724686) (lf 893035) (lf 893035)) (node (lf 3211553) (lf 1062927584633028622) (lf 3211553) (lf 3211553))) (node (node (lf 95119098552453) (lf 126454307012636) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940565910645915652) (lf 7896161319033439420456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194349) (lf 135802839924796) (lf 16175194349) (lf 16175194349)) (node (lf 3318163) (lf 1071941381091983386) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 711654512359882780) (lf 140748495257636) (lf 11208351879)) (node (lf 1062946280693858444) (lf 16107765872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16846119067) (lf 9298276001523035996206) (lf 16846119067) (lf 16846119067)) (node (lf 68727329235005) (lf 9445471630853560107016) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 954862087519273106) (lf 1080971124630487086) (lf 130856782774366) (lf 954862087519273106)) (node (lf 1098979476296319140) (lf 9150548914451132366872) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6913040483) (lf 9372081023002843512934) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751841) (lf 792710504258076684) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 52228882915343) (lf 1117015865977405536) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714816837451367415836) (lf 9298239962830412316700) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13429734148749317144620) (lf 1112485875318915098) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178801) (lf 9529950222) (lf 3178801) (lf 3178801))) (node (node (lf 11745435815) (lf 95668786282536) (lf 11745435815) (lf 11745435815)) (node (lf 1486246157188972610) (lf 9371981909726180720680) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2056439) (lf 16577691740) (lf 2056439) (lf 2056439)) (node (lf 3252619) (lf 8707863086577828479002) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 13087604776) (lf 491552) (lf 286739)) (node (lf 97318121808009) (lf 117659287601196) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430134419) (lf 9297996777246626889772) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 1153052358504087662) (lf 16712114389) (lf 16712114389))) (node (node (lf 1155211) (lf 837756401438113822) (lf 122057602613296) (lf 1155211)) (node (lf 1071961176731410574) (lf 136354743648356) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 139103322218653) (lf 9371954901322555981888) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358985967) (lf 129751499767816) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10268893321) (lf 109964250579008) (lf 10268893321) (lf 10268893321)) (node (lf 4362543145) (lf 9150341751067296202780) (lf 4362543145) (lf 4362543145)) (node (lf 134705543946405) (lf 1153019920025387016) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211529) (lf 122055186694156) (lf 3211529) (lf 3211529))) (node (node (lf 35736342732825) (lf 1135043454868357240) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581121) (lf 8486276985408123666472) (lf 1581121) (lf 1581121)) (node (lf 69826572574823) (lf 806241101328810020) (lf 69826572574823) (lf 69826572574823)) (node (lf 3375425) (lf 9445795893325266255886) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 15033524320) (lf 999920069864292384) (lf 1597587)) (node (lf 4094042157) (lf 105565196386356) (lf 4094042157) (lf 4094042157)) (node (lf 1108007568553951382) (lf 8855401020266358947884) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 7231763262812585050120) (lf 2039929) (lf 2039929))) (node (node (lf 1216014783430770703) (lf 109964250382376) (lf 15838576700) (lf 1216014783430770703)) (node (lf 97318524526761) (lf 8264843990133075312664) (lf 97318524526761) (lf 97318524526761)) (node (lf 140202833862875) (lf 1117024662405972080) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023808625) (lf 6493947545257412608012) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 6862900449933387776138) (lf 117661167542358) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094124059) (lf 7822257242551085383708) (lf 4094124059) (lf 4094124059)) (node (lf 8121098343) (lf 16577036300) (lf 8121098343) (lf 8121098343)) (node (lf 3326223) (lf 6493947546356924235790) (lf 3326223) (lf 3326223))) (node (node (lf 55528357437477) (lf 131951596797976) (lf 55528357437477) (lf 55528357437477)) (node (lf 140750441922736) (lf 8265006128515753967656) (lf 140750441922736) (lf 140750441922736)) (node (lf 1974385) (lf 11811577904) (lf 1974385) (lf 1974385)) (node (lf 3342667) (lf 9445471640749164757018) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 864774700667502616) (lf 11006345252) (lf 13221601413)) (node (lf 59927477723173) (lf 116561118134336) (lf 59927477723173) (lf 59927477723173)) (node (lf 6376104027) (lf 9297996778346138517550) (lf 6376104027) (lf 6376104027)) (node (lf 16980598971) (lf 74770817482760) (lf 16980598971) (lf 16980598971))) (node (node (lf 14295474323) (lf 1008913530458210348) (lf 9445723865418042146884) (lf 14295474323)) (node (lf 483379) (lf 8855211858086892765208) (lf 483379) (lf 483379)) (node (lf 8657838175) (lf 9298240000213807661152) (lf 8657838175) (lf 8657838175)) (node (lf 116061638510494949099438144) (lf 1062926485121400844) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 10478164998020239958042) (lf 1008923977362178134) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738221977645) (lf 8486457122796149047324) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040960235) (lf 98415820636174) (lf 16040960235) (lf 16040960235)) (node (lf 3178789) (lf 90169483231246) (lf 3178789) (lf 3178789))) (node (node (lf 125906229502117) (lf 94568603549726) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404162) (lf 9150548923247225389096) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16175194289) (lf 135804450734140) (lf 16175194289) (lf 16175194289)) (node (lf 3309929) (lf 8707745992987516633114) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1188972292462395396) (lf 878307490923020316) (lf 9445723847825856102436) (lf 1188972292462395396)) (node (lf 26941189316623) (lf 123159530176596) (lf 26941189316623) (lf 26941189316623)) (node (lf 68725987057749) (lf 9298185932829023305780) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768221) (lf 8191147077034557440008) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 2080579607) (lf 1135014320159031342) (lf 140753461313646) (lf 2080579607)) (node (lf 1515687) (lf 8486529178191163850776) (lf 1515687) (lf 1515687)) (node (lf 15369789603) (lf 806221308240166920) (lf 15369789603) (lf 15369789603)) (node (lf 141304224555201) (lf 8191147079233580695564) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 105014032031887) (lf 1144037459110920259) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592303) (lf 9372080982320913285148) (lf 4362592303) (lf 4362592303)) (node (lf 132507057873125) (lf 107756703342624) (lf 132507057873125) (lf 132507057873125)) (node (lf 3326257) (lf 107761669537806) (lf 3326257) (lf 3326257))) (node (node (lf 15503515811) (lf 13423149096) (lf 15503515811) (lf 15503515811)) (node (lf 1794187) (lf 9372062974519473537064) (lf 1794187) (lf 1794187)) (node (lf 2056419) (lf 15972810803) (lf 2056419) (lf 2056419)) (node (lf 3391869) (lf 9445804907121590779930) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 13087653934) (lf 130849266171936) (lf 1138821)) (node (lf 828759099802173604) (lf 136350985551916) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6241820741) (lf 9298023798844391161900) (lf 6241820741) (lf 6241820741)) (node (lf 16980549813) (lf 6493884492663606050824) (lf 16980549813) (lf 16980549813))) (node (node (lf 147336437276676) (lf 963857191004717086) (lf 8191345257408394657840) (lf 147336437276676)) (node (lf 26941189365801) (lf 136354877866086) (lf 26941189365801) (lf 26941189365801)) (node (lf 1135030266232520860) (lf 9298239982621621616704) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 140204578824415) (lf 8707854069482969071624) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 50031738724379) (lf 1008913531800387648) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 7084324429206577840156) (lf 12953526453) (lf 12953526453)) (node (lf 1099004218327990436) (lf 1112473779751305228) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3326217) (lf 8191345237617185357836) (lf 3326217) (lf 3326217))) (node (node (lf 10625756950164884652056) (lf 1144052853146370172) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221944865) (lf 900815594260381736) (lf 35738221944865) (lf 35738221944865)) (node (lf 110621361578709332567638062) (lf 12013830180) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3547567) (lf 882790193923620890) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 15436177510) (lf 1062971565098647584) (lf 872488965)) (node (lf 3020201997) (lf 131953475846196) (lf 3020201997) (lf 3020201997)) (node (lf 8120885333) (lf 8486529189186280128556) (lf 8120885333) (lf 8120885333)) (node (lf 140754200477940) (lf 9445372551661757775880) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 95667109314694) (lf 1080971124227833896) (lf 1062970465587003452) (lf 95667109314694)) (node (lf 132503030849705) (lf 6346436649659320827928) (lf 132503030849705) (lf 132503030849705)) (node (lf 140202833862815) (lf 9150548947436481200212) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023611969) (lf 8117261023746805940236) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8043618172539877081226) (lf 136352864755832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004372998078618) (lf 8855274910680699322396) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7584129065) (lf 1112511163147206668) (lf 7584129065) (lf 7584129065)) (node (lf 3277083) (lf 8117261024846317568014) (lf 3277083) (lf 3277083))) (node (node (lf 88255274378863047984037892) (lf 92369446043676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 811075) (lf 954873083440300072) (lf 811075) (lf 811075)) (node (lf 8657969263) (lf 990890336124108848) (lf 8657969263) (lf 8657969263)) (node (lf 3178845) (lf 8191147086930162090010) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1105927) (lf 963877532842246168) (lf 107763145932836) (lf 1105927)) (node (lf 130304007577765) (lf 131954281152576) (lf 130304007577765) (lf 130304007577765)) (node (lf 14967087323) (lf 1026930677881012270) (lf 14967087323) (lf 14967087323)) (node (lf 16846250171) (lf 6493992579054663139336) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295474329) (lf 1116987274916986924) (lf 8781713136357328388164) (lf 14295474329)) (node (lf 1466531) (lf 900825488791437336) (lf 1466531) (lf 1466531)) (node (lf 6510321697) (lf 8855473108646722584676) (lf 6510321697) (lf 6510321697)) (node (lf 141304359002305) (lf 738667308729532428) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 121506572230797) (lf 1117010368419266646) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311917) (lf 8486511165991677591580) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846282987) (lf 16577052686) (lf 16846282987) (lf 16846282987)) (node (lf 3326245) (lf 7231916388498450808846) (lf 3326245) (lf 3326245))) (node (node (lf 8412490009117514285188) (lf 117658348077086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 9371954888128416448552) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17248952497) (lf 16577495108) (lf 17248952497) (lf 17248952497)) (node (lf 3260781) (lf 122056126218266) (lf 3260781) (lf 3260781)))) (node (node (node (lf 92919001325703) (lf 954870333855924252) (lf 9445804912619148918820) (lf 92919001325703)) (node (lf 7449468943) (lf 138552693194836) (lf 7449468943) (lf 7449468943)) (node (lf 12839492374438441861204) (lf 963880283903017018) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664527069) (lf 9127297032) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10671562903) (lf 1116999922052169780) (lf 9445795936206219739228) (lf 10671562903)) (node (lf 1466535) (lf 9150666008041444212760) (lf 1466535) (lf 1466535)) (node (lf 8634112179769926238370) (lf 1112479277041090568) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141303419248833) (lf 882782497342455820) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 122608365592719) (lf 1117018065000661092) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 7895981169550786134046) (lf 4228341791) (lf 4228341791)) (node (lf 130307900350637) (lf 1466400) (lf 130307900350637) (lf 130307900350637)) (node (lf 3522869) (lf 8781532962685419290638) (lf 3522869) (lf 3522869))) (node (node (lf 8486285992611741450374) (lf 125355600674856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989263) (lf 7895990184446622285868) (lf 6375989263) (lf 6375989263)) (node (lf 1859763) (lf 17181335680) (lf 1859763) (lf 1859763)) (node (lf 3383707) (lf 11006148640) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 13087752250) (lf 1062957271447273504) (lf 1138823)) (node (lf 828759099802157192) (lf 13423198254) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 134705007206597) (lf 1026930677746794540) (lf 134705007206597) (lf 134705007206597)) (node (lf 991351) (lf 8117197971152999383048) (lf 991351) (lf 991351))) (node (node (lf 774704907278172292) (lf 1080971123556745246) (lf 8781650074967428808752) (lf 774704907278172292)) (node (lf 62126769446959) (lf 138554572243056) (lf 62126769446959) (lf 62126769446959)) (node (lf 69825498701911) (lf 1008923977697722454) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099733975230) (lf 8781650052977196253192) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10404369013426366930962) (lf 1080971125838446656) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953526441) (lf 8486276978811053899804) (lf 12953526441) (lf 12953526441)) (node (lf 135255904018658) (lf 1112479277309526028) (lf 135255904018658) (lf 135255904018658)) (node (lf 3260685) (lf 8707863078881247084556) (lf 3260685) (lf 3260685))) (node (node (lf 10625756967207516209176) (lf 92369177608216) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96716463925156082222497824) (lf 9297942731852075089960) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 132507192058031) (lf 999897534573559844) (lf 132507192058031) (lf 132507192058031)) (node (lf 3260741) (lf 1062934181702795290) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630618117) (lf 16644137080) (lf 1153052355081388064) (lf 4630618117)) (node (lf 7315234829) (lf 116560715481146) (lf 7315234829) (lf 7315234829)) (node (lf 8120885273) (lf 9150666019036560490540) (lf 8120885273) (lf 8120885273)) (node (lf 140754200477880) (lf 7231817306008113594376) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1237139) (lf 837764093187670060) (lf 120959433146436) (lf 1237139)) (node (lf 132504104607917) (lf 8412471985918548705304) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008928926708973726) (lf 9150593984532266614870) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70926889525345) (lf 9445426597056309575692) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 51129505521691) (lf 963886881576763476) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026781) (lf 8265006121918684200988) (lf 35738222026781) (lf 35738222026781)) (node (lf 1621361844068073512) (lf 1153019920293822476) (lf 1621361844068073512) (lf 1621361844068073512)) (node (lf 3490077) (lf 78069352366094) (lf 3490077) (lf 3490077))) (node (node (lf 125905424130211) (lf 116558702215196) (lf 125905424130211) (lf 125905424130211)) (node (lf 1613893) (lf 1080973873006903336) (lf 1613893) (lf 1613893)) (node (lf 7584194609) (lf 1071955129416925232) (lf 7584194609) (lf 7584194609)) (node (lf 3293533) (lf 882790193923850266) (lf 3293533) (lf 3293533)))) (node (node (node (lf 9597689991) (lf 1080971123154092056) (lf 120957285662756) (lf 9597689991)) (node (lf 129754184655012) (lf 14362935382) (lf 129754184655012) (lf 129754184655012)) (node (lf 14967070931) (lf 8486529190285791756334) (lf 14967070931) (lf 14967070931)) (node (lf 70926889492573) (lf 8117306057544056471560) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12147990661) (lf 864786795295408174) (lf 129757136912476) (lf 12147990661)) (node (lf 93091568025198314593337380) (lf 7896161310237346398232) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 141302345490653) (lf 9150666049822886068324) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358904033) (lf 8191093036038052151308) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 18144022454287) (lf 1035951072684589152) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810909) (lf 9298185919634883772444) (lf 68723570810909) (lf 68723570810909)) (node (lf 68727060930661) (lf 1153019920428040206) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260715) (lf 8707655914397899292686) (lf 3260715) (lf 3260715))) (node (node (lf 3154452519) (lf 136350046027806) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 9371972902526925963304) (lf 876623) (lf 876623)) (node (lf 2056437) (lf 1071964475467087940) (lf 2056437) (lf 2056437)) (node (lf 3211631) (lf 8191345245313766752282) (lf 3211631) (lf 3211631)))) (node (node (node (lf 110511187370117) (lf 1080971123422527516) (lf 1153018270220517424) (lf 110511187370117)) (node (lf 105015240155279) (lf 139652339056726) (lf 105015240155279) (lf 105015240155279)) (node (lf 12839492374438441811996) (lf 9298185936127558189114) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153060609606910172) (lf 1071931485487333384) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429642899) (lf 109964250529850) (lf 9445804952201567518828) (lf 14429642899)) (node (lf 2023615) (lf 9371657643955939688476) (lf 2023615) (lf 2023615)) (node (lf 6778560549) (lf 882803942382665736) (lf 6778560549) (lf 6778560549)) (node (lf 9482770506746634698944) (lf 1071933684510588940) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 999903581552459918) (lf 1117019164512288870) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 6862972508620426952734) (lf 12953575583) (lf 12953575583)) (node (lf 139104396091565) (lf 122057803939872) (lf 139104396091565) (lf 139104396091565)) (node (lf 3506487) (lf 129751902421006) (lf 3506487) (lf 3506487))) (node (node (lf 3288670245) (lf 138549740404776) (lf 3288670245) (lf 3288670245)) (node (lf 1835208) (lf 9371729710346070769708) (lf 1835208) (lf 1835208)) (node (lf 8389599349) (lf 1112518865097424988) (lf 8389599349) (lf 8389599349)) (node (lf 3178881) (lf 1153011673150554144) (lf 3178881) (lf 3178881)))))))
set_option maxRecDepth 524288 in
private def p34996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9cc3568777239a211a3bbc31504e61b043fd8794862b1fec18a8093011e024435284e102f6370c3bb88a7110e22241d0835902b6219a444c093012213840bd830b06260c4444688a1109a18445d548878c861884049809109c205ec6e186a50f1e1fdc3fa86890b1a0a3444585910f2b22741fd88948eef370c352808f0eee1b7c36d888f113a22843228341062617fc1d087950f2e1fcc335853b0a6a156c2b08887113622240e482609b870db41b9888f0eee229a6e0c13b027e3bb240cc78f10271fdc3fa47fb8d1a138413986c1107618e61fd8824862b137418a868d09c618e2346c09301221a347db815f1eb91a36049809102c20594797463984e61ab435e88a7114218a48b291e8862b024c04884dd02f50c3631383270c7109d622a8167023509ce0488f631b8637040498fbd101641fc8f6881304ea09cc13b8ef5100e47340bd8847093a12d4346882b0fea1fec3fb87e90f1e1df48fd880301e20ba418a830d107e46b440c51fb8126024407b80d502f220641c2837f103a4404410479b8fda1e6a8f6cfbd1016402e049809123d93ef60498fbd01223d8c0af900aa0ff0244049907f104247e61bf83b105e205e283fc0912016024c0bd8fbd07de12ec25e810302f20e1440e832f20fd47de88a8718a3e30ed401f91f1012d47d620484309deb024c7de808f1dea050483f51f3876a02648f8c3c323df1c8c3c687a2a3db0e24144830102f1470e04891c295c71e543cb87f28977024c0158029002e007c04891eb02f612ec1c6817915c620bc0c98802a3d7202c0c6882ea3d3202c0c488028eeb1fa43ba51e78fee1e0a8f2c18d1099478e0c48193113121964b4819310c9474640391d11015478630b80eaa3bf208441f86b3108d47760f58522a3b70df40f382b5051147663138638a3af189c31d51c98c2615ec33c51c58c4e0c9c31d51bf8be219f28d0c38b0b5125868d08961130a1b2448e51a1a34246fc3628914a37f1b1c3648960a2d3184c8df4ce599ca45a28b7c2e922de1d0a672d1c5239123b635e88ec8eef0e1c67247098e121dda170c2cd05c1475641086c71075474e31486490d3547460c28820a39f123c049808f02b526264c486bd0d7224724c4c9890d8e24928e6c093012212dc0bd4ce581260b5467251cb8afe19fa8e4c9290d9225b28e3c6130cf9062e0c58890a38b1ac43598914a387168414651b181260b548d851c18c9219ea8dfc57b0cf546f607b838d02f105fe07b837f02f105ee0bd82fd02fd46ee0cb91b98e3646763f68746a0270e348ce4f9da0260cbc7ce51b78c2e19f28dac7090f2946ce2758510a3630dec199519d81260244081919ca35f189c30691ab05de18e28d6c6270c220c7431c51ab89d6148a8d4c7910ee71fc43b947798caa1a7a385c70b0ef20ba28d3c1f30b3e14928d2c5f3060d468e3c7839ea34324843658964a33f467c36086a91251467e49286b5132d467625d8182a20f0b54883519b85aa18a432a85fa95a30b4c1734993931e264c3568920851f08fc2a38568851b0a3417d828e95972b442208acaa33306940fb519788ba04c2341c2d5066a179c183467f8d06177c33f519585aa193c19c51938c4e183457351918c261a048c6c5ef0a25458e16a83329767189c8c64bad8c2a1a025d5c62722c5146e31581ef09e6148228acbb3175a10dc5d543b38a2a178428d43af87660bb41d7518f976a2ebc3588bb2a31b0c9c307863ca3170bb417d821aa313325467486ad19d5461e30c8510a30b1b8c1c0869ea3070c9410e5181809a45428bfc0d722fb023c02580a08f9f0c8408943a7874e0e9418347078e0e1f3a051c08f04b60134051517ba29645e68a691778faa1e763f3879ca2eb0bec1d55173809605640505171864618fa3b2c04f07a509e613c82e90eca45be3f4877ca2d7189c8b5516d811e013c051516b864e18fa8b4c99312ca1adc49051678bbe17c4213421f84aa028a10cc21905de087a573c3270c792b8e07b80f5097e0fbc0194ae195c22b8c573843515d54596194863ea2c70ca431e4bcb95ca2f3c5e9843517952b965728bcd086e2f22572c43b08822f1a570cadf15ca10dc5704adf8876110456f5161812202da8afc1f309d614828aec60d0c6d456e01e824322b302648abc2a922ab1c6c3f68768a2a716fc8a55151811e028a8a7c7eb0eb145361da84fb00760f12382c0990e3a1c143ce83c4a29713ec2b351498e3e451e3f087bca28b0ed428080410789450e01c820100dd1d863838760a283153c1f9513f8baa100a89ec7a10eab1f1c3aa513b8b8e153c2c2475b8fda1d6a89cc2710159444e889875aa26f118c1f9510f807a443c04c51358cd215aa899c54904da089231dc60b0c7544c602081ff09fe06da897c087010a0c9410b512d8fe21f92895c7510fda1c3a894c5b50acd449e2a38566a24b0ba43b887f70ef1448e1078086a2431d643f58718a23f171c200510b871a1924885511d815a446e1ef8224a2331c6488bc7eb0e4944563f58730a2271fb439351118fb21f1c390510f836e443638e87538fce1d4a885c629096e1b5434f40d3818e034c01951098c5607ac1835107870e339632a83368b4b18a42d2852783e6149a5f1d10719ca14dc5f151078a5214b45f451058a5232ba881c1eb0a414406185833b0741071e0dd81c70065) (ReplayFast.packedGroup 6 0x297452986b114b1492e26c847aa4930b5419b524785e20ea2922c5fb23f60ef41f944318c5a0eec218524383fe0a9a920c203055948fe1cb82aa8edf1e343b75237802a48da91ec2110222020a3f2c7e50bb51e161ee8784a46b48d408f523b8096054c06080eaa473008c0eb52378046074a91ac00f045148ce00282288f0b0d9408e91150f093ef609e8fbca46313e42b3522f8fc21c4a916c03f09f61c12915c3b907ad48a626b8478a44f295c1fd8a4ca44b080c911c10b00e548860b084d1243f042c0cb521d804a0fca388c76b00eb1f9c388807380ea0004039521b882e11e290cc41723e1485e17e83a8a2e7023c8b952158e221f9c3b5520b8772482c2495213883e10648fd520d87724832908c0f70f9d483e38f8f63033d483602983d6a417107c20c91fca41312f431681030861481e3f58798a40b079c14552038f361d1a19ac2d506692d0655987cf16811cc639887eb0e8948061978af8a3ff017c8b0474d8f1a1d328fed1fb07e547d631691f4a3f7155c2aa85faa3f30e5c0cd498f931e0cbc3af8737023947b60ec82e3060d47ae1318b16a3d3115c4c491c1098147962f085ef0d01478e34885aaa3bf182c34051d58c9e0cd28e7c3bd0bf54736268810b033d46f613582aa8f5f1ebc3ac51b586420ea28cfc4cb08f5263e1ef898ea2e3453c3e8515987720f64427510f89c2100a83fc7d706ca1e1e3f08786a02709241238f109f7b0cbc1b247238f1a1c8a7b1c7e10e953bd63b482aa9b871d643f587669b831fb43dc49978c5a10c24c9d14708f5263e19782269313115c34884df098125a630a867a9243023c4904955829611ea494c0930182465a492c0911243017c05a491d806e026248ac62d0c521312488c62d0c5212f2486c2f70bee1482452c0970e321c6c3f587ed0e621c3c08d800900dd228601b806e8e6f1f8439b40898092022244ec1ff22b522563348253029a15a4447d111013522362b488878fb21efa432c2d905ae00ca430d1110ad1216601b820322b121561978a068edb1f1c3b6484f80a610841e847d98f8e1f62426c3250225211e1f684be8b3316641f9484381fe10ba3bcc629070e1de234fc6290d3d0cce327867a85cf0b54173833300a2070406080328d2b0b5434a482b8b96100a410c99310422494353892890431acc35e899690072624490898f0d8226123fdc1a3221d18f6313863c8feb02ac3e9c06d0e4b1c943d7c7eb0e191e0e761814320091dde02c873d81321c6c3f6870f00d91b7e3d783e68d2b0e14199414f8f061fdc39e814e8d1b0e041d5463f8e3a18ee03786398fce1c421b5c62722e1062e319883e830f189c31f417f82fe210c0c583af030e062c3768402830f05fc421818703161bbc3bb880a830f062c346836b100e061c446882f09be0eba1b5c68d031605fc1b5831510861b5c1d7436b82fe473c421431587de130448e84bc831705fc0c5884284e71fb43e9418b862a18e43fd818b04e6024c04883ef02f612f40818179070a0dac24e882f1042211c40e819103261884323880710061a2c3fe91b523f509ce35291d719c9062e0bf8843031618e4049809102f612d43fd83150c7609cc373883f1056200a31dc6a523ae477a0c5c315108e18e4049809101ee05e41c2881d0c8e18840bf884306d60bfc0bd849d031609cc34584df0fea22343fb88070f1e47ea0c5c6a50316477a31cc3150c722084139817f07de18ec34684c5108e1acc31691e9107e062c421463b914e229435988a10c4e062c8f44639862a0fbc44a84c10d1a47ac44844bba3520b8218ac315239a227218ac4bb0c7247340bf83150daa138434688a4862b05fc42182730c52062c18a91d5107d18e6201831582fe024c04883150da61b7c4928969031a21948de88a4897747a441043158c7209cc26d84bb1229062e194863a82ff0c5434a817f122a12ec34a831502fe24540c5865d07de024c048896d10aa1ab40bd87fb01ee05e413984bd05fe213a0bfc3150316100c0498091109a1b840bf88558d2a0c541f7889909821a32426c18b06420ec41c088868d2b21540c583150cba0fbc0498091109a05ec3fd80f702f20bfc34a837f097a213e37e863d0bc610c2426c80b062a0fbc34684c1062a063442c882083170c54447884d2026062c42788598dc2100a427c84f10ab136c139484f862a20ba426c88f062a21344278859129a215448a87770dba10fc4b24855862a12ec447484f911e213418a890d10aa12ec42787770dba10ec430490d911e064c26d8447087a09cc4aa86dd1221213618a83ef097e2132447c31507de024c048888f097a05ec426c68d112e226421e884c911f243418a83ef123a1304447491d812602441bf810302f1243618a865d07de024c00b80270122062c0bd87fb097a18b448686fd0c7a183c30880e8921b18b4139863f19c9062e0c5891523c621620c5c18b23ca213a0c5c1930315227625d8820911f024c048817b111d221e18a83ef04e61ddc260868d11321aac4534315910e0c544104887910e0eba415c43f1055226e17783b0910f221c44ac4e1111f1a34405488d8126023c6e08eaf111705247da4331859e04541984889859e0cc2443c093012205ec27091cd062a19741398777233e24741fd890c8ff7024c048879585e20bb40bc4777812602448fc4315862a)) (q (ReplayFast.packedGroup 6 0x1fea9adc31915a14d6601f824309fe02649abd1ef07894d562a993538aa217ea950c63325414d4607180e5269f1874568534d8b0e0fcc32e844d08f94d2e11b92cb8a92068c96553498462152448e93478e461b7a9a2d28d0bf6154c1f95327806e4c9a9a1c3b907e54d0602983d2a67f030c209533d805a075a99dc50d24dd4c9e20b83c30f461c8c99340ed806e090c0fe891d0e421c743aa86390f3a228403983c30016041c20a81b505b6039e076801901cd4ce638d93378462026299ac23701314cce01b820125ea4a8c450530d84da4c32998c5030a120f249468499265f15d41f9532d88ca17ea939c6770ce24a3493985faa65701440eb802d01c94ca61c1878ca64f08c448e53018a9e095c9805325a4f62472991c91d0e324c8688b922ca63f1434958531d8cea160a3f5c7210e321d8488b87eaa63700f40d1809d26334484899531784b245b298ac6a30dfd4c4e38c809ca6230154286922aa61f0e1c32a86a2a61b16e442c530b89d61482916c3f924594c2604e9307a2420892982c409085d4c0e2a793018b921612967c3f9259d4bfe101806f25460f0a97ed2b90f6d4bee229811ea5f3113c23c52dd889e4b7297bc723012d4bd627f83c4a5e7185433e52f180761e7496352ef801602a2976c04b01d509560268255013d4bae34884bca5d3196419b52e781fa040401952e5a22e02aa971c7370e5602aa970c65d0ad502c6058911304494b7e0d18224a5bb132423c52db8c32144a96cc65f0b8215a2954c75b0a8e09ac95487a6a5af00141e152d3a5a6089296ad29701054b4e3b186dea5a3013c05052cf80b244e2966c53700dd4b2e13b8224a59300fc963c41707854b1620e85faa58715a4960c3e508f54afe283850f0bf54af62758512a573445422992b902354aee88a8453023e4ae6008877ea56f011c95b406d80b201b295bc20f01054ad60608130a56700dc04b52b180a6108491552af85064582956c03f07854aae2a3877ea553004c11252a780b202aa92cc24b123948b602c91d584ee02b2882c26d17f5440606080e495bf09ac05748018a8e09ac11347f789821fc632a8387066909d60b382750fdf0024055420b8416084c18347ed80b21c6488b80ac8fd702b400582248fd309ac05647e785aa49623f2c0f702251f861da922c8e0b0ed4382421f811e087a345c44715bd0f0e1da83c2878f0ed41e343c1876a0f021e2c3b507891886310868a8d13188434447dd8a56441216ec2cd05b90b7e16682de8f970db4880478d85aa47523bec7e90ef91e2e3c6878a8ec71e343b147578f1a1d5a39dc78d0e751cbe3c6872e8f4f1fb43d347518fda1d4239fc7cb0e7d1f363f887e48f8f1fc43f747418fee1d023e1c7c710011e263e387888f6b1f843da47b38fce1eca274c7eb09d11dfe3f5877e8f5b1fac3ee47ab8fd61f0a274c7cd09d10f9e3d583e68f531ea41f347a78f4e0f9a3d2c7ad07cd1dfe3d283e685d31dfc174477d8efa0ba2952c04907a51bce379836aa3bb18ac8ee4843881e210a8d3c62b234d46ae31591aaa30b18a48c251978126465a8b2c62722c94576313915c95cf189c573515f8c56457a099c093026504be049812e826b024c09a4137812604da05dc09101751a6e314869a86730b5419c46a38c521a8a34ec6290d3904c6049813088270eec20940a5811e029204fc08f013d18de31386368d4318a435045238c56148a293c62b0a4d147e315851ea20718ac88145218c561482292c62b0a4913de1de84f6879f0ee41e743d587720f521e9c3b907a506a616b81a88173024405c40b5812202d2050c08f014110b6316842c885f18b421744338c5a10ca1ebc3b907ad24362f6890c8ecb0ee43b252a38f361c3a1ebc055083e143c1eb52a18d0e33aa946c45b25194a7e13d83068fc71f1c3f145978d0e165a94ec2830b514a6e02881d68e0b00fc12885010e094a5e0309296a53308fc04c529780c60c1a94ac23f01394a4e2268492909f45dc2b347178772213a046c78d0e2d022e0458015011944b6309867a931f138c20147858cd211ea3bdc10b09ae067a2edc2e90bb644b43bd41dd83ba0a7c3c241dd87ba263a0eac1dd0036075205bc09100ce0a1405b5291881611a2947c16d060d4a3622c85faa517003c08f5289807e1c12943c67f14b54a16443856aa507056c4dc47978ec21ce23c0c2e90f2e1e028efc6ff23be1c02399c7ed0e6548be039874ba45e1d2a8cec31f07511ee68ce87b8a503098c0ee43d187720f42934c09108c605c4934527f9f2a3b14758813f1df53e567ca813b02923f0a7cad01102863e5293ec20300e549ee387871b8fda1c6a93cc39d149949de0e48218a4eb0e7432f8a5aa4e70eec1f95271a44e294a937c3b900aa0f4a854d0a30cbe42a2936c91712561ac449147bd8f7a1f843cf526b88ae1252934c131004202d2933d2671e2e051475c5267828205347ef52658ca61a7a931c6690ad1498601b82030132481e8aa82ac914b00dc4524bed97da2f543588bf08eb3481c3ac525f8642485c089525d80be0114041525b8d260a1c2d55259a3aa125a923c37f248e060292bc3af13750cde16a8385066d495638d87ed0e1e3e6e085806c9d5b3ab40a3813d02963ada756cf9b029a05147564f9b9d9605047cd52538cd2296a928c32f1479493e270882aa49b) (q (ReplayFast.packedGroup 6 0x16401b873ca98b00b40ec54c3a71a020aa60c33d145d52fe13882a8a97b01d438e54bb82ce4a9a5a3c437168d52e6126809ca96f122c30a8678a96b12dc1c686a081b7036c0658032a9674afca55c055245532b61aa835b069231a258acb1517822c4c19d8b1697832c5419f834518052ef66568bc10a5e2ef2611c25728cd1e9e02c87a700dd30066118c1f0a6a309258acb1518020d446034ee7993e2b76a558adc993f327c11f823d1dcd327e64f8ef0981f52cc60b8c050676303aa59d4b3180e0d1c60154b386820d4c60040f581f203d401954b1807e02623e9c0590fa602b2a57c9f70a762a32a56cd4500b233d2976c2d305b24bb2a55c24b193d09d688a911707ee09d2a54c4fb078952962e29466a6df016470e4efd807e4dba770c0ff006532862998a68993f327c83e824d2091327e123824320a52b76a528efd04823b8256dca11141e10ec50b47c78c8651c433687c70ff12b6656c8c9f15b610ec56e4c9f887e10f46514ad9993e2b642238ca0a94f0bac31e54a5849609141248ed6a9470fb42e2858296c314cc5b04cad8a7614c465651f3807e47ca97fc62b0c52169a65fc05900dd32ee02880e2996f00ec97f4cb587d20fbc17c806910c92b8627d84fd1b291a2e570868b196a10f421c8cba996b32dc2218cbe8d171114345843f1969508e02880e701ca0b4ca114bbb9776528c6538539195d528e29b853b19512eee5df8bc10a6a2eeaa50c5cb07f9527e0b88924a93b092c2da8568a7fb4ff438f47ef8fde046aa4dd14908f10a961cb82a4a9330e2414552ef846609ac15587690ece1d6c88b92ef27dd525e15587690ece1c6c88b8099000202a2a4ac10101ee0212a49c13901c5524601f9232a91f451c23f548d80864f92a45c68709555226192821a90c3218404e54878f7a11f23c5c78b0f81521620b948387861ef423c54818a8e08a2a3fc03f012d51f68d681d2a30b192425991848267118c099547b806621940f68306a8f3192c32683f28d130de43445477802a008c0ed547584da089a1ead19317660f52a18c03d09fa50c2944c3b5251151ce1bd9248a8e3190c344546f8bbe178c259842f05fa1a7aa36c59d0d4151ae2cc869ca8d351a45e08bbd0a562eeaa34d4690a7214cc6525469995a14b465454678a9e161aa32c6490d3d467e227919ea8c7115c1f95461807a094404c545f8b9216a2a2ec38d0d45516e3bf87d10ad1087e026821ea8b3211c25e838d0d39515e2a78582a7cf4f9c95a47018d221c02a2ac457097d514e1f68584a8a30fb424a544f80ca0e9a975c4df25d551360258159013d512e21292c4a893118ca23c15325694b9601b92338292025a3d3d2e50e19045e3ad871b0a8e08fc3d3809b0132045c919544587ce510e8a38476a6a7162c2c2864b26a54f6e96e844f27b551062fa8558a87f09a405c543d8aa6154420f84190bf550ee0af80aa8eaf1d5c3ed54398cea124aa1bc1a3036d50d699f91faa86700dca18c567285f444404c542da22e1d9aa15c26b222e453c89c800b27dd50a62318180a84f00ec96354258a9e16aa9fbc61b27ed508e05f8306a8434f2c15780f724b9507e3ae8753036d50760048f9aa74309a49d0541b866a195c1f954198b7e45eaa0bc41727d550563279248a8270104a07513da27a06da9e2c2332789504601d940f882e503691487bd0785502e046806ea8134a7ca03c17501695016230845f27b9500e0208501078d50062299228a7ff1edc91453fda28e48a29fdd2290f6e1eec88a879d0236000c1e153f98f360f129fbc1cf15a14e1e0859386a7eb151c3d353f382ee24829f8c271015d4fbe2a3823304494fb62a38224a7d74fac1e1513987f244e29f5c7bd25f14fa632f84d908fd4ea6180828aa32f4ea48cb43878caa0e1c34e53e7870a04d29f2c25922a14f8e27a81a8a7c31d2c0cb53df88ce11949eec5030a1217ea9edd14707cd4f6697c937f27af1cbc3e053d582be4a9a9c3c059270d48a620b9228a7a7140489453cb80be4a7c10593caa7a3011421092b101ca03ac30d811115a14f3e0b6816f04164f3618393cb822249729e4c103086544a62a29128a78f184c28953c58a8e454a9e1c45527830fd43bf53b180be4ec49db529f816a4a7c8b053bfa6ae02729dec38306694eee1428287060d4ee620d9354a76f017c95b53b58872065a9d9c17502ee0c1a9d8c0b522c20444087929f87124a7a9d7c04700be448a207c40f132d4be626692f8a75b05549d5c0c102694ea60b793a787e604d432b8334a74b115c24953a38e1e1c6c95953a182ba02ea9cfc1c500654e76176817ca737058422a811aa7331524112539780ca019c183528f82de4a3a9cad35507e54e4e229815f02361cc40cb539180b24952971c45302be4b8c08d538f82224a5a9c6c02303b14e2e8fd9136a713444c057538782ca13449bf9385832e4e0e7b1872aa7031c3488b937ea2030554880537f87ee059405551198156446404b537d8cee108c24c537b8a9e44de0499136a6f3126409a9377870a1e329bac50d26014dce18d811280db042c0365371807e13ec9b7d357012d4db611f87e0a23b09ac0d1911ca6d7010c050536984b6013404f5367848602629b2c04501094d8e18f8216a6c30fdc0b380aea6bf024c06080e3037a00ca9aec0e30c3a03923fdc24303fe) (ReplayFast.packedGroup 6 0x57f627f95fb834644f29ccc1a3273157e60a492f8abef160c1f68492a783113c2a493c0a813017ca0455f588aa058408e55f385b20b5409a4f919ff2050c7c855f1816a05b494f55ef882e47ca3c3c17101690d8e04e878706c54cb6233932cabdb05c4494444b8c66112aaf5c61b15a157a62ef85ef0a2d579e0339160abcb0f6c97455e38c5a040c18355e1858a0b1c18f821a8b2f0fd42cb55df8c26145aaa6c10f24b944f6020913c86e71aac1b9436784760d9a95dc145257554161299504a5c704fc971535f80a24d7a9c9c13f27254aa611992a8a23b08b488e51c384ee470aa81c22f2a9947de0a191f6995b0fdca814bc1995a2f02a18c25128614c6e118931aabbb00ec7cd551188a65442a8cc13f2a310f8e00983e2a9fb00dca7e54198466506265ac2f719694bd62eb898e89d3010497a43b7876e13a2400c233100156fe27a95beabb70dfca64550b808e542aaecc60f0c79213e42783c4abaf013c1e855d581f647d2421c62d1085574e306830caba3171ca3355cf8baa161aae6c5490451572e5528a5d0d7a2a9aae4c0f70301571e33a8496ab8b08c48f955c38fa215aaae0c44f094d56fe32b8558a7fb4ff4a48548b8996522aadec219065546868d085a6a713011c9c455bb89d6440aadcc5d10b0d24a60aa8928ab6f0f6495255b58b7e159a9e9c24527a51f9e26e87e6ab67171cad8c4dd0805448e0239122a9332494a4c91feab5f0ca48ec55ad807e4cda99cc03f267156ae3a9875cab53105c96e55a780d60f6c1ff55a5847e47caad1c0c90065568624183f2ab3f10548f9559d80b24dfaacdc0571f355666227847aab2f052490c559580d60f6aac9c24b0fc156461f991cf8776473aac7d52d0e394e0602c93811f35502e101940b2299563602b815d0169465e0ab845d011e028400c801d232d4de60ac80c108ba4de4a23558b8c1e18da8fec3b9083212048fe558984ca282aac3c5cf080156162d485ad071a155cac1c4b70d3d4ba62ea8400825b04b4974513da27a0f12abec1fd045a016401c957caa3f05941fb84cd089e547aac0c0c1026d02ae1fb80aaaaff1054956557d80de447638691170e1e1d6c88e511b84d6446c3f4540ba8161e8aabdc4dd07f955e6204842caaef113c9e055758a8a16c42b355738b9e55c61ec8400aadf017c957556d89f24ac2a4ac05f124a52548ff466b818204ba304c5a307e5180e30186450abe19aa170c60905c155ae049808f24ff3ab493f510da21a50daab4c5d50b09559e30382e0aacb0c5cab1c61715a15586374832323ad3cae79f832f1e55542611c8ecea713083c0eb48898c1618da323c08f04c6083c13245918b221ad432386889027191444447f387161a82384c383249119b61c185aa8c8746b48b581d88c4318345d543a3827e02a21b9c64306e61dc43b9870910261e443f9862107461334336528ba29e4454113822307ca4a2a8e1c3f927124b2a43ec53310f923b61c5946491bf200c41091c311be23b447451f788a654248fb809aa74700dc02c93a300dd308e2e48c228c2313e477e431d8c220c72aadd55b0235557e1bf83ac863b0c7431e555d863a1844568436782820cbc04e83670f0f1e1c38f555b87ba02aaaacc5cf0b55225e24f84a3112d555e1dd94c6905f20c44178032aaab1b448eb468d86461b74346555394a61bcc54254958712021404394950222079c1835155855a455404d55518c1e2eaaaa7ca6922ca45ac045551faa3e129aaa6c453065e54443cb9474aa9745ac8b28082a85b02bca1682aaaa93052404d5547848e053404d5545834644ca9b3c03d26cd550622b9540aa8704ec04b54d780b6535aaa0c4dd098154fe0d18228aa7b054c04f5539a59e09c4a9c54bb87ee52eaa9dc7e92a7350b4154553782a645f2a9ac453065e544400794faaa6701340505531872e052c3bd552f863e0ec2a89c3992a2551d62a49474aa5b18e4911552b82ba02e2a94c52b13f9549e1fd89f4a5770cbc2a492baaa4b122c07550a59e0e08ec8525239802a48e2a91c3fb15095486275851eaa3f1f2439780aaaa3b012c8a8551b8c6629a2a8cc45302be0472a8bc04322a1545638691d5a22e47528abd1570135544e331836487c70f8400883e32a220cbc39c8761045154461978145023d543e0ab936a8153057c0cd87470e8a1ccc88b80af01520f74004811aaa1b052c8fc550b841206940e955098286046aa83d149013514fe28585050bf514f631791ad0a7e14f40fc84f903a95416334854510c1540e0b287a6a833151ca0c47a58a9e518c93283f287cf151c11e832f07ce1e9439b8761023e003ca40550188a604fc08d54ff829613342278784a9fb051c04e54fba22a453c08e8223287f0574a1f533380b24ccaa7cc1fd00dd53de26e83fea9eb092c04c54f382be4bbaa78c5030a124a3424954ef87861ef423b54ed88f64bde97b87c0a9d7031420954e989c217441fe549ba9360272a73c7bb29cb1e741e054e3a3ee025aa1cc45709be50e2a70c14929bf526c04d54dd865e2ccaa6dc14104e95366027922aa9af017438554d5805a006c0744c279866111461354d3807601b2a68c4db099e40daa67c4db033d53361c094c889cf139c2ed54cb827651faa64c3210759531e07d899693830bf41768112937f272c4df843713814e3600a938c8e7b)))) (q (q (ReplayFast.packedGroup 6 0xfc04b871d0c724db411d80591f3640523f3d36d195a1f9c73ece7d028e05348184e7da02a052485b4cad9caa051c73e47e7a6da5b3409c97472e8608ac01f823b00b240547e293ad08ba24a41c287e721760604656937f01ee07e49958726ad6f41ac83892c9ad6e4b22ba3d36d2e415d163198a8eae874db47bf5741a8f607c4183571b84765c6ab9cc2ef2e7118462c5960b0c22125ab9fc23b1cf95cf60048118ae770cbcb9b573985da0a4ab9bc3dd07be48d2b9ac149029a3cfab99c32d2b01467e331919eae63137489f4cc1899e1a1c660572f87da1262b72c5492dc95cb69c88096ae570fdc3fa461182721842935c4dd24d55ca609d8fe0a6571e6c995572787ee42b2b92c2371b455c8e11b906aae4308dc831571f846e3ff2b8ec7a3011a3e6ab8dc2371cb117ae2f58426a71f0114043938f01155c66b8982c505960df41d394c89ad735ecb6f8d6aae2f0c1cb0f82c9070216aa995c3c5078613e420a932aae2b0994162561f84fa587aa04d40905e20bb49e554bd827252f2b72c03f2dc95c4e16982d703a5587e140830685c70144165961f29920eb417181d329aa00b424680e2ae23051c0a48e78ae1f1374746570d840250dab85c3db08015c26270902ea3db0144b34802300ca47b2b83c065074e0b229bbc929275a4ddcb1e56c185a65b02b82c1a329015c0e08584db02765c060cb91b9012d5bfe342924d0d661adc54256fd89221a02ad5d5ab286d59e62ee85e70c5259e2427c54509f616c442756fb88d20fcab7cc75927315bde1ed9586858707e4161567d8cc259f28bbc50122ed5bd632f967c88fb451c23e56f38a8a16cc2b256f18a8a16c42b247f580b21fd2b77c6290b5939ee2278e7aace71404b399144acfb16ccb3e56ed8d5a1a9c64256eb8fb20a3ab74d6d70cba45da8a5c03f229550be11f891ca29750bc8a556e78a8a16c48bd56e587f25b8e13b87eb8fd60262b70d32d026d5ad604c87210e321d8488b96b501595b7e01f96dd882e05348f75505829a5412b6dc2810d2616b2989c32f02824a2c98956d98292492ab1fc13b02c258fa925c65f24955b5e01f8493092e105409c91eeadab0114a4a563d82aa58f29d2c4dd274952f604e84f926ad4d9e0fe94bd26cd5b4e1fa84a6a76b10d49da56d18276065aaccc4cd2b315b3e197928aad9b050409d9014ad9715142d8914aa95300fca545689817e5a22b62c65f10c1538e09d94e32d895b261de81a700655b1e0f98524ad8b04ec9cd56c38c261462b60c317060d5afe27f913cad7b1e7427456bb882e521ca1356b98f32509ab5bc7bd2b515ad600593ecad670cbca3a56b1801e4b4ab57c2e301cd5ab64cb84c4ad5709a4b2a56a98c5a18a426156a7849219a42b656a584da15240d192d2abf713fc11695faad4719a40a2847aad43185c24d569f83ce085ab4ec37d05155a6e19693aca2ef0f148bb856aad331514abb56978cd2590a398c13d2bea1cc4b2b569587021a82b49c06502f954d60a29534a91f523c3cf569187e65a3e32b8338ad1b058422a84aaad1704f4afac32f2be95a26060817cad0f056424a56858f4602349115683834e13da920c1f903b11c46101871124815a0609e819ea0ff0e6483f567f865a0d92b3ec5450ad14b0e124866902964b0ab3dc39704da08bc15553ab82a64eaab3cc6810df50a7614e87a0a2e316fc8b85677872e04f4b25844303294b5e969879925ad540600191152a0159d63ec93c4a81b105c229813f28194ea617e93a8ace71e843ec856cace31f44002966fa29e4fb2b36c75b27d959ae0208501048a213ab34c2d305ae0762b33c2d905a603a2b32c0032a01598e27d8834acc3150c2b4565f85a60b5c2f285f70a220762b2ec045021e02fc072565185f605f2b26c21104120c1a91ed64d247a5942b2dc4f9224d0a6615082991731596607b8306a47f092491f565782c2592ab2ad1450f421d84b29c54704724b7a8b8c4fb0a8e08cc8b88005109d4fee20b8453027e4fea1f3c453028a0f9ab28d54d02f94fbe3ec9126a2e34f148b893eeac9f0e0c1455635845e58d2b26c04700be05d4b26523d808e017c91e928eac9b48f4183564b827a47e2b24c501053b09143ec8547053a449ab23c24924c5449e1199126853b1d843aa9437053a4b7ab20c4532c8159162a394370eae15aab21c19f0f7211fa83fc2490b82198483f8568a9ff53fc2b65641827e11e2b1fc39d09a6066ab1ec45d09314f4e136823327a558ee3ec856a894f058422a84a6a9ff58e4156488da9fe19a4446563984e61da2b1bc13d07cd58d61cb813d065e0aac9458766ac670e5c1978c4ca7a74e648b893d2ab03118cac0515386fe0ea2898c2390346151c8a98757226158c60a9866aac5f0e74156562d865e5202b15c14b099a53fc3dc91f8ac53051c0cd53ad88ba4eb2b13c4d92c4b0e6c0cd56238122017c0238864ac43017c1ed561f84fe02e41bf82c6a73f07449cf533d80324cf2b0ec2d305ae076ab0dc20d05c60752b0cd5f3026a03149aa5617812a3e567568f94ac2b2a2c54696138a5e2a3ab08d58102b5583e8a4809ca80f0194a03560d88a6050c23d560b87da161ab04c067253d581e13f80b8a16b04e40a38f9524d242d2b02d017029a40cab01c409084d47be04e91ef0785580611b823b20a957fe229844f1c89) (ReplayFast.packedGroup 6 0x3e446ea921b877201244324f919f22486a95bd2d1008a021406b95d6a43750240cc921b1f56430290dc19924363eac780521b9f56486a91ec1412179486e90d81992032415c7e4813b23fe09a42a4823725be1d7c39b95f52141486e8ff892504f64f3a85ec03d297133268b28cc8a0cb334c8b28aec8f931cec3e45053887e26b27d5c04907b25252705c239047e3b6260fc4fd183d382627e87589bff17c433d4dcd81f610ca6ccc1a32b99364e12982512099347e11d8237209906666c9820f008a347c0cc83bf043e597c6978faa9b2755bc6c990651b26347c02f956f1bfe36646e68e0a9bff37fc7044d998082364c68f956f1f5607e46cc84fb228a1e843aa8da3847250da6ccc1a32d7e08d485e4d939b4637fc6cb8d991f22364a7d5c05f24ba5534088929e9f2347fc492951704fe50826ffd6ab23fd368e6c98d1f23fe545c13d827f055e37fc6d18da1279937fe115826927113736b5591609b27364c8ff82690332595476d4d939a3e06647884d658f2e046259bc32f166d347ea46819900be47fc05a827f1f2235941078d1f256e364a6b2d1ff1f2209fc6b2822b291a0664aa68dcd1bfd3e4602291ff04fe017c05a8d65045652340cc83bf012206ac2ea92b71ba2364c4328dff9a5e4f2a6e8c3bd07d6161caef85849b9b34746cec0472e2535ae11a8ef89acb52340cc91ff124a09a413f8d6b03f2083c95b8d931aca347c0d19399008213fca0f4d93808a5234a03816d1f5535ae8ff8269291a0664aa68d651ad64e2468f4d6ba91a011412b97131a5e4ec26b2d1ff04fe55bc69e8d3b2795347e8ff827f1a3e34749e54d638bd206a2655c79d078d1d6661b8b8d0a6630e2109c5870b16154428b4199a6da01140cc8759041e084c11597132e424ec2109c759041e0664022821326da00fc73e809d0e3a1e741e284f92cd24ec46ff96df1ba11d660cc91ff04fe4db43ac94071ad65cfcb9293ca8eb355bc9b691ff04d206643ac821319565c8c0a482372d6d32ae49291ff04fe55bc9b6826903321d64109803f195605b473e809d20a636846d193ca995700fc655809d20a65ada655c1492e51066649285d526a208ac6b193b7041e0444165955f0baa4d441158d63041e0b2c1c791ff008a5c4c13f827b124a48f49db80f7020e44fc263821302ba00fc3778cab0b1637340cc84f927f21d1a6b1d13f098e084c01f8d93293e501ca5e8d9d1f22486c8ff827f1aca358c9e554bd846e4d4290dd2c708a61e7c8a3921a9b274d44022821323fe09fc49280951f5605b411b823b23fe09fc6c98d9127954d4689f85d5042647fc13f827b124a35ac9db820f04ae03dc08882cb26a23dacaaf5351807e5a24272817d0dde582c2c594bd2c353e460a48f90a65704ec7f14d6b842600fc9958d6b293e501cb0b93509ad7011410991ff04fe249401f80951f5635ac0b68dcd26a3027438e879d0786105c6ced1ff04fe366c6ce93caa657084c01f9351293e585c9955351808a084c8ff827f124a00fc04a8fab02da35ac6e6932ba0a602726e6c149028e373c6e693ca9ad7249404a91ff04fe084c0228fab02da57c46b582f327953eaeb44817d02b60bc4171c0f726a1084e8ff827f04f624949b68213045601141718fab041e5c4cb90923c9f570b8c85b821285c7084c11592f50baa44fc95b820f05c5084e97a91ff04fe09ec49296f904264edc07b8111234a0cd49d6817d08ae137448896d72762179433d4213aade47fcb7c92f504fe09ec4928091042603dc08891a5066a1a749d6817d08ae137425e96d72aae4caa109c0452df247fc13f8269124a4db401f925d04260adc20184dd2d124d4409c8155013a1c743ce8faaadf34bd42ea913f256e083c12b82e2a56f24948ff827f2e625a2489f85d52df203dc088817d02aa4adab7cc04524ba084c15793512df2123407457438ce219dc2bc9590a0a75af438e4fab89d2414c9898faaae4308ec6e8571f9c12382c18351bf8bc646fa9e6d54d27991d66b8f8ffd0eb25c82b9fc2371b415cd66c18d85060d5c867fe939920755be6af595630b155b76aab84bc8eb31d6427455f184fe09ec8d2805f066a5b749d68d6b2be235f4b6f8d6cadbb05f405a50b5829242d2b66c0f702f9586e0b6868302694e26b7c84e8a34b179c8d252b780be117495b532ba8f20fcc33d85e10ab14ade09a95f3066a179c94f50bb86a62c8a85bc23f2e413dae270913e995f5cd47a281471ed132ae11d8d6c977f106c06180e4977b2ef46578cab0a662efa5a8c619084e17d428b47e78fce3dac5a84fc58232047400783e504513dae8f9936d216e00fc04c871f1ec64db48148f6b215e173c0a3898f080643b426e90e502ca3f1285bc41721bd3f161cd84db03353daeb7290ea995b5b347e281471f3d2d463f3936d007e3dac5a896dd1f092d469b68f6b0fce00fc7a38147013a1c8438c871d0f1244543ce83c3082a3dac7a3814716a257d41978f8b274a4bd432e8f8f07360d925a8d3771e712d3ea148134960f2c1c5a7853316a1081e1068207060d1f9eba3805104564db43f3820f195a3bf427c9389247207540d381a50106148c06a9015936e14b44e34cad80a208ac1079713077e5b3473e823b1ba23f149d68929070a0cd42ef85ef0a22586c9c49239034a0c1c08792b68fcf5d0c3f3936d2e7e)) (q (ReplayFast.packedGroup 6 0xa1494746038d820d041d08ae30c0525b618c956292b70cbc7d1494d85a60c6418348a79986339c24f8cca86bb0d741a58c6891331acc35a8be8912f225c4b6894d094a226244bc89712b612844534b7796ee30b45bc84a518692dde6188b77093e2df2618c4a1094630c2635c33d06ae0d3c63550b7a15e42dc11c8ed6afc70bbc1808112afc30ee42819344af37080c0ff8e58a0fb08ec83e56f38d665e6ab01c0552de537461dc8dd0aa8b08b4aa253e781824f9a6b0c1471ac13eae90d8faaa60b183cb01440f82064c1207fc0ff081d4e9e04993a6a6630ee499857df8c721e7496683c4afbb19441f957dba96a1fcc05c4075840601d2becc21913c95f5e26b94deafab057ca80c4d7082e114c91494832a021edaaa7c6332a9d5f4e1ed94f6afa3173cad857cfa7224b92be6c0c903a55f2e1fb91170efe00349bf57c9873a170c91357c789c242b2971c14307f2057c95c87192466000400192e2a0fb08fc118907ca2370004002911aa9f300e4a7c544fa55e02dca2757c58bea144abe1c25b0b095f062df9126ae9f16e4ba757bfa3420a22bdec5a723424992bddc39d216552762a2949cac5f170cb1755df882e0524aef9490a6971c843b0934aa25701c4895970caf734574ac5920caf6f4b3cbdac72524f94fc61fc93f0a99f0e7408594ceaf670f641ff57b1891a575a3bbc037047e1ddab71c23f2dc55ebe31990b2a6b706f49ad5305896a4c1260ec2ed0511306e60d8c25086e3072bd6ca151432157c509508ba11643642e19086a11716fc2de908aaf5746b407157a9829a42f2bd3c2472dbd571620b95c4af4b461c30c85f5084d22762df889ca2af16fc8ab57a38b425e861c5869caf3f006401080868037008c00d8086af3b090c125906aa3135da414545eb8bd65dd4b264cedab965e7c8c48ced2f395e7e35786b50d52326a676c6c70d6633b2bcec6af0d4e325a676c6bd19d95e6e35386b1191932ae01f8cab01395e66128824b20815a7e15b969ea6f310849bc4adf8e4e2b7abcbc45d02aa12529ecd5f902924f643e080012f2b1c8c91953d1818205549e8563d882a58f2bc9c39b033d4a9602492a507a218642768512ad6b092c13596b4826758440995743811e51340ac9742af23445c89c578f9f3649ec972578d8bf61074209578b8afa1002bc4c78702e24fe4033964f01715e1e2a285b52c8d5e160b884c0ae3b509c01d80592e395dae27c920ca427484cbb556d98e361d8a96cc24b2a921c8438f87d9228e4b641f296d8a9431384a5052ef873a4bba218c4dd08ae501c04891ff0b42166c25e843128c55e0e09c917cae875d0c24b57818b8e100ab48c3390cb25a42bbfc037013913ce0f784f30a455df604d87210e3e1f648a392c1a58215aab52c22d2d495dee07d8113081e148c03c807f03de00cabbcc637030e17841778520aeef5ddc123824320995dde83c824d208117ae2ee85eaaeeb17e42f2842697831434adb4b15962a2f04bba8b27067a2ca2bbac34f06862cb207cc0f701f202d2bb9c6a714b55dc6b7f8a88aedf154427b566dacda1c9abb6c23f2dc95dae1dc9462aed345841c480b4aecf12bc1f957658a1a01540eb57638286025a3fac05902be4b8c00187f48157016405557618c1e4762b83c0b705065c1c8b0523593f627b414f89e68ec708c4aa4473b8e761d8c91a41178e364a640038116aebf017c17b82f52ebb0a2c8b0575b8bca17e416982d9084e03aabacc005226557ee0ff95faaeaf0b5c169804d04b6074abaac2312dc95d4617a8288a9af153ca31478fa9ae1e3ab79c2f705d65bccba8825704395d4e297853b13f15d4616b82d30a1a0762ba7d13304da370e6e182a8a437024490d55f39a26057caf9574784da5d1aba6c07d00ee00caba5c1ff1b2d5d26093815aae8f09ac6ae573f846208bc6924d6185aa05340a08d7b275a3582b9dc3971045586e17582f905a60b64b0d48c3872e230ab94c2d505a628be5178a3d068e296a976c42125d95c9604783b9009e2192b91c0530842599aaf9c15d05aa0b646898d1502ca04dc2318d34a8530bd417c82d505b204bca1495f2ae4308ecb7256f984ae3672b79c2d705a614340ed4d9d841e3672b5fc0530065517e141854f28bd4bb60ac92eca437017c90d56b7861612ee19d84bb0f952d165a2834716595aae17582f9022529061318a0694672904519833b14a5586e08980e2ac171174af955f7a22a5442afac0e5063603aa008c13f002139ee73d8e78a5c313e49708492a7c34f8403955f18e8a065a008d115278600449cd52bba22a08f4b9d92baa733052c9cc54e382764d1e22a94e307ea025c0089346a88317c4a2055df8e3e451c26b847eab9b0cb4b08556f8182056aaafc13b1f9555361d382caa97b08f49f654b984760272655ccab0e3912fe2318171097d508633a95f6a83f0cb409b53cd846a4f32a04c2592a394fe60b89580a79f06e41a38d98a79b0cbc6cc53cb88a604fc92553af8cbe5bca9ccc66908fd3e469e087b72b3106667c893af07b206649cc53b1847a3be29ccc05f01224e647c8820f008e4ec49dbd71304ae597a9ccd21b1f553e469cc8f910bd217741ec95b725d2144a9cccf91033306646eb4f918332017cab780911f224e6490d8ddea7333e440cc956f1f5643129a8c15325a13e460cc805f0122) (q (ReplayFast.packedGroup 6 0x2bf61bd8afd256a458a57ec3e92fe12bee57d8afd16a612945ad4afd894612845aa4afb95fa2bec24f8afea353019c05a518d886a20b28c5c5df066945de8bb824704a642728bbceef04923c7a58ccb1b164611bc58c4683834a1a0a8a2d39f2bd507a606c95a283cb07a40f2514182be09d4af8513d806e5f3a423c5b70c6633aa2d1c3ed098a211c2d1838b09c21a72885c3ed0be21944b5650758aae0fca835d7950f813e8e1ff8f9f880213842ec455d8aba56627cbc4d50cbe58326f5c4252965366627f82012279335e0b2972a97c317448574bdd88425a1a3fcc03b26ae24723e6c54f016e0a0ca2f91ab017216ac88585828f8b18dc8ae860b0b051ce69728149241d1a260b293f083cb0794019466789de00ca10ac29505e20c041d4821524691536328869a8a97115c33a9439092e10547d144a7a9424252219c5c707f910ae048914087bf3fc480493691d85064e05a80650865047602593e522e6064c0088bdd023a198433483df0a9a4544115842b094e152a215c42b21b9153610f905e8a97443c87144a78bae438a215c32f2d16068c3cb948087bf00440c9811d0cd245cca9b8fd4823b012c9f295371fb2012c9f29173014204e40c9801122a22f741ef822b085604740ae815f21be198c2a580b90566129a2a5cf8b0f963e3a215c45321bd0476215832f023a1ce43b08d9921be198c2a584a7894e43922a5c5d70b9e43fa253d10f21d910ae10f906b20e2198c3e5907487bf004402593e522e6064c8a8822b17ba087c83184d12d161ccc3e287390ec211540b0832f03463664111822904d20f7c2a1854b0a9a129c255862508561a14333955921e9199e33186670d121fe46f587cc97bb40a43349024802300448074a9b8082521227ad17f2bad0046a9b8fc100964f948578193014204e48b980112156197c85985d7221e42b40b095012141004654d804b032654dc8b98bdd21560ee49f290af014204e48a8822b043e023c32f90b30bae443c85681611b92372c2a38be1222a453c00892b92736594c8589727017a09a4ab98f6701725c1c27a918b2d252f862a387d10e9e159c2d890b12ae6206473b4bdd843e413a54dc04b27ca087c54d4bdb89fa3fca27ad161006609ec27a4bd987720f6a54dd0af09fa413a54cc42529b129162ef918c947313bc0d44a35896a4f22512c5f50bde11a24c9cdc104e64b0240cc0392e191f2e2eb910e88fb11f43eb4793865e3e5a3bad0af065e3e7a326c41729ce11fa325d1450c961e7c1f289928c9701048bb44f5806206a42fa85ef09ea5bea300c5f50bc2109a2c8c0f7096e05f225dc53117b90b8690e916085bb0b741708bdb0a562f82170c5390a66335a16ec53b0a5e14d45ec4193aa6e012c8a8917327ca087c14a808f032619fc8ca86a50bae2a6425d82e10d020b7441e947885bb0a5433f86a505c21a0411582dd055e1642170c6130c1618045248a8f06160b822c8c5ef0c92192c33f86a5232247743268529148a28942c88a9a8c9b290c5118a930b231f2c40c85908c9725b432642dd871e19fc2eb829505920b743008681257a2104a3c46018c16185c51c42dd8cfe1a9418582dd0d02184c3058a49151e0b863e5833b23520b8216ec30b04d219fc35286010f960cec3c990af0eea0b8416e81a327da151c8a795c28c03207ca3c44bb953245cc02593e50cfe175c3529537232a028414a808f0c0228d432584bb0a7627aa325d195146a192c29d89e88c9b206ca3c464b81aa185c340864d0c960fccbbcc401004a28de1dc808307b528d633f86a5148e20f425d8a370c2e51e434044bb862612ea300ca99062645cc02593e50cfe175c3529537232a087c14a896d0c02291c25d8a368c03087c4b68a99062645cc02593e50cfe1a94a9b9195052a14d48c88a43146a12ee30084ba953345cc02593e50cfe175c8a8821f15320aec52b977914b214d48c88a54953345cc02593e50cfe175c10f8a990cfe27b44fd86e913fa14d48c889f6953345cc02593e50cfe175c54c8a572ef214ec52c4843908600cc0828432aef319fc95ec6e708052a668b9804b27ca19fc2eb8a918dde100a4adc06b0225064e4ad8aa303262a7c95e89ff0a6a14bc5488a992d2313ac8ee52bd83262a7c4ad853b154526ce8a3875e8327256c55188452a6e023c0c996911495256e10f804b22a24f944ad89ff057a2a7c4d98a99232614a454849b3a3ba1784573495b92b62a4429b852d153e2a642eb85cf2ef1256e1d9860d257a5ee454c85d70a622a7a0c9c04b22a20afc52d85d7014254dc53583fb150e1b24859895b0676064c51d80d513655fc68b183350182119c9d357ef84be4542a05c03b28155fb6afd8ffe8e771cec3ed47579b461d5c8935395877250149ca54478e761f029c9c13f2726057c00181970e9601b2a0dc463288e4eac0b9941aafd710742129352afd35014a2957e784e615b2bf2d4050aee4d0aac8c6710ae219dcac84fa3827247c2673c54f2685330e02983b907b256dc1e88619280a10749ca4c358b56169c0f985229863115c958842107724e949a1861328f215d433d4c2d80a64f741e94c0582f627525f4c13b17d1300e4e096cc97d309d438c94ca96fb058409d91bb29950d6e1ec911e86ab0d545be836106b631b25bec355182e0d7c601435586aa0d641a88c0495c7) (ReplayFast.packedGroup 6 0x3744ac8a4301aa29c413d80170ba611cc03c81f704aa0c6c096864b057e00a416983490cfe18cc1bc90b30fba0e94b6085330c5a2b922e9c49b22d2116c24a4349abb619ac12a82bf06060bec8cc801f004a4a5c2ff83db0b9e141c319867f21660d241f98379074a14cc572840d132d0e961d2844118520d8465e43a599960d3463d4379960e11045ab853316110d262ac85f10ca2442ca6383790a660d24583844116ad0d269338b7706c2229a03cc4eb29920bec291401783ee290c0e28959005221dc06a8a7101ba2564376849b0dc2174c1d2827b03ee095418d80c90c9611cc0148017025a044c0cc80790d06466493f81792d822c1c31696a915f611045aa427b94e20354096864b12b20afc239802901ba2a043428a9306921a94376827a952707dc52184eb1526448c9b94a8183ee290c06a831b025a256415f847300522a042758a932246044a549c1f50a452a0653686e106932a045498349152b2c142998b48952731e42998ba295032e242998c2086930d24bd74a7183ee290c30d80d506360744096895908e600a406e8a8114e201e40894a718dee532417d91ab14e2265c2fa85d507a21442538c6f7057e2a4c54a8a710a662eda54ac43718ee18cc859834918352a4e5a38b068cb7104c32d85fa95030c6c0fb811307f6448a521c12d03ee256415f84730052005c06e82d32472036406a81d704aa06945248a9314861bdca6483fb22462702521ca8114861ac454a844116992a5615f8a9521660d245094a95874e1bb424d8afe949318a41c096c092b3192c0fb8029058a005c0e794af08e5232e03c80b900d1192e23980290572232c325853b129714cc54a464baea627ea239c02908e60ae4465864b05b9232e1be862b03e65b02325c473057200a418d82d30c9627f454e88078a622a5a325c62b2c3e457a239c12d149211cc3258a168fbb0dfc335927e8c97088451445ff89361bb4a3c916888e700a400b81f706360b4c0e782bf106625dc16e862b08e6148c29285552e2d12eea5583da802f005c014c1f7041e4dca00bc4f903ee0374a558029002e13e40fb84bb03820ac415f82dd0c56146c0f4847300f25b04034837f0171146e27c864b0bfd12ee0fb805109f207dc01484bb07f6075c0d282dd0c565c6225dc1f709f2075c0d28029002e04b425d95db29920bfc1c0837d2e32035427c923901764cf4b6481d701ba0c6c1698255025e146c40396a11195146e018851b2ef6172426187dd12b2252c5bb8b0109f642bc588cebb027a3b3a580d0c315fb08f477b495989861f9c6568959047e2dda4acd0ad028e40723eec4c315f642b44a587e721aa1f747e6494b9e0a13ec78f48cb900e4a3424a4807a4fe40523eec32f129512ee27c81f7025a037416983a70c560b7406a85d30dda095424d8aff0976232c6938dc726da42ba3e3c6a717ad0de61bc8b0316220d2c58043798986499c5bb836106922e9a014ca690a7227ba00bc4f903ee005c01480d506f2075c12b82bf05ba18ac06a83f107de07dc06e831b05a60b94ab5849509321bbca64867b05f617bcb8b852083ef0374ab281f701aa0fbc24c956b100d0de6440853910d107de18d8ad10bc2177406a95652aba57ac09682d303ee5b041d3838106f21f7429189590f8e31f45ae8cd919b633741a486a721651f1e3e38a8e92b3232c85989590a5a54a24acca970a722f943538be68fbb0c6c56885e12aba57ac160821b0a4602043ee8ca9194a14bc65347dd8fba29921bcc31b2aba57ac1bc82c10576086c0408c0086f30354064837f025e0c6c56885e101b25594aae95eb0a460b7415f809f0eb20de425d85d5215e13f45ed8ed702763e9a25dcb210a562c7a0fbc0d901aa0c6caf5955d01920b4c06e812d2aca2b442ee85e103ee079423982dd057e027c17d84bb12b22bf41bccb190a5614e41bc4b1998862c841a68c0c95fb0afca6486f70ba6126c85784fd17b6414476b81491631256646590b70ba653224a5cb3316721ac459e48cb91960d2c1b08b030a722ce2465c8cb06922c4429c8b6a919732042968ba690f7338c67086ab198d1f1e29989f689770b7415f94c90dee174c24d811303321a0c25d90b714251a0e5a7812e89773ab45af8b3506962c72239c1ef08e507de17d81f70582442410583b907b624c43ee893283ef00c401284bb03ee0ae416e44bb83e6147c2e783eb0b0612ea325c5390a6a22da2ffc8b9130e14dc4bb44bba2fa5c52096c31b06f604b48c58ad085bb0b745f18cdf09763362239c1f503d111c60a5824f0cd2192a096c37b06360b4c06a8afd066a179c096929724210de65858b8f06c22f9213dc47114ca14cc5a58c5b196632746518c25196211cc1bc85930c0a09ea238c9fd13f22e5c5dc8b0517862f145c48bb706f2164c23885ff04f70d843e3412d825a0c6c1bd8335234a0ea416985e7040e195c2f787f129921a0c0fb827b10ef0afc2e69521253509ee2d5851e825b0c6c1bd8335234a0ea432b87f10f1a035457e812d29921a0c8d880dd056207c415c827b03d206042c396dd0dea12d443b887b1296256421b899090f7210443d88cb128a0d842b090ae90f710dc416487790f621dc21b888296ab2bfc8568d371bfa381c5a9c2530cd25df257fcaff1a3634cc0a58d2695ff2bfc6e781471af92bfe0a4814d1ad9))))) (q (q (q (ReplayFast.packedGroup 6 0x179417585ed0b9e171c2e58a931b76476484a85111b5613ecba24a8b95c22a2c5098a8f057a14cc5874a23902e54ec02b88648bdb17b42fb82f700ee148c2d785e50b8e172c549851114460a5417582f7042e17948ec85f305ea0eac33d8b0f03fe2c745408d90944717942fb8511014e0a5402185f305ee0bd4175965f05120eac33d81f9160e2a047068de109f609ac5114b07a14242bc27d8b3c9527545c2fb85e5160d17b603b85f70bca171c2e595170bda2a4c583d5b707b2144c0e484f501152a4e6ad82950bee17942888b068bdb0bac2f285cb23b2171c14a8043011e24848ff85ed00be454c2d08e0d10ca208c42486b31081292e1cd972880ef16bc2e785c70b96292c03b90951a4236ec54980990e3a1e7439087d92952151c6d58ae58ace13e4adb4a939b760bac2f291d90be600fc6d583d90e2e18cc54940779496172c2e38ae50b5e37b458881f9169a01dc13582a90ed21d9c38d875b222e2d2203bcd5f1a864b641ce8d5900ee00fc8ac8d50962316bc57285c70b96292c6f682d705a62c44023965f03b20f6427c83d1168e2d3669f8d131a3257cc9774b479696357c6a192d908423562588c5af15ca171c5258ded0bca17dc28995b71622351468e8ae116952c462e38a4b1bda17942fb85132b6e173c0ff8b10963b07fc6d34a4b8b8e173c57285af14962c7469c8b01161a356a58ec2eb05ee087458e8b4719de33c45a5d1270fa21f6c88b914f0e462d2688d94f4968f2d1c689925927de1c825a3c203167b09ac893963905512c7658f8b1d166b13e427e84fb19ea2c1467f4b1f89f213f427d8d45160a354258ec4f909fa13ec58e8b05161a34a258ecd1d161b09ac42c4a4b85d60bdc2e7821d0b8e16bc6dd8d2114962474390871d0fb21e748a68dab0a8e50c42b38d8f09f22c1602a966895cb16bc17b82eb05ae0b4c57285cf0b8e36ec69085472862363c5828a4b043a00dc8bd80991b561c8402a87d924620762582cdbb0bee179490d96230a22598c6d54ae58b8e0a5417b82eb15ca2c1458e821d2cbe2c3258ec5f705ee2c142918ae50bca144417585cb23b2024402f886510722c6641a852b10812c162f285f715ca14446f68295160a011c1308ae114252c1600a8b0496232b841308b8c960b0bac17b8295043a17942fb8ae50a22172c8ec91610b3e2c3c1018b0519dd2c3e4fe89f90a5627da572c2eb052a0bdc90d821d15ca01545864ae5a43637b4587854715c92c3e17582f7052a087416b82d303b22c3657d826113c92b9617b82eb052a486c10e85e50b96476490d84f90b5e0b4c16c8ae519de343c2b387db0e46026c09c80eb0792546a572c5f905f2080c4fe89ef07f60f244cb8ae4960f357c5838d5090f759cc319865d10f52c1e6a784fb160d2c2e9b597b307b25ec22f6c5cb05ea0be449085ed2a1e10c40be45ed8bca486c175829522a617b417c808f05ea0b64021805f23fe51ec13485f30cf245c46b88de11bb2197c1ce8926960f17cc2f282f505d60b541698661075619ec6488c6f067631fa582cd090a8e16bc8a58cfe9603171c6844afb840607fc67a4a95809a59a2549c6791b6e197c6584a4b8b9e33e251dca3b0676292a540c3992e51252e284939491af04ec7f248cd92962a72464c8c9119a110446b4a7f87b2145a53cc2fb042d29261ec83b28427084c1d949c58d4e28024acc05507a1232e3548b6c8397072c118823720890cc61988f02914f0e0434f487d8466327a439c62b05b921c635d86ab188921a6bce8f19048a3b7232dc3ef07d200ca261d5091d810e9618196088663557c80d41d19c2e080476a41cb9dda08b476e41bd87d6162203bd3370462481a00bc017063601dc17d83a880fb01f4261412d8882210206cc377066101f64cb845f098101de18e80d501920e9400b80d90636085c8c1807d00ee02040de887110e600ca06cc0d5074a196c06a81cb074a25641bf82ff114e292409681d1235621a4465831b2bd6071406e80d890d3220443e886883a30c6c30d95eb03a24fdc00b81cb01aa0e9406e83d1148646cc98594a5075d072e1d280d50636558c53c81cb138a272a0e5c1cb235600a253cc0170dda0eba538c6ef075d27164e485351389290e54a8b4a8cb727144e58539136d12862919468874b25641bf812d027219ac18d80dd002e292445384a1075e1bdc37783a5027225649b589c0874b04e493f972f0b560e9498e93f70b0d128609c895906fe229c5248017025a03741d7866b094249fc24d94510cea1bb42d583a584c60b9432d823d148629c41d28eaf028e3e4a538cebd028e3e82521c23d027a050476183a51da1196e83d8233074a3f1c80b813b1dfd0e962da910485cb0e9485740d985ca032406c82d303d25b241f483eb2aae196a250c13906364dac089449f84d658d21a4c3490942278c24f89d6894312842518a7e92b30c6c00b83a8914f005c18d837d075121de05a828890eb00dc3eec23b26251b861bf817c8c9701e435c86a716d117fe43a8881086e21e22e9c5d7080511ce0d281d6874b32b4588437987f21514b71420b8226082c9c74349951229e425289d884f7189c31486f883ef07dc85490ae83ef198c33090ca80f32d9c5b586af16dd005e18e8016805300a403c8b0b0a5e2c3203cc53b16c100a65878b650a622d8a00bc9590baa) (ReplayFast.packedGroup 6 0x144c17b82f505f20f4c91583fb23ea01a465a84bd10ca024c4198183112e381427e8d9e85230bdc17c8b0100f601dc2fb85f30bca0bdc17a82eb121a1d6467f85d50bae087c2888ddd0d3a47646f0821b1b2a3824a348201057e0fec148475980f617dc2f2887b0356145c2ea82f705d621ec0d5821b0082179443891d905ea17cc03b869d121a0b8403d84ff28d21d6442783fb057e238c706867b04021f7a43dc07b0baa21ec10f8da091c71754684487b85c201ec2d7854522f6087c67a48718bae01ea410c055160a0af4b0e42e180f601dc2d785f30bca0bd417585d50bae1a748ec8e0f05c22084438887b008e5ecc9db487b85ea0be417b82eb2e3e17dc2f285131b4a56dc27e887b1bbd21c603b807b05c206642ea85f70bca0af410795170a2634ecadb87e71bbd2086170807b05d6179417a82f905ee01dc2ea971f0bee0fec41082bd041e144c60f8da4904301dc03d85d50bae0fec1708e0f05d617948ec890d0bee17cca3485131b3a0afc6c38dd30cf6292a170c07700f6175c70782eb0bca476417a85f30d3a0be417b85d52e3e24342d785f705ae0b4c68582e107f621c4a3485130a22087c1dc80551a76074c1e88037057e52dc6e985590a8e208433083f310c212040a68e0090e301dc03d85d50bae0b841fd8d0b05ea17cc17c82f705d65c7c2d782d505a60b0415e821b0a8e45ec6ef8959296e303c6e942e180ee342c03d82eb05ea0be417b85d52e3e16bc16b82d305c20af410d821f0a8e34ec8bd8ddf00aa076c27c943285c301dc03d85d71c1e0bd417c82f705d61754b8f85af05c208046d2821f1a7600dc6e98547094319846b0886085c301dc03d85d71c1e0bac2f291d905ea17cc34e85d505c20afc5c58b950d622e42170ce0f05ea17cc34e85e5052319ec3ef407b85ea01dc03d82f711c60bd403b807b05ee239417582e10ba217948ec8077121a36c417b821d05222bec2508871161d12866d882e105d60bdc10e829115f617442f291d9094215f45c444a18bee0bdc25049e7851602e2438c2eb05ee0b8410e83fb0bca17448ec82f50be601dc34e857d0af62e2c5c988711bed0a4614896688fbf463c5f686ad0d7a1b0c66942e185c237b22fcc4cd2b810b8603b807b1b620b8417a82f7051647fc8b080150b5e34b468082f705ea0a2c92c87210fb21db489384f90bf209b46f845f985ae0b4c50182a924820982170c07b012201dc2fb85f305ee0bd417c975f051615648b080b905c2005405081270fbe01ec17a807705ee0a2c05c9161002a028409385f30bf211a425c8d771a0201ec17a807705ee0a2c05c82eb22a617dc2908db1043a080c4f389ed13f228041cb85931ba5239614591fe91c70054bae47df88ae05f2323c52d197d01ee03d8db0854f15142ca8c6518c61f7c35397e6852315f4b89407b85ee0bd403b82910be6179417582f911ca5d1c511807b2e3e174434e91d91452383a03dca2300ee23943238d532e8e0bdc17a82910bca0bac03d8ded1a5a17448ec88e32dca0f646ea407b944601ec17a80770be637b42e897570d3a37dc6cb974b054d288e2d7807700f6191c6a9974705ee0bd4148855b14560fe4549808f0086288cba5965f07b2287a549c5af15265b2c6ea854515c92a4e3e887db2f221c8c00080991a5928ae2ad82f705ea0a4451585ed09f22a4c5a58d3a9527010c9b5965f07b20f44531c0d7011528ae2ad85f70bca144c6d281ff09fa2e6a323c8e500f60bdc17a8077052217cc2f282eb14c628ac6ad8cf10ba2080c34e91d91abe191c5d088e3173a0fec3588b98945701ec17b82f500ee0a4451582030c8e279a515ca6311ca0bdc17a8077052217cc2f282eb1a16342413885d10d3a47646878a2991c60fec5108a290d6228aa531c07b00ee16bc5318a951526342c59a8cef0a8a159c3e887db222e1c8c89c800101312a4e1018059152634ecba38858952b35746788b1f1a262474888912894c701dc2ad807b05ee0bd414885f70bca0be45318a950a222c06034972494c701dc2d78afb1aa6298c27e8da5295a2a4a531c0770ab617942fb851315f65d1c5cd48e580ee24321a2c5f30bca0b541698c49189a0d1c1a28c532dfa2c92323d7471b7e09dc6a4407b80ee243417b82f50522179403d85d1061a191c6d8974711c731645fa8c5b0afa14ac62b464785d601ec2e885e5061a01dc17b8217043a011c0fc85af07f636c417582f5075617cc34e82f705225d1c3238e0f1ba60e6492646479bee354c67283f9144501ee03b82eb05ee087410b804705ea0a442fb85e50bf20be416c8a6307f60f6403d85110c7a265cb0e8647038e36c4ba388eb11ca10ec4714a6380ee0bac17b821705ea0a445318db1039201dcba38a0294c716bc03b81f905d60bdc10e8db12b6e298c6ea8ded2d961f6c6a9876f297d298eadb82f705ea0bac17c971f1bbe13ec5314a9384e20fe4a9d45ed808e59a2153c0770b5e0bdc17a826d2a8a0a2c5c28ba1229e15fc3b38b9f0d5a0a9a03bc5c700ee179417b82eb0bda2c042e785cb043a47647068dbb04062a0631989fc8bdb173c03b85cb0bda42542f985e505ea0bac16a82d3075619ec6d4866114765ca22f6c2eb0bca476417b821d0be60bd416983ab0cf617b410189fd13d227b44ff83530d7a42ca2f6cd0f150233ea03bc0770bee)) (q (ReplayFast.packedGroup 6 0x16aa625d55d01d1312618e8bb301d1311e28b82570a213116324860b0da219ea621c49125e530ae306851095972b2c2218447185523be47786bd11d52fc635e86b317e130e623197848f5353943d44481879218642408c378816109a614c37f06fa02e2610c0ef06e21c2a60fc49117590e1609283852829306e18f82bb0751204e22b8496829f053c4094c19afba51aa60bd397017528a62578a2898030c5c1d547958f2a454a0f9c5a703e616aa5ffc4f30a460ef40194bf98836108c9224bf5a19613f482c4bf3872e051c8aa47e9849609acb5a8547000a000411291130fd12f96020943697c756acaa24bdba3fe079ca4c4b9180920f425c7cb91171d2f162a792ff239e4a342154bc3882e53ba5cfc5c303fe2e7a5dccccd199e1af46444bb78ec25c125d3d15d2b1648aa5d1c525234e07d48b04ba18d0e28025cfc26b22b52e76951927c9737334c66a86bd191d2e662e49466972f0bc41768180972b0bb4178812502f92e4e607907a97232e4460b86a718292e4635986ad18852e3e6238c190d7a31125c6d40519cd2e2618b831f03b12e160fe8039162125a6a3c896896ef0bec176821c96df08dc8e14b6d889e0fd4a224b6b8a9e171c3e24b6984b2027a5b3c2b322c12d8e231813096c3081c1644b018a8a2c022cac24b22521f443ed91170e4644e400094f480f748b439687e30e5200dc02c854904ee0fe403d97df0b292d7e0aa845d12524f9c0c04645a87a4c7206cc64501b12d7611790ae96b7117c1f9454b89be152a5abc5cb131d2d562dc82032a712d3ebb4817c969b171cb854b4b80b2502a5a4c26b22e12d1e2df965a967b1064bf04b358b8e16aa592c44f25ba0d6423b4b1f8cd2509c20b948e963b370caa24b1180b232fc3929138960f510c3eb4b058a8e08f4931441f883e47f2580c5b128612bee0be838d0b5a2b962d584f10a452b8628697eb26211f362ea87cd227d2a56a1393210f312a4e1189759266d2a2e01f814314ff114ca414a7b8b8a478a4dbc9b713920a8c4dd42df859a0dc489282de94970c8c8ec4a2b86461bd4bb04a2987024992303c3892cb10b7e303835305bd288e30795ae811301240f2808882d30624077816892b3049434a4105820a3b82486c54d23a6161a472c22f28e9238e0ad80e4912f122c213487b844e0b0403b970a8dbf15141fc86de90e309dc11b9388907f09dcb2a483b8cd21932160cdb10b2636c41138dd5033201dc2fb85e505ee0bac16087e70c7a148cb7c8a7f1b2e13fcb0a48378daa160a113c0772ae2089a410c25129bd1d6634891de8bdb08dcbbf4227844e0bdc17c807700d217dc29185e505d618f41dc85ed10ca20ec41b852f107d191e02c8237264a450a113c647012236c42c983b900ee1004113886500ae1d623f6ca9720a629ea3accde51a0235dc01b978e8c8f36c403b95b11a0217dc17b852300ee17cc17a92f50c8e1a7c6f882830b59191e2f282eb0c7a01dc17c92f5022635dc6fb810b0c6616dc57b45ed8bee0bdc29185e505d618f403b80550436089c5de4593823a34b2113c3d905ee0bac02a83cd0436089a250c52f10790d1617b82eb043a597a170c2d305b25aac07442c180ee1002153c07708050a462f294a6844f01dc2fb85e505ee0bac31e852305b9060e2948b8e80ef01dc1138231030636c2113c291054e0b040c1807704560bdc17582331a42089c6c742c1830601dc11582f705d6368469c8227844e545c10e42a785220a9c0c18d210146363a153c2911a5a0bac2f285d123b20bd42e3818300ee08ac17b828b2a2e08740518da51b4e2bec136863317390a460c18077045a08d46d44183823a175403b81831a7208ec8574183823a01dc11f8182844f17dc2f282d705a6074c0ea80550a21060e11e8d2480f700ec91687270e521e6c31c8647078901de03b807b0baa37b203bc077023a01ea03bc07b0bae01dc1708545033216bc6968d011bee00dc2508dc880ef0b8403d80770bee17cc2f282f505d6060c2ea85d7121a1a748ec82271b3a545c28995b710e237dc5708c37187a30e42c986b317f20ae4608422780f617546f682e1044e09dc6a9422785c2151403d82bd057e0acc0c18077121a17cc2eb85d50b5e179416982a7008e17b49db867b09f20f641e885670fa2453c6fb8dc90cc2089c1488344854f17dc2f285132b6e2b8417585e523b22e6c630853318bd0a4619d8c4a83171fb448e418385220b8403d80770be6179417a82eb05aa0b4c2ea85d70d3a47640c1875900aa062c41084f9054e21ec6788d0f05820acc15f8cfb0cf6198413b8c5318960cec62742c185c20b0403d42a785d617948ec82f50be601dc34e890d05c201ec6898d3f054e0b06b8982b7058209dc5f98bff0d662ff2153c2e107f234fc17a85f300ee1a7403d85af0bca0acc15e867b1a4a09dc33082a718ce14cc5cf487b80f6060c3ac882109f20b840c585450b5e50ca0c5c1830eb2015403d82eb0bca175c8ec85d51c1a0ee417b82f900d2062c432475980f61754148875910e3430c3f38d388eb30a4417085450b5e1d648bd8d29264635423acc07b0baa0a4467f87e719dd060e03d85d50522060c3ac90c311c636846ad93331a711d6603d82eb00ee24342f285d723b217542fb85131516060e03d85d50bae0bd42f980770d3a014c1dc85e50bee) (q (ReplayFast.packedGroup 6 0x9dc1368f568f8b1f1483c839d20191f161cc839b20011476ae988dc88df1af4420433d8d76245a0d7c6bd0d86259a0d6c33d077a06b4237851d118e15fc2bd81af119e1f1429c88ad9266477445741af877a0ee4018801d12fe25dc46c851f23ba167c45c81d711d606bc14b90408f8b11bc463857b0afe01dc0d6833d07d60ef4018801d0056233c29c87c50c52192493991b703b622b4468c59d0a3d22b61dc801d11a645445cc47c58b1e234435986b1115a1f141de852311e70bbc8ba48d1877a260c8ee88bc915b0ef448d91dd1159233e2bd858f077a25cc28f85230b3a0bbc17d897b07561acc48c48c7877a06b4237851d118e171c28f48c78b1e25fc4c086bb12661f161fd895e8a3b0ef428e852305de061a28ec1ad1071146e259842c88df0fac3e283b9067a163c41e85c31b5633740d683bd0a3a32dc65e8cdf1156477428d846f123122ae4bf853512e5147619e83b90b1e20f42e185b7211222a40d683bd0a3a0bbc18f8523191e25fa454c3eb077a313a28ec33d075506b62c7833d035a170c46741ad8b1e06b4454851d0c66261a28ec51d11560c8c48f8531115922a60d683eb0f8a22a2459c5290a5a22da454c1ad08de14ac294898688df0e3c19e858f08de22a2455c3270a3922a61dc83bb130e32dc4bb85c3197a16046d58dad191111be319858e854318a432491ce837b248c2958918835b231c58c916b118e0cf4018801d035a15fc0de852d0a6625dc8d6958b03b214b44a1893112f20fa41dc83fb119e257424981ff08de41620dec01d004a22cc29588af146e22e20d6c8c7067a0ee4018801d037a075c45481ad116614ac45c91ad23ae22ac19181b3115a0d3c82641ad877214b42998977235a475c4798323035a246415090409153234429688a8918f15f446388dd16cd24e6299893897335ddc77b8ee904823b6246dc93912761a9c49e48c7aba615ec2be833d0b1e231c46d8b9891c323bc47048db845e233e1dc9080918f236c46c88c70d760fec467433d8baa0cf2623ccdb11752d9e5b3880e97330ee485048dd877a0ee4018801d28fa23563068516916b24c429589388b93347c6678ef6867b0a5419e887b077a147c1f585c90b0a160c46a88b512ea14ac2968987238a22da45ac529116a14bc8e2897691ab0fac14a833d10f617242c28583077a147c4be8973116a14d48e2897e8b930fac2c7833d11aa161c6e88cdd077614fc66f858f067a23546e885c9006200748d695d303a517261f5858f067a23542c3864f077a147c46e85c9197a311c5cc852f13292e663578b9912120ad411088ea988f25fc357898297331abc64e45c98b1e0cf446a88dd07d6161c32783bd0a3e261c4be898d120a1acc48f822111ce0ad42e448d5877a147c1dc8c470b02183465b82bb116a261c4be85c98a6622da19ec33d07d617243e2451d87d6475c8ec860d0b050cf61f585c925fe0ee4648851d0b524a742d387f111aa14c4297852912ee22e448482af23b62e6446c833d124523562e48c910a3a0fac2d387f1253a16a497f83b9130e2414295853312ea22dc15791db1732235448f833d99be0cf46e24c9187d6172497f858f077a32444be91dd0a46146c17b82ef05f607cc671897499230a5443d83eb0b924bfc2c783bd19224774291851b05de0bec0f98ce112ee338e66f83ad196d32461f585c925fe169c6488b9919be4c0a670c58f0d7214ec45988bb19bf0fac1de802b24e619248e34cdd8772375a66cccd91301336e45686bd117133664bf86bd1235335648789390d7a24ea667c2351db132de65b898b130e1af448f48fb91e21adc47d48dd91ba235435788d8997b32f435a86c71329332e66586b50d822662665c98d0d5a262a65ec92b0d5e248a65bccb7124e1ae44914cb78d8e1b044c84ca98d8e259a653c58f10821ae44224ca5ac1e11ea644cdd10c9214fa461c1652231163e64483b91e2a431c2c7936d21d9163e6448f15205a230c1dc90c719123c54816858f07d642cc0a38efd09f255a2651c32f1f89230e62990950b1e42cc1d788c2900b0eec420844708762014a63882c96cf14cc42048b5877a0ee465188b50a6e14ec4b98b6712fd28de8b28a368fa700dc3e94ca3877a0ee429785310a5222e45b388b2993f14bc64ec531117132462d783eb0b5225fc1578c8f8a7622d25b3c60d188d163e859822b19120ee478a902d218e051c01f809d0e3a1e742c78c9119123c541dc90c7191e2d9c41e458f8456322478a83b9218e00fc81690b3028e027438e879d0b1e32461d7973b2129163e2d783bd004a32448b080b5255e100c29394b521de20e42c7884899230ee48638c891e2a323e3f384e904ae419a5b3c02516cd322608e8c89075e208a644c11d216642541cb902c9623080c5884c81807e0f0c3d18723297131fe00e80252a9531f6309851098f7105c545412d825a20ba437c86f11fa0d344934c65801e002c88a911718c931e6048846120e9073611c9644838307040e68032968b01844cb4b3b968a0cec1a98b3a96272c4c85d8b1698ef178c6ff4b358a9e2cd2637d38323f1319e12b95ce98cb057caad4c6380b232da630c2312619317e22784cb29dd316e0f991ab0b4d3166230853e98af42241358f7698a742cc1239094989f0bec29191a08ccf0ef433344f18a4614942788c4d8d32) (ReplayFast.packedGroup 6 0x1c2c3a087912f4612740b5839f04de23820f1c18506b22524883847512120db408a814e835b04e400e802f035a288c8d680ea835b04e400e802f2f55054666c81f70c4604e42c781af0c2e19ec1c78cb7082a0d6435e81ad077a0eec235842323362424167836d01b203744318311031e053c08a88a3119e103c2d0895711c203c40f182e90e7e054411091f281b30d6409c801d005e23dc071830b2ace1dc48f380d9114609561c6859083ef188c2c78617035e0e3c65b86bd07720eec21391670c3a51bcbd188f712ae2384166830b2ace0dbc0f187710e1603cc451838d2b0506f663f8bd88367246449589270d56245a0d6c1bd035a06cc09c801d005e03ac51180e283b7076c4c586cb12d5076e36086c312c506f68d681ad908214640d6858f04fa32dc4c081ae835b076c01781b302720fa4199813504fa06b42c783bd0772248c0fb8cb7124e21bc1d686bb19b2245c4088893071a12dc34f85df0a2206f20fbc27d0a32248a0edc27d0b1e076c491892b0d4e249c0fb825504fa076c0fb89230b1e24ac3538927110606cc09c801d005e54920fbc58f04fa076c491892b0d4e07dc49341db8b1e18cc2c7861704fa220c0d98139035a007401781db0cfd0cce0d9813904fa06b42c7801d005e0cf444188a90666185a454c58f04fa0cf444181b3027206b400e802f124624ac35389270667193c19988d0910722ec936433d84fa163c1de83bb2336220c45481af12460cf449348a9836604e40d6801d005e0ccc4544883836604e433d9106902323f41dc891a8cf70fa40178135102204c230bc8dd0d7a1acc4cc45198a3207de0d68333036609f42c7867f10460b4c30b82a1005e04e41f481350772007435988bb1216122c19f80e5063607da28cc1b3027209f42c7801d005e03ac07186152baa095424585190d921b1c45d89630ac718a43248077239d1466489843b122d09560d98139003a00bc075861507720eec21341db891603ac2c781b304fa248c0ed848b035a0ccc09c801d005e095407243338c2e0cca12ac31b0c2e04e41f483b9005e04d4484833f03ef2b447df87c5201a095409d8ef683b704e400e802f1176259c3148649117201dc8e7861523c106ce2b181b3110609f40d6858f077a0ee40ed85110bbe184c65b81af03ee23741d697a319b223bc28c8c470392236411087f1121114661fd893883ef06b41dc858f0ac6076c1de85110c26220c35e88ea83b714642b181b3110607dc404827d0b1e0ef4018801d03b247740ed86bd0cf6336429589788cf71b241de91dd091e25ec295895e83b714640d98031003a076c0ec8563110607dc404858f077219ec247896711f222e233dc3bd0366007428c803103b247742b1897f110609f42c78cb7035e0fec45a45199106158c28c4643877a0ee461545638c8606ce0d9955d0366220c28cc1f7101206b42c788410d7a21142c7848f0c2e470445d41b3910609f40d6858f0772146433d81b3196e430c45e899111ee158c33088d9209a06c447c8c46917b06cc2c788830d7a21120d9c67b110607dc404858f091e06cc45c8ca912c522e636586c9130d06ce2c788830cf620240fb848f092214641dc88bd0d9223dc47881b1036622e446c88f9857a1f12478c3b9209a0e6c7fa48bd9282259c222843710b6555c4a748bb917625c4359896691771b2435b8994917322c436488b88cf7220c0fb8809035a163c45d848f0c1619ec622830d11621adc45e467b9176182c40481f7091e146444181ad0b1e23c42f9867a91e3182c31383b9239e311432788fb0362413419d89010d6e242a45dc51911e223e449d898322d622ea4c1c1f7035a0ee40d8905d0b1e0fa42de958b13160fec24948f18a32220c0d6858f07721b0c4c18b19218619845b38afd11e12d9e1fd882695fb0ee457e4b198d820ee447a835315fb06c482649839106163c36089831106163c361916b11620fec4574519910607dc40481ad0b1e2bf41de83b9091e1464b61897b92ba1b244bb45198a32257435b8c4512f52bf6441858f15fa25e436086c312ea25741fd893095fb0ee40d683b2910709f441141f784fa06b444181f70cfe249a51bccb712461aec48b898d87f6243a0fbc58f035a0ee40fb48838772163c0d681f7110511be237858e930745ac45b451b8776146a441c1ad0cfe220c475c58f11d625ac2c7827d196e26061fd8cd49107190c8b283b90776220c442c60f084d220e00e802f189514661de83b90a31190e0d683bd077230ac018801d0c85146630685188933163c1f4801d005e221424c86bd1106288cbd549438872254a469c987131a1a9c4c548d1a96e03aa454c61501d5204625b8778857f382c861427d877209f41d7801d057e45440d6897310210eb61de88d084fb06b41de83b9003a260441e827d23ba0aec8b5915112e6236429788d284fb163c0d683b9107a26041de85bd0b6e435c4548943075a09f41918523193e20e24c0c1ad0772422c41e494387d60ef445485a912860eb24b9d0a5047e2bf24a1c2ef0a45167e2cf894312e21a9c4b549438d621aec4cc459f9322265435589668a4f0ef42cf8526923704547df49199232266435b896a92331b0c356897091d71b0c3648990835f06bc4c886c912d5225e30a889691bb26543568990919f163c0d786bd0d5a52d44ca48c798ae)))) (q (q (ReplayFast.packedGroup 6 0x17ec3058840862703643248629077a0eec03b85fb0c162012187c0d9030a46144168381025a192431483bd07760a7c2fd860b086e210214fc2eb10f60a541d54185825a163c06c8849053e20f43578184853f04b40c78b671061063e2c780d90d620616ab08840825b0364018801d004a00bc37786e90259053eb0082351dc503ce11d907a81e30bd41d440d9830a036400e802501e6020c0789557053e063c378814f061e4634458852d12b90c3e06c801d004a03cc041818f2aa220a20c7c18f10810a7e078818510720ef42e5851e831f063c06c80f3006200bc00e8025105e020caab843b1059063e06c801d004a03cc04383fb01e103ce5ec882681e3063c07980f1053e0c7437d429f831e03cc20180d90db60a7a0c7c0f1062e0cf41d482fd002e063a14fc80f107a14ec42040f1907a0a7c0788840853f036429d880e836300fc9df418f81b20074bbc40f181b203c40c7814f8c1a0074012814e831f2f6420040f181e20364018801d03b20fac2c1833d031e0c3c824418f81b206c2078c0d9006200740ec833d031e0c8c34680f10dea454c14f81b1901e206c0d88834853f0fac2c1829f061f0c4c422429f87d213040128031003a00bc8388849105e128c406402b87d600740158025005e07cc5ff85a6831f203c41e82a31045053e5d58082822b189c31486fa81b304541dc840107b60eec08a8403108a0364270842d053e079c200830f067a02040a78217064e063c420852f12a210fc42e418f930e063c4a94313906a157c41e414f822a0a7c0f3830f108a0364201833d07d60c4c2d386db029d0c4ea4c828c829f0454189829f03ce0c3c42280d90df6053c0e4835706dd053e14f81e7004a0cf41c58877051248143f88629022a1004040884501b2263c1f583e9003a00bc8a88587073e04d40a7927f10fd0e7e10883b9003a056c0b68ae30bd6599a0a7c3e9005e053c09a90af24fe1584435436f92fa261c295897486af22ac294852f12ed0c4e08a8403108a036414f81e7061e0cf41f5837d0dc6169c145430f877a148a14fc11507d60a7c2d58313107a20e42948835061e14bc420429f908a036414f86e30dba0d72189c3bd22050a7e42280d9022a208c1ab829f0db6100a14fc817107a0a7c1b783eb077a210418991dd0b510c4e189930f103e180c41a95bb0a5e20e21abc115221e036208ac84503f20eec06c85d106ae0fec270842d02290db61a99566822b0364378884101b21bc41de83b9022a24bc21b892d230e22d21b0c2f1060208721abc0d906ae0db41b0840686db0e7c5d9840f10ae0db4429440f881e0db421e8940881f253c221893e873f103c1cf894f088e255a207c85b10c610ec42b440787d20eec21683ad932e040c260435786ae0ffa1cfc43f087a259a1b6c439086a216a1b0c6d906bb00c400e8025005e201441740f181b203c44cc435781022f62187c3eb077a0ee4187860d0392161c288433d908a03642eb83b92e160ef419e91dd1072211406c85d7107a083c297852910820c3c41a433d901e211406c833d108214ec2eb883c869701acb85433d81b2203c1dc801d004a175c41e840107b6020c5d5860d0a6e20d2199cef70cd23c0a188cecb0cd23b12187c3bd077223520efc14503bd0ba61f6945885bf04ec63242cd83322f6a14dc22f2d6509f61dd8b5a82d30dc40b4426f8c4e21ca12ac35706b9088601f83c483ef0f645c841e38dc628a206cc65d01b1078688a953483bf453c95d41db80ce47b20dec13f2fa906ce3139678835f0fb4b0c41ad8296589a0c2c84501b3163c06c818500620074012802f10821aec4174185904e0fec0c2858f0d7220f20c7c43f10bd061606c8ca7130d03661b5818501b206f448741858b1e036451b415182ce3e620a7c14f10d60d34460414f86c20d2c43640f381b2208a078c0f10b1e1a1407988d30b3e0fec46d40f38d5e1aa44c840f186d61a1406c858f124e06cc354898d123d03662c780d90d5a211206cc58f071e036466a80d90b1e06bc1c783fb196d036606c81bd127503662c786c308de03cc06c891903b65e8c2ef830d0309036607980d908de053c0a8818f07f6149c49e851b2f46177c32086552b5e0c34457892d1262214449788ff12660c3c0f0860501e2189420382cf06da139a0c7c1510b1e1b041de8ccb12ea16944be916b116505462c786c10c1a56bc0a88ccb128a217c28d894281e711bc2c780f3031e45ac0d68ccb07f624f20d6c58f0d820faca5a81bd035a46bc0a885a8835b24d445789310b3a14b4499418f8b1e1b0c0c740f388de163c36180f3031f24640ed916b030b06144ae815182a214720c2c8b1075a14b44af414f87720eec307814f0932109a079cb6708de163c36083bd0776332c473889f0a360dbc4a9862501e606144ba95d30c1a22dcad7919b061e077c14d885f120a062416783411842468a0c2c58f0d8245ac45b91ad061e077c47a81b105bd05462be8642829f0ee41dd848d110904561de88ac81b3163c35e838f003a00bc09c8359035a32dc0d786170cf60364431935d01ca441c0c7890906da0454451838d096e51b40a8411587720eec08a814f08d6109a06cc1390b1e06b40d786170cf60e3c65b83590d7a0954451818503c60dc406e95d511ee03644ab82cd0616559c484862501e61dc43b986550ef2) (ReplayFast.packedGroup 6 0x2d3c05a4735ad165af439a491b808250322fcc71f228e3d8c38c87ab029205941fb85f92bf11fbe3a387450e66445c3f74919875e2dca48bc3972c51245648a8edb0476413a2fcd3b50bf1245611b8d6a922709742c5490fa2360262485d5e911621a7c62d490989fe06c20f2c1e5042d24162298143293524060f0871891ff117421548fd89a6589247dd229281e1edc00195f68f17467c3c5951291f31344398402b85ea00aa0a8c16502a11716215845b10461714282850b178923de1ce84d9033523d6bb192331f3123c62648b2491df512c91548eba4f65dfa473c41511cb0524beb48e1abd2289423485e30a2d22d645a81ff1c290d5e10b835691bb1a5c34784e491b7030c06084688c93192436a867c91b3024c060803291ab1b54a3248d38a462346bdf85a8873f080c0a58397073d22be12d88ae919f024c9ef83f2919b08048244807919a14ec40348c3af3641ea460c633186521060d380510122076cb6481d903d203340688840917b0144074956f108122ee4fd89f70a6a27f245cc633116f29a4a918a9c916b080c0e848b385d60bdc10e971291630bec8d591a0915f143489d48ad82863902079c23101e522ae1188e7091531ba460b48a38456567a44fc1ef0a41225e9aa83f291272eac1ab488b8292051c85c4885a3124582441d4390847108c9dc487f88424dda273c421251a50d49a142d189f6139a167c2d1059d208e2e2882290ef10fc534483d88a65a8a20cc4192621006600c94c48c6b154c41e463183de2ffa206c40d0859176e31a86310bb50b0e1c782c290df39940cc8f5490db10fc61f486b89f20882432c45b07e5218e11f954890bf153c53d433d84060cf242ec0c5026d216e22b89112425215e1cb822f1f79214e84c80a320891d66418875890a3396c27e8e8690930cbca7d48458822196a408c8111f71210e85795111e712106b579422878313ec1e0483d88c20fca41cc669216520d61d7881f14990a5e14b8c50906311842ab83f2905f1d34a98482d860a0bfc0bc89148923023c24848298e661d6c7e2482788ae244404786230aae05645fc94509047153c98e44f789ee4a3240bc8171f49207e3c19095073641ea40dc6ad1541093e12786690296264a40bd449208d20460608b632139203e334804f2bae0f4c20a84f9250a4e62406c66912a9202620a9398900b03043d2d3e70c2d0b3e16782288f23536454c92c48f0b0e5cb404783872e5eea3bcc14b027e38f23b9c0dd03b107063128468803b00740e04771803a31e23a0c01d265d1cfe00e8c188e1700744b446ed803a5682375c01d25cd022600e80888dd30074ba04105803a041236ec01d2e991b6600e941a83cb00740f240f5803a03d20f4c01d03d11a9e00e914488570074215468d803a210a33dc01d26f519be00e97668cab0074a6b464f803a588a321c01d2689182600e860881b7007406d4641803a1e9231fc01d10c9189600e94788c470074a31461d803a51ea30bc01d274d185600e938a8c0b00749a64603803a44da2f5c01d26bd166600e859887e700741f940d3803a034a0e3c01d038d00ce00e80328b4b050c7cc459f871a167625c836c8b231c6c3ad8a92802f005c96a458f85362394b4d8f988783105c1e04587846a4b2a2b3c4ff049a06c22b1d27f2505088ea4383c0824309ac09041678a86159a090c32f08aa059c9b087270e661d6c111812087c71524136822f2a06114c1f196b08447003c1114561afda408a2afd00d2bf63fca293c65906710f9e1f183e68a3b18acb77451b8456206228cc14d2019144622c841929d5139e2a3823d0acd128e22b92ea894308cc5ae44998a1a162a248c71702b24cc49584475806e00ec763446f829a1e12213c1531f31103ea9b8f98802f043c00b440784da07f41168b1c83af075c0ea81a70c3a17ea1f5c01d01825afa1f4c159289a023c22e82e6877b131c2d784028777114c0f093fe85cf0074060804b275604c49f38181172e03dc080935d05ce038a1dcc6ad0d662a8a1cfc10b245e1dea171cb9705c606020fac32f1f3107be00e81ef03ea00ca1b7c01d07165d021b6c01d24ca5f7434f435d951a14e454e4357977646ac5de433d83fe3992189c3130276222a189c7831f310c2e185836c861f024414642a18b7e498214fc0370c7e5dfa096c149118503c634786fa81b3036484c85b921e903662df85b1213500be178921680570bac43d82950751009618f8c1b039229e200ec827003a0fec012401d8056163c00e80d9104620f401786c71082182c15082eb2aa900be015858f003a208c41e86b5109100ae017802b004a036437584a0805f009406c86e7108100ae01280d90daa1bac0158838804b100c012858f01b21b941ae4025803a00bc4118025106100be06c860b005e20c2018c24916b900be00e882301b21b2c35b883d0ac62122012c6c91081007606c8025105218540188809025a007405083bd07760ebc017818f0bf60bac078418f85e60bfc1d4412d81b204b43768a90805f0fa4017864f0cde04d493f412d852a036443d812d0c2a0a84424818f106203641dc83bb112e04b20c2c6d7299904b601288288063036401283b9077620a430a8491084d00ae1de802b0a3d009606c83bd006200741dd8025005e04b42c781850c5219241c0830f105e0c4c41e829f0d8a)) (q (ReplayFast.packedGroup 6 0x51848274ca3aa92328c3f547ef8fde5432653c23714d1328e0029306925f014c06b83d0836f24bc0db4c9f882a5daa64ec46307e532460ff81a3045a5d3a647c2951dce098410197d882433dc486490a302423f2a14dcf9905364032646d00d04823fd2645c295040608644fd4c898276390263fc579182520a622e8155100908a6197815f10521c9ca1d800b001235941144c799c9e38f470c8e2d17d242b23bcc7791cf2394c09e8e428ef330ac3bc8e4e98eb023c31a817127f24ef405c4c6fa752247a636c32f047a5cda1b7c62906dd2ffe2a38bfe98d704e409f92691d69316662c923c98cb59b40564c5d82be4e149ea4c59a2424f3262bc2bf1239313e1809650815705440554c4d88425e5a625c41526212ffe09f8453047a2ffa623c25f22d93116309920c9857052c0a28f98981f00dc58c47338e361cccb3292328abb1574607400d8a8a09dc11c81a325a600340584bd980a64834afa898d01d5195e32b8bd8984f042c76749718a12309a3f2c3350cae25c2072c0e52bea1f923d2c4630f4920e632f8838984f4d54467411b8e8e1d243998639283a046a610c23f29bd30663128c1f2322536260bceb507ce3be2546c25315190b0e13482c297ff2ffc4064c0f889e5f2a5ffc32f288d2fe61f3900c97e71e4c80643e7847a0f9a5f6c03d26964cd25f2cb0120ad2f6e22792aa97b319641f94bd789f60ecc4ed476f8b6a5e1c13887db0ede48fa5dec6690a02500c5de87a107ca58ea5ded48728050dfe0a584cd17790dee1bd837f2b012f5602f809127e647fc8be828b240a49740f680d28267118c0994bc583fe13f4a7f4bbd82ca31bc34446df88a61b7a5ddc23f112a0f945464bb9808e593404140c98cc2198c84c4019819200625d8d013215e092c77c4b9ba6ba30dc0724b99898e29fa5c8d72120f52dce1cc898096cf45948d6916b22ba530a14ec04105392d6e970922a90030cb44004b4f89f606c259dc41712892cae229844f1fad2a4e1da96a494fb26bc53e843f08722a745d98a728b2309c41fc8549046216443f5872715252ca620a818182aa0602593c03b27012c96966856a963b4aac3cc4b198b62541257ec17b0d7a277256fc4d115492b362689656959716fc1564aa587ee115409e87ef2c950a76280829d2805060695a93e72cba0602551c2f905ee01a431f4a93800244e2381c44f07ee05949548ade87031c0c1c086f8825b0fdc096490f8462243a096c0370259064e9e48192952300840754a8f846229a2546c14d2a0e11ba53dc5e32f8929e60b2962a8e7b042c39e49c5848a2712534c44f11c9291e39680ae94770fdc3f44a3789fa416a517c15f2c9528b61468c5c945316d420349c5938a44a2511c31d176607624fbc10b10321d5438a8072938b1f448a7954493334fc439786de932b1a045d6850f245526461cb8249160a1f6c3b791bc8eaf13f40ff85bf007a1d5a24cc2570931106614a822704ae0f5c286841926a5263628695ea93171d44ab68818829f053cb008efe930f16ec4c1c39d130309b411885911de925fe11d8ca292fb58fc8dc94ca8f2f5a2c3cb93cc8a9b153434d865307e5162e27c848f0b1525ee0a392b292f342b41238141013a1c843b0829a91332ec444c8bea92ef457467646c595961b124bac3ed08b6116429f858292e324ec8b1809307e525aeac5931092d30a1c626466dad1e19b2189c09506250aee09d9140804b0aec012488b911658120ead15d03a90e9617b83a492cf1734b6d43eb81260faa2cfc08f0b32172c2d0859f0171085617e821491c70144471496380ee5642218c4312b6121f62ad887c89e3091c5f9408985f613c2031c06301110e9618083a48c9718bc32546d981261b62144c30305fe0a2428e495f85f601a2066c0cd003125762f085ef0cf90a66179830304390a5e14c8297175d034606880188cb7196c209442f885e41ec1188ef8885f08bc11d8eea820b041421746c78c66326a362cc2715991af635e8f73203a057c7e646bd82a23d040b08f328d731af435c86c10d8e2a8a35cca590d72296a22fc45f18b107568d6916b03a91afe35f86c492af4934b7f97710d922a92499ca57148e0d0454f481b94ae206c54f48bb917624cc36386b5154924ce54e86b315411af654f8a9d0d7a295a365c34312651b1636286cb193519b63f8866d22c525565dc895519a21b1c64649558d821afc35c8c8a92a72cec5938b2b06822ca24a8d5cb07725dcc52c494f93fe27144fe47c797da1f1c5e9438d871a0db24a4d095045e42ca4a2c03f23dd241e43c890692872e6cb798cd10d5a322a483c903216504d6060932d0269240eb7f95ca869f240c29a890686870d3c1a194c0869f28b41a78a3c9177295c52c86af14b9220645d835d86ba14ec29b8a8e90f328bc51d834106a628b21c4c38d071216aa425c88110f210fc42542559282303c12a8c6d068631d24a0c38f18d6303a49fc6ef0dc6316ca514491a5da1242111c417044524f61168be48e4b01641fb8cbf0e4a02b2090c22f024124ee32c833492731fc43368334926324c45d74935809654f2499ca05140e0cec504493197aa1ab45eb492f801653e20d6c663035a0e6c0ae941f06c923f60b2814711f924b6ac792329257233c2c149278dc648d2452c14308a62292491d2f10eb904b602c812c923f) (q (ReplayFast.packedGroup 6 0x7c5a28ad914ce417c2eb83f325c613942318fa88eff029c03087e721862f94030418b87b227bc6508a6482e73a3c5808e5c80f701843bf817300f60fe413b818b20191dfe030858d014e02546a4877f04ae175414a887b1ca2005e028820f002d1dfe0b98061014e31420b9c061012a352414a887b02e6095c2ea81a79af22b820b9c06102e6349c814418b8476062a0b9ce5102e611ac03080951a9233e414a887b0b1a083cadb81f707b2141ca90808b01ae554452180952c2e2bfc6a941739ca245648124061823a05cc03080a7015a069cb8e8f00858b1194233853f28a505ce162931702e50f0e2c387af22850b160b985930baa0b1412b8d2f15c10b161fc8061034e016468e8eda834f04740d38cfb00c201641fc8c171d8d069e0b993171d9105ce08e806107f2029c05683c3034e309c76784d72e3a0b147838ebb215e052c9c381731e3d11b695f926e834f018405380ad08da069c1fc810b09ae01ac2d8829313825c7408584d7058a3acc77b814b270e26cc782815d0fca5602236c061014e02b40d3854507f23b1c1da9427082e1e843cc87d90efe55dc7668ec708d616c427d96f1275e11b476985d709c23314bd28cb88c2f0c141798112834f0f0c0308ec919f2029c05684d70216164c02a806b18ba05cc2d8829313825f8c03481a72b921f94060866b2dc204e49c38d3680d3024c03488d882e70304049805500d60fe4053858d08c60fcc0b995812b7e1f9446c82fd12bd05ce231815d02e626cc09c86168fef118c3fb958098bb01841fc80a7015a3b2408584d7058a3ad24d9d385254d0f0e7888061014e02b46a4824f89ae3b6c01c806d0e1e1c6c65484fd049d0b1609f8c5c852726bc4d283fb135501864d98061043e3872030c0a713660a5443d858d008e083c03085d504ae005e16582c506fa5ce41498303002e542a030c9b3043e3be44d98061043e356c78880a7015a135c20b93990f7e1eec3b0879d0786001413b94bc9ab726cc10f8ec8997f5f1c85949b3823a01840538edb09d21e843b08cbe907713ec41d40619366087c0308f008d07175419ac25715c101864d9821f1c3a33e42c980a7043e02b410795b703ee0f645e0912301165e7c283806101ae356c6a982ff0bce0cd43414d53a71e4cb49f349b3823a354c780811d136638724a5c27d1295357609f815f25fa59024d9c2d1023a07dc20a80a71a92135c65f8f111df226cc9cc4d5b87f21faa6acc83d02be4bf26a9c0a7023a02b2645d2f725b9306634384cf0c66334a23ed7870cd211f25ead76d21312f160478c1896cf01ac645400d87f20032589d48d17a909161228bc4932b01544ca42e782a60b9a1aac35516252ca60238b6692ff05044bf4adda2ca2ca22cec29515b90fbe1f7859c9aa30fb4bde4cf98bca35421d2c2ef0749241e23294ea835b052c0d6461f8dfa241a2edc61f0bb50b9e04982e683af59a40eb47a9876a1ea2420c5e91081305e67c94268fd7305c788442f806e0fe413b8549085e1faa33cc6250cf135462ee85e30bbe37aa07ad58b22ba52aa034c0f500d1353e26a89428fa709dc3e94d499d922fb47fb4d45910e4eba699c509084a4832696c6332a452db62a28b6c953f2a744448a9e96db197c5b64d27806e0de262acff5170a4002628c7e720312ca68d6958b01cd298e129809c8e6b45cc056472d82be27443ca8a1c8d134daca8b83d903ee56dc0e48a62878f45c478142d187b24ba2056cf0d19f60f1c75482d1015a1cd4628868902161cb498f8b288e5b042c59397b71ddd1a2670b8e210d121cb43e18c551c4a32de2e8898e98ab13442dc8d268e6b315405682d11c3a1cd401d931f1e01315605685d505a2115c26e957b122210641ed40ad815a3aa2225c4db08952ca6bdb8ee8945b03d4089472999da095485940ad85a209dc9b783f9015a1c9c394875b0c7238747888f9b000a4ec49f642d185a23aa241fc16516510b4641f82d10b1a315465b8eeb1e1e09c42dc868909a21cb43e18a2d09c63c54693c39d0c661a1c3674cb78b5e17447758f0f1e2a1a24268839d0c661a1c39687c30d9d315641f82d118a3163426e828d2b6217447758f1504e20e7426d863318a231541b59522907f0b448ac8eeb1e22338478042d18b1a083c16885d504ae5cc416592f506d65a547878ce31e290b4675491591e223c0477c85b105a10f1e67d83c7107e3aa2594c15f1d7108a609e8228907f20fc70e473582161cd241fcedb007201b4387875b196d1cd666b8f0e878f332c1e38ea8830311740c043c799f6456441f97311e1e45647808edb008213fc77c8cb70eba1cd43ce8eb516520f1a41fcf01107e3b6a690c4dd102520fe41f8f1085a309dc11e82d12ce2213a68fd2cf02165ed268ec0392a2a01b2689c4dd24d61c2c4094cfb99f6409254bd551152d2996adb83d92a42299267fc22b1ca22d548014cfba2e63b2267cd1d50f3133960ea8ce38b6e4a82670c27122e1334e66989650a99337eb3d8f68977b0574b99429b84b624d414d4b2988ba2ca2408cfb902a62042064d07b019242524b3cbff20f51ef63de83c08503052c20b8bbc81130a04044896699bb2ec47754cdba47e50ac3b34cd99062512a66ac397241e551a667c15f2da1332e76d8c911dd532fe65b8ea8997b324482f4cb79df2161c76d4ca99df2) (ReplayFast.packedGroup 6 0x29c26b8417051a15a4138858706fe4dac09c80d901ca3f5a1bfc00d082e135c2b4858704e2163403080a7051a0f0c03d8e3d06fe0364722456980c20f0c26b800d082e41ec0a5858d014e0a341da83f90a9209dc6ae93db01b23eda1e1c0ad001a0efc0b9c0a7026324d40a9917326d603ce36c80c102a6012c1738b9b1382572409840ad801a029c056873509ae02b413880610b1a029c079828d02e603640798f0e82e70dfc77c40ad814e0f0c056800d00c22e42072c1652b524f5c05740d98e5e2884270881e8153029c2b4809502e615a407280a904e201ec03083f90b1a1b7c74b936b2a2e054c1158fe1215e057c1cb80d928591cde0a9936a8dbf1b7c05445698152003405385690e6b5d54056456981ca42bc006841709ae0394054827100c21634053839706fe15a478f828d0e5f288450e84e1075d15a60a591f0885f0e5c7e140e5801a3384054c0a922e6018400680a901ca01ec738936b213208a60de81531f7103960548095014e05cc2a280a9001a01ec03083f901ca105c736951726d608ac0a98fb5045241ea072c0a9085e151403083f901ca545c9b5822b02a641ec2b482291f69180639b973c8ad3151426b866927321efc3ec967d0ad242542d7910e81cb02a4217804b001a1514030817f077e01ec1fc858d1cda135c6ae8e3b02a65124060846301ca0fcc8b386010ab110be04a80a7085e05cc09c807b00c24dac7368595829641ea217d173001a01842178417211910be1fc8061001a15141da807b085e4dac0a984fb211a2cac3d4442f9cde4f6c73640a98152018484840a9814e02a423580ad2eda0032054c42f001a01840798bd4801b003405485950fde1cbc8b990be8e5f1cd4006827100c2163405384d7051a288427087830e5d1dbe06087a48e6b003405485950fde01ec03087350edd1fbe10b80a300f6324472e476f814e1dbc9b5815302b204823b7d1731d051cd6138858d014e1cd49b58153051a1af40bd89d08e6b39d41bf8e848e5f0ebc50e4595814e165439a80ac8b2b02a400687f509ae09c4030858d014e165499d828d14420fec397459580c2164466540a9801a01ec1fc859501521dbc743936b0272054c0ac8fcf215e432c0af845309ae1fba3b7c0a90b2a0034138807b0b6a1dbc408936b02a605647e59635214520462da827119b639d23b7c0a90b2a0034138807b00c21634053876f1cea4dac0a9828d1f7e20540af8453133102a62ca800d04e201ec40891730d12205c74b90af09ae0e5c1bf814b01523a7436c8e46902f1a248b9807b1d161dbc03d8e76902324542cac00d0b2a1fd678087358b2200322cac07b014e1b7c05687f509f2165439a807b1d1d1fd695895b71d151cd68ac90de8dbf135c13880610b1a029c1468a210dbe1cbe2dc8a268dbf0fec50f458782be59049eb93f0801b01ec030872f001a41ec36f8e692a2e4dac12d815302b241047d890830b0e0cbc3af87372a311b7e36f8217aa2e56dc1ec978a801b1cbc030800d042e45cc841421780c201ec0318e6d0393545cadb81f707b245fc04581c9188d018e04a80a70e690036397807b00c20fe426b800d1cd2421c9b585450272054c7d88d5920f5003600686890dbd0036235806102fe00349b595b703ee0f640a9917f01c2033c83d808b00c629148c8821726c60bb49248878801b01ec0308e711cae4d4471d815f08a60032397c0610786420436f806122b2423236fc06100f639aa1e1c0611dd603ce03083f901e6152413b8ca2853705fc6d8829b1b6a330a14dc1f7082a4f64847418b96a641ea03dc18b00f60f0c04a8a9519f501ee397818b00c21b7c80092cf0e4e1d6c03d8ec70536062c03086df18a91cbe0c580610dbe4004967872704e601ec67d901f2f0e403236fc3c30dbe1fd40c58b8501463fda36fc7f5259e1cbc1e1807b031633ec5888b5526a2001c5ae86df1f311fd60c587d380c2400a1e1c18b00f63b220c5cd1f10221f4c05180610fa601ec0c5908d02160fe43fa84d700b2018483d814b270e26cc0ae83c3102d20463e98d1f102245cc030908c9023042c1fc87f509ae01ac030907b02964e1c4d9815d102216c414989c11f6604c60a980c1026224ecb18491580c2311a3e9cd1f00f610be0308eea8317029c0b9c46b0e6901ee04a842f00c324540c587d302e6018403d80a714861f9cb988829012a029cb908c7894870fe42a48e75105208ec4afc2291c7d24563e9818b1d16062c3e9817300c201ec1bcd5971d0105ce3e9817303160de4341c295044e340c3418e8e8fa701843e9807a82e7018403d81730fa7042c1fc87d290e34e44a7e47398216135c39c47af812a0524198418b80d6062c0b9477f81361b7688895748317062c1bc80a70b1a1b7400bc2950582095c2ea80168dbb018405387e72185062e107858d2b6e0f64287808b1756062a330c14704a6198443044ef828e46ec531437980c20fe413b8379047e00140008c6482e713bc0b986dd00c201ec82b959720bd1b765f6806082e713bc0b986dd2e620184438806100f643040b28b6e8dbb0184277809520ae2454b7244ef82e601841688bed1cb905ce3bf806102e6014c030858d22b256dc0fb83d914f64b6c95284ef01961ebc5f6906281970f640fb80cb2aa2062c41286dc8f5f16c4030807b1602151404580852326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x474780800d2ae656dc1ec84010bae457479480a98cbe18cc65889370c4a4722036c11d00da006c788406d803601b4054811d1e0502a608e806d0036386c08580a91e0a0fdcace844f0e4e4fd40038cd68153386c08584d727263acc77b83330296093c4e0827509c202a213acef71e1619fca6491650c660e6c64d424f852616f478584e1135501b608e801b1e1a047400d806d1c3907ee67489850cf1058e334865f197d01b615e801b04ea164c1278cf90216135c6978d2b1df2052c334854717fe08f475a846301821854202841d0826483421484f90ad6264c3e887d70e1e1d1c3d8914700da01cc3bd81970892203400281fb0726058c2998451076e176a15ec01b057a38721bfcedb007201b410084fd0e1e1d446d142bd80363be40a593871e1d09d608e812d801a3c4a054c9ab13862a1c3fb80d5070a4844519401b8036424405387e7003602a413a812c8153006c054818b1d1d02a6054801b025a173c15e8e8707b6042c01b8cd72af6434215ec01b1d1e0af426e8c4d1fb10af601b810b19ae4392096c00d21d502a600d80a9025a09d6ab990c2825b003486b90f503ee0f6426b841527b243ec53084e12a9e43fa054c01b21be44f47474069a1be3a3c09690e480c704ec9b8401ba6da01a400d80630152420405385cf04ea4bd4ad88afd0b7a431a13ad0bf09ae114c54690a08153018c0348fc880c7006c0348063015255cc0fb95b722b209d4283908d02fe105411393d9211e36d466c427583ee1054ab9908d09ae04ec2298821208502a6ab98d6702fe07dc20a95b70c32089c8ac841d1f6a0c4c8fd84d727b20fcc7db844d08c2537c95f82511f49018e113806900c64ac403080a919f2141c06cc13b01b210840298d03251a08fc2a3809b0e421c643ec82752e1e2d6a054c13b01b21084029813b1cba0944a3087210e321f6413a8e8d08ae13742a38b5a80c30184720406380d20af40548062817b172c27240a98152062c74540a982be04ec04a84d708a602a4083823f23ee02f4a6f40638276018c06c8e8a80c7057c09d84d708a61ccc05487470216397401e825128c213f4a7687210e32197c332875500c50af603482bd00c2390a16fd13d1c890af689e8e40803701a400d801f801a431200dc2df03ee10540069159003e006c09d82bd2136135c2298c20857b0f64107808b125e26f200dc3d900363eea00fc2df22b207dc20a800d003e3eec189909b2096135c2298820803f45640fb841507b2003405392a506fe057c602815f07fe100426383c3020e4d94045801f057a0fcc258823f139d0f0e0af813b0152032c128906c86ff00347d68fe304a22394412844d07e50b7e11f8270857700342688fdb1d22042c15d4271801a1cf4748418b8276036601b972c817b02f420a88e2819746ec04d406980d2032c06c818b2102062c10785cf04e220a485f4271847e135caa485f904e213e486082df150614dc4fa42df89c22ca444042718292135c5a990a0831755ccadb9159211a13e413840d9819601a404980d905be5e6482094610e421d840c59083275a11741f9832d0a8654fa0c5d04109ae052427e818a85bf0b7c1d980951b260994509882917e90b7e26b8149012a173c6c995490e321c7c8a3826508d60eccbd68a11142a284c33f855d09c228da06cc0450582030404995732b6e07dc8ac8425083a03648228db928c218548fd8719212e0fcc88b932d26fe015c33340d9ab6e13e4ab98270819701a400680d9218a56dc8ac84f90196426c138c4d70292062a065c3d90037083c045801b01950366034800d218a0f6404a823f2b1101a603480611cd501a603480d904e20b7c03088291d050b7e03480d904e244f474042718b9e089c4148271047e09de39e8e8a84e320a467c805109ae052489e823f2a921c7c8a381b904e212ec27c8b531ced09c6aa4871f228e135c20a841d11ca4e6473d8cfd0c2906e60a483d107fa10549ec93e9273232fa06cc00d01b2018474440d9801a0364030887f1d31036600684d7029244f473f825316a6552427c871f2956451c404406980d203640dc8e831cb64eb41289461065a2edc39040d980c221fc745406981b2135c0a48069227a21445a98e7480d3173c113958710c644f40a484d70126029c38f914704e201a42fc8e8c80d3483402980c10c061554289861b01d25f8c51c806884e31054212841d079211e422683f323f618ac17983030c4e086c16e41b980b200dc92a809518ad036600690c5016221fc87040b1801a44f474840a982be1ccc3a38cce80f74524aa440638292445401e815f2a320b7c0cd96b7037101860858776801b00340308cfb0b22018a030c00d07f2018c054806100f64dac0a980a31f32114c10b9019076a0f8cb528ff2815b1744887407b80f6003472840618152018c138800d00c20fe4056936b2a2e054c1158f9904be114c34480b1076a105c1f190af0a8a4aac96b40b197f2407a056c0a9001a01ec0308e55016202b47cc40b187f20f9c72740ad8096054c67f809e8153018c00685911d91018e3e9800d8152156c030858d014e02b402583c3001a0a3403180b104e23f540af89d102f61e5406c8a1d098e1e0c072c5d1080502c61fc907b1f6a4544429854904ee0cbc0af813d0456068c96f80b10c021d7a006c3c3015a003403083f90b1a) (ReplayFast.packedGroup 6 0x42c00d97b52b3901a6030806b00360a5403690ad22ee040c1bf828110fe01a21bfc01b00da42b41cb806100d61ce42c9406980d23c5a140c06b00361cf42c34103803601b48568397052a45dc030810310520a04b8e87391e090a0639e8f168207006c053817b01b21cf441f40d980d60a544e9925f020501b6030801b021613440b2959d0e4e1cac38d8f63033a0e5c85792591df1018600d806100da03641bf8281215a3a7473082490c010a0603680d906fe006c8b98e8b1cee29e474740d980c2006c14a859d04ce0a0406c8e61043207fc4f2428180da4564adb828121ca42b427c90dd09ae052c5a98f0e8503006c0369159050210a486f4281803601b40fb9159082a0a0453c83f70fd23c32140d0ab02434f6477c406d80c2006c0368121089242b474e8e851cc209241408e951d3a3a147308501052a029c1f4817b1c8a08641d9815f0b291126030806d0242006c05384d102ca112473190af1d0e01045528e4707d23a5c0a594168893018403681210c36006a090c01b014e4dac224813902b2054c05e83b302f60484856845109ae20ec51b86bd13b511468648fdf02be2f5a090c4d102ca16fc251406d80c2006c14a859d04ce01b406c8e211d3a3a143828e6081b30a540538165139e05ec923882914120e5c70c83331cf101b600d829504ce167406c90e50036029c214806d105205ec09040d980360a54133859d08a20364856839708e2051c04d87210e3e1e247b184e709ae19a425d8a8d2a1a0d94226815d2b99139e83490c90a0206c2238cedf1e0a3c5c26b847081b313440b284e70666036485544e79e1a29e477c445180360a54133859d014e20a40bd812109ce3b7c782883f0a022dd45248b7a82430a54268816516f2138c3c1891881b3051c04d91b9122d018603080d902420dfc747412181b2018400d8e8f22b2048486f40d980c242bc00d80d908923a74743953709a205945528568889342bc00d936b02b2054c7ec862b21a206f487840d980c20362214cbb106663c42036d0af00da08c478640d9a15e006c14a8bb104c6036403681219e2243942fc876281b320a4053817b08a23f62036d0f11e32432c2688165122e46e4a584061803601b4030837f22e61574745406180da006c2148051052a098c459812119f23a2c958887f0a0e387406c80608853456421481218a921122036c01b00da048430dd5370466186a315c15f15bd186e135861b22e23a1230dc26b0a8e05941fb80af0e4e09cc9e2895f1ce904869b5815902a615740538b49024106260c48a088c2b55242fc90ac80db006c036855d8e0642b42a4c5bf132112ee14a83970cd2052c58b8b2314e22c6a224d7270fd23be2036c01b00da04e422482330aba1fa404d83f70e4259d486444499052029c0bd801b052a098c119844908a3057c4e744299e1a1fa41fb90dc80db006c119806d0a923c32036c01b0466014441484bb08a201b421446018a8e09ac96f8e8d0ec205941fb8a468bb73a5c8658b2721e116560ff8b708b27006c14a84d708d602f470e810b040601cc38691170b2656742df8f1e8b270a4cbf191832a4e27ea2c8c261137109de9fd8f0080d301a412582768b0f029c0bd82951c3a20fc08182032fc6460c4e640bd87fe02f420045699fce2c9c723455d96923c0a2a4c7e1217d12ee268801b0976139e12587e1218112ee26384db09a220ac79144a389462762036c0a702f6006c036815f027627642718f1513aa1704251c3fb13b901b600d8295014e3ad4036817b13b2275c2718add13be10dc8f989d521160fec57e4451885a37345df4449803611249b88fc888932d247594429814e05ec00d89b502be01b60b2806d0d7909162df8244882728245088a71143110163a5819487f320f43dc8a2e87c7268c5288439149d0f5e4ee89cd0546274a1dbc263176228221bfcb0b07c50cce2fc9548857b137422b92092a8103ce1cb969680db3ae4ac98fe6803701b48b982bd023a03cc00d812c81e7047407942298c6608a2079c06d0b9e03cc00d80a725ea56c4414817b107e3c543198f11045313ec2de8b8322ba2e02079c11d01e505e60af81651fad03ce036801b01e6456478040f380363c4400d80f31e0201b400d80a70b264ac443f817b107e38741bf817907ae141c6e68d2f1016139a0bcc87f107e040e085899c81e701b42e780a72af60f6c044c45709ba173c21092b1189a4e9430991e90112128c25e8697225902260818179132e022463b406d8666423400d806d06663bac07983b704524daa1dbc4d726d604e441d907a81e701b400d83331dd6012cb8e83bf014e06f471d815301e6027a199c01b066604747864333823a006c0068f1300da006c788833307821e641da8f0f07ee2f6a199c5cf249e3c5432f85bd039318cc54f406d839201b484641c980da0ccc1db81c921010f8e1ec8401017a5eca1e1c88727d10ede199806d076e39a41e190850b2a4e1a1e1d08709ae1b644b38fb0876f0edc735810b20f6052c26b938727264d447db43b789ae00341db8e7302164e4c36c8fba876f493c40f83af01924a1a1c9c10b27250e163128994866701b415ec01b1dd5093e84a97b90b7a22e2036c01b00da093c006811d1e3655cc781424f80da006c006824f023a3c1cab98f24849f01b400d824e84eb155c2aa88ee849f)) (q (ReplayFast.packedGroup 6 0x600d938700023872079c0af0202006c2a7809307e611742e392ff0cf6027c0798dfb1e2e3a544678037227608ac43840af803619ec2a7809307e611340808131015e052c0d693fd218106b600d8f0f015f052c0d6800182ca135c9ec85f9015e48cc3a28001276a547a0d6c14b1e02059426b9229015e1eda098c01b0cf6153c04983f3089a117408090dd003613440b28f0d028e02bc38c947f217d02be1fb85c7222e1eac05784ab04d21a14a1241018036153c04983f308ce19ec2e380a701820404098804b02a624e44578121ac620e2417141018036153c04985c725fe19ec0538101035a014c04f8aa3119e483420a812121590a46afd8f00835b040477c9597214103ce0798f0c813f171c5e082d107b2027c17582f705220d5a080c01b0a9e024c1f9845d215503ce745810b006e335a04fc54f0b8e4bfc46795b680c31394bc0401b80360184080809f01e600340b390eb09ae0fe40d641b987b23e7cbd941ad801a3f6a0b3c00d21c103ce00690b0813f03cc0a9876f01e6012c0a9809f035a006c0dc83970202018400680a7067209c4173844d062a3a8c0b390fa862b003453c880d1d3e20bc3e04271801a3a640b390f284cf0ebc43c41b9820203cc030801b001a42e485787030db242b20d6c73701e50656053828d1fa2231c3964181852a029c14683971c9209ac3964101a2e603ce080801b00c203cc0d641018202018400d81950301040600d80f300c200340dc826704e20e5c08090f50e723a8a080c01b00c203cc0dc826704e20e5c006888b0462026c38f8f63062a040426b873d1d310406445809b0e3e3d8c3908789033e58a4085815d02023a6218ac00d0672067cb14810b02ca3a7a138c00d217244f473f426780360a540798061001a3c9478d8e231dfe135c334810b2e3a54c41cb82490296104cb218f090e8e099c20a899309f252aa0dcc01b01e601840ca81ad846209c20cac01b01e601840068f251c463bfc08583970492059c79095b10b5e1c420b3c10b09a20594ace9383033903ce030801b001a03cc0b38181046206540d690f51fd6135c0af87330e8e28ba0d6c01b001a01840798167030208c40ca927f01361c7c7b18333001a28bc7f1866916a6577c27c95b71fa1065685c8fc709ae114c63d88e50892429a0c0c00d1e4a3c6c75e8eff09ae0fe20b3c0f300c2006c006915902ce08c40c090eb028e0e5c0068195035a110c8f890c4835b051c04d871f1ec600345178314832b026c38f8f63001a06540af8314830308c400690af0fc2429a0b3d159001a3c945a48f0881e7018400d800d01e6118c41480c1030208c4445816721ea42bc26b95490e421c7c3c48f63035a47e487f815d09c21fda0b3c00d030208c4022809b0e421c7c3ec87611ec6451c0b38397037205740cd833389ae43820dcc8012b01059e049800d2172135cacb90a72b6e0f640dc8c9d09f216bc0b341819e4a3c6c77f84d70cd209240a58181093e11fa0c0c14b072e1efc3e087890e9a0d945de950c820319a4b3f813281e7018400d800d01e60404118888b03020dec87a833321f50dee006833901361c7c7b1914723f205948799399082a105c0fb90d28303003430a90b882033c942288f1a81e703cc0538045018205544948b5f0302038c5cb8101269e17ac04140f380c2006c006810706f611ac26b847101e63c948578e7d19a903ce24e80c109ae11ac08380f30462222caa492d901961c7c0ae8f6316c6067c06b839703ee429c65f841714dd03ce26b8eff029603cc24fc415082e07dc784447180c2006c006847108a23c92238c4d708d6018400d800d04625524199871f215a3d8c1cb888b033d114677f8a791e410dee083806100360034053810f08a23c6c1bd90b911160e5c04d871f1ec6067c0ca84c7067205743fb445188ba05549d68b5f27ce1e346904449882a07da214c429027e052475e4429a6563c6a1f4c14901950ede13589d0876704b487093d921cd0dee87a824b1e350ce626884d721e50c5e7f790fd17d2436a18ac7e11fa10a760af81651fd1040e20b829c80c3006c14a80a700c2040c19c807d052a0ebc2708691062a172c0c7837b236a0ea4177831706461be41d9883117590ece14a923b117a167413386c4867320a406c410380360ce4030924f02061b64214808f106219fc3c1810b00d645f44d180d51382492443c90af2166136c2e092708673018400d8295014e0ecc36c833900fb0ebc01787950d22138403e433987660ce4030801b076e0fa2214c08f02b2344a1f4c78322e601b452992270b7e170c75243b78096023c2e584e10eb20564b0d88268673018436c801b052a4dac0ac924f0f060ebc19c840314a616bc26d84d71fca53cc87b433980c2006c14a924f075e1e0c9b581590cfe1b6441a9517249e023c418849d244e0fec19c825f1652296435c8cbf10f214d40e78a548767018400d82950206493c1d7410380c2006c927878302050dfe14a8bb123d5040e14a83b681b30ebc3ca898880db136c26b8e9a80d3056c93f89ba80c3006c030806900da040c9a8917321ca029c0bd90ad072e0dfc0af80d886ff15747ef42819ec654c2081c06100da0a041bf801b215a01a4a9b810286ff01ac868971d0bb50a0600d806d215a01a403080a707d24394081cb4b1f9a16fc24f406d80c2) (q (ReplayFast.packedGroup 6 0x8c494484fb024300048144061876a00047cc9009200e13ec1fb8455163a088200fc01b00023b3c7638b491d85006e4148001014e173c97a95b118a2029c0bd80011d9e3b1c7698ecd02a208a2000c00d00360004030801f024204b40989317029e059c26b8393262e00340c0414f9fc639247e3839f1f7504c60008061024204b4098814f001a062c748414f801a3f8c89e8e488263003475e8e23032a3c6a096d173003e006c98f842125620184006812d08ae4e94a1c84dd0b021d04444814f119104b60008061024204b400682bb21cd04b6030812c8243007c00d82170262007c00d80610002003421483d9178207dc20a8165024253a40c2815f037a0a7414d873308a61d1c47288f7048641da14ec3d929d22f04836909b21f2090c2e1839d04d6525a0dec3d929d25ee40068d3d1a763bcc7948cc30c660c3c13588e8830b3af47dd8fef173e3eb20b2c01f05a2006a098d159003f0184000800d014e061409882df003e04740c08165219a429c84484d7072e231c1d14165ae3a00340b2909a832b042c26b939282cb057c0068e992172042ca69813d072e1012098c1850262000400d80a708ae059402581592c3613744169742830b0184000801b003e45cca46800d2a2e096c0c29089214e0e5c0ca4185801a061414e81bd02cd0a76afd8fac830b00347dd81bd2135007e0008061003e05960068061003600040988165218a0184053801b051a000422b84dd001a0a74260910705c2152c1d7818485c3029c1468ebd1de63bfc0af826b065e2dfa14ec061014e0a3400680010f2a1a540c2cfdb212609acb1990b082cb5cc400fc01f001a10a40b2921921c105960068ebd037a3c6a098c16500020184053817b023a029c146800d053a0edc098416580360004030800d053a029c0bd8165030a17441704185880605960008061001a0a74053817b02ca0fec4ea416580c2061400680610002029c0bd829d09c6059440589dd05ce15344f142e78d5e1aa44ef888913c10616096818502cd0b860b284db13b10616acb801e82cb0c5c794406180365e040b2801b0a9e171c97f80a709ba13841998d3300c2023c08e88310cde19f4a1281f328ce160cba897e480c3006c0b284e10666137403085c70a9e000417384e116d613742e3854f05c2160c0ad927f03090b862818ce7004e014c699854f0b8e4bfc88f83c918b61a5c25982e12f190596030801b0002029c0b2831503df5e042a7808f07e6171c97f8491144a04740258aa3186a237446d879103e207bc8d5431580365e0400d8165000245cc18a41f18b4e16a446888dd03e207b446d8032862b153c04783f3144a171c1718c3504b65f0c285864928cd059600d81652f0105ce699854f0b8e4bfc95884210a064a34249867502f1059600d8333014e00040bd806102e6059418a41738b8e153c95884e302e50cce0308b4d00350c5693f815b1369018600d85c70a9e0004030808f06b60a041f980a32f020b8c88782e7895e316c61a895d0b050b8e2a7808f07e6171c51288e109ca20dc61a40618036029c03082e32b6e0f640fb9573083a140c2a785c725fe316c34b8c2d05ee234a171c01b2f02029c00d800105c60184927815b24fe0b9c03e881f00d10b9e5b585c70a9e06142c18c2318b62d4425985ff0cdd06b62e3854f096212dc1f9900b28490186171801b0b8e153c03081ad2b6e0f645e095730866316c36a825d28cd06b600d82e3014e00040bd927f02b601842a785c7008a5d6c97f82e702be219c1f98a25186a1a3c349846911b6102cafa80eb035a4a5c353858285cf3ad47ea95971f910b8e00d85c72b62006c8ac80a7000205ec08082e30272153c173815f062a027c1d7881f11220fca18ac01b0b8e263a173ceb51f923bf4a3f84f90e3e208c7b18fdd1fae23f47e042e38002029c0bd82e302be26d409e813b1df10b8e000801b22b2029c0bd81010a9e3ad47e482e3013e0ebc8e883f285c7153c33a84e32b72228c24d41018b8e153c97a80b12f0219c424786ed02f24744080913a85bf00347f18fd12e3a39220c0ce73030239fa138c54f011e09c41f942818a9e023c1f9936b04e31214bc0418592ba30d425b84b30cde47440c2884a838307041f941ad8b8e153c5128c350daa5e020b2c15f02ca20fc16f8fde82f3316c458946482e7316c458817910161902080c5c7114e0ac4a1240b18b8e153c633890b0b05027e22d85c70a9e027c2c184832f01027e62d869f1aa20bec8d540018036000404f8101009e4de40a9936916d24dac36c800d026205cc19e81ad02160034058807300721c4c1409054835b00347484173801a42e41cb827082630034849410182e6027a058c059001a335c7cd909f223a41ca04fc001020204b4058800102ce21fc04f41018036027c0008093001a04046f88df519850406080809f0002048600681f7082a0eca080c01b013e4c7c9e840f388ba024c1f9842326ed027e04f8001025a007c000800d2b2e438204fc45d0036024c05383f30aa205549d6937726fa50a420d842323360c1415e8b5e8003006c0538001013e013c45780af8a9e024c1f984670cf6171c06081531272048204fc1730003040400d854f01260fcc22680af01e6052c04f8001026219ec89e8e8c8263006c33d854f01260fcc22680af01e604040a5809f1e1e) (ReplayFast.packedGroup 6 0x117cb444427808e5f32146c0010b723e1400082950b1a109c2e88f89051a32447a8843304b63da45b98eaa886709b45014427852a1634146826d144d104e02f91ff27522c4ca9b891e880b1014118822b2a2e3c32202c22b2a3a08c470f43f787ee0fca1fccd4527d10fde17483df0979088e2ad829508d619fc1d7881f24ea088a1d6c5f108c20f7c1d684bc87bf11841eec65107e50ede2fa855904f90e8e8bc83a286af15141ab424f8cd208f4582824f0fa2004cb3743b3910e5bd21d1c4fb2de10e4e04d9111293903168dc88f6804f0b6401380c5265a225a1c4c68f18690dee1f6880486cb113ca45435d8a8a094c89a43578b66165a1a7c35d2a42201a19cd235059241ea199c4d717fd094601e825109fa1b7404e4331af0e221c4064317a732221cbc343158402488c387871b0bd90c3e26b921e85cf091ca7e42e382164d9a170d5312406509a16fc09111510b162da8860800b080c16280052e9d0b1613685b904060aa4ba7876b001618ea15dc26d2a06000c3ee429d924655120dbc1fd007218e43a981b6853716d4bc396392cf50a26118803707ea113c9a4933700264c62135c4fd1dc9093e2a3945a8493092456542458a9e4bfc467423981460b8cbc042298b8e430a111d253216507ce92583e502bd07c622f913a83a3025419887af0b4907360a485a4837b57ec76d4195916a07420c5c3970cd209120c2c53f2f85060663683e6815f012c49a825b015d05e643b8a5e82e7564c7394167890e4c4412e412d8b8e153c62d88b106d9045e08b8b6a8243460c3b941178ce6171c2a786d10c7a2cd40f98c1c8153562c8ae94d8814f5a3c29383f2813f114c0a296ba80b327d44fe84410876111c4f889f32baa267a00fccd1239630ca00dd6eb0f7d003e27e8201047244aa006c65f150e22245424001801a00048158059001e006c98b801f0002027cabe9002813f003c02c801b000222bc7fb401b803e0164007801b00024094764809f0c8e3fda04fd3752006403c101814d27450166090801f0002027c00d805880df548c6584059a04a0164801821f1fee00e410084fd201e19a40e6405980b2080c13585bf09420aa43b487670ed61d6c88b8639223601ba00fc001003e394204fc01f0036000481281170242016400085471d9200dc11f92990e421c743ec8639025a0004807401f801e0d6c0079573003e311c0078689003f003cadb81f70c32007c28984eb07b24a9400d95731dce09840248001014e23140b985cb22ba059c04f8c25015218cc81e417387e60ff40f8814f8cde316a058cf971f31007e00783d92b6e006c000801f0b96059c04f90290153000400d800f2b6e0f64ab985cb015216bc0fb841509f2000481687e9224e135432f83dd160d02a68ae90090152425204fd15d1d9e02a4769401f801e56dc28381f709f255cc1ec801b0002029c14483fd1d92007c0a78c5b11ba027c5a380b0829f08c42a18557013e56d4058cd832895027e3e887db222e453c391890e803f003cab9809e801f02c400f808f003600040b9814f0a9e171c97f83f3089a5bdc0bc8417001e318c0c095fb1c9506062e3854f04b64da4be19467027213e432e8222801f105c047854f07e611342e380951c9a509c3cc879f222a451c0c090070cf63e6483d8c2b2a221814007822b04b636647f84181a84e1e7c8a387a10eaa105c2e3855b099256a423b81390cba0f7ca3384ff0a3505e68028d7b1ca609ac01d957d04063fe439297c308be40ba0b9c01f011e006c000936b2a2e04e40a7854f04b2028cbc083f3098e11340b98179082e520c23c800300821edc7f991152a22109a0bcd5fb1ff105ce8028a9b1fe1053e0a7809f00022d24814414f823a007e0009019029e007c0008167082e4ab43d187232b5a400a0a7c00102ce053c80c913f098e153c0008417003e00fc5458f9901260fcc2269483029a403a0a7c001014e053a0b3c001003640920b2c093058a1d020afc65f0b7a15920a7cc511d9104b601b8669164a225206cc45709ba2f72055c599057a12f463b84092749006e8b9801b001a0004815401b8002036400f801b0156045c09684dd249e5e0481495b10b5e053c1188b0c829f425412786330eee108461897b90886251a096c01f01b2045c000814f0a9e171c030898f16d6029c0bd8037025a409a0a7c01f01b202ac08b80590002053c7cc900304062284387870d0e36445c92c94bb206d02aebe880aa82a3173c20140ab80020a5443d801b003e03640538117006e053c0bd85cf0156153c0b992b109c622c462d8b6b22c60db40968f9d103902ae00090290002409c00080ab1f31053e43f801a822f000472840ab87ee02ac08b8726826318cc2e18a9c825b0fdc0a887a713ba14ec4ef40d9a2b2006a030c09308ba0fca00dc01b1052000400f80612e62493c5b585c70caa137405380d912c240b2030c0610163000480c406180c200047cc809f2b5a1c6481394db201d027e000900280c3171c2a780011f324bd404f8b6b01620fcc0bc919510664c0480c84ff069e0cbc7f9401f80023b2200dc8290002006c00f80612032115c26e8001025a56b438e879d2afe0004ad68719046249ac09c87e11f321dd4135928a825b00fc80484fb0a8e08fcb744061803e006c00080612002407c51d901c80c3007c00d882900c2)))) (q (q (ReplayFast.packedGroup 6 0x230c10c849d20f627bc0ac840313f6170c65f41598ba20fec85983af02b1149e03e80af0a9e42b425585270022028c2a782950bea152c14a844f0146165c1fa8e59152639d22fac54f082601f22cbc07d082639fa2a5c54b0abb429cafd90548a970a540358219040616e45d08b670ba242ca293c0a30a9e414485c811d192241ea008c01120f5145e40f8a56895751743518281871602e2057c08f01460fcc05785e30bea09f4a0490ab0502100c25585170b06192461a44cba356160a255c08f07e602bc13e940921560a0420081df07b511c656880e8850342b42fa85e300fa028c2e885c7237e42cc0ef869b0432230c28b84cb04e20fec5d1863728d109c63e38a4b126108e6442806502fa279a057c08f07e602bc0ef95e5014641ec85095fb209d077e03e892126d6523402f91ff1626049c6374159903e13645d74117818e3a62057c07d223e5e043e6808f07e654dc23481ad2c4202d203ec11702b2023c2a785c7015e188c33d85690e22047433386dd072e19b4197807d1479045e08b80af815e14d20c2c35b0471045e0ac808f0a9e171c97f86350cf609f408b8471030a0474255866d0bda1cb40ef835b2bf617aa0efc5c70bda153c047827d25fe18d423881850bfe07f42f68219174a170c88785f8822f056433d808f08d6153c1f981df262e0d6c0278d3300fa32d42e3854f04fa18d497f8b8d0bf6160c4ae811709c21c020efc1590cf60a0405181df04e207ba140d48d2ded09c6348891b0c7507be08e854883bf05642e3867b052a077c34b84d70b2619b403e8397065e31cc63885c309c215720efc1590cf60564047854f07e611340ef814b282623ec33841df8b2657ec302415983be1af2057c1df0d7a0564275811d03de1524057869711f2164a0f7c49d015e0d6c0f741598a4e05648b9856882b3149c0ac854a84730a0411c415982b209c4057813d0ecd05660ac8271a2e6199a0acc5c7015e19b424e817b023a056434886dd02c20cbc1388af882b302bc2cb81592f021c4426387308b2f171c057866d093a05ec2cb8767a2e61c422cbc1612401152e0ef91730b2d149e0ef86bd093a0efc23580af0471077e08e81df2a39101e5bb919c84b7023c048866483bf096c11582c109d616541cb84a104da55148a787670b72490a0dcc1df0a4e16d420381df0356149c3bd81b90f1a13e428087650a951e360ef89c50a4f0474160429b8296135c58f41df8536077c08e863a83bf087c83d821f0b6213ac0008545047a2c1444687d10a4e077c36c8690853713ac00081b90eee0a6c30d46a7a83217aa146cb9d229900068b980c7012a33ec085811d0dba16d493e87150eda00020dcc11d0d4e0f6414686a703720f643b284f92bae10549b581392a2e08ac04a91290fae451c3ca85868d4f01ac8b980c726d604e40a9811d0a26105c35385871f3217b4229847c8d4f135c20b86a728021efc3ec85952f0e0b02353c691062e1a9a0dcc06b0f1a0f643b284f92bae10549b581392a2e08ac2c685450ab604743d291290fae451c97c81b90a691e9608e83d92a2e08ac26b880f20f51e5667d866908fe131c1ff478da2e6031a3bdc77b07b2196451484a08ef712849e985128eef08cc00243dd8c4a1bf432983dc8eeb1eac3ff477380de19e449b83fb12c91dbe4c28ccd19d21894a5b47698b8e515a3afd58b11124e923adc5ed25f2149a3acd06b2bf10f0e1e196f48e9b10fc50b473d8606358a30cc61916791cee04886228e6f00f494a45cd8b9a0a0c95780b9289e01940b78b608e6b151c58284530e7500060008cde8e670004437472f8002210a0b4c00102d11cb60008f2a8e5700046574279800209e2393c0011c691c960008f848e23000479b470d8002352a0b5c00102d51c260008f7e8e0b00047ba470380023d7a36fc0011e8d1b760008f5a8da3000471546c58002353235ec0011f011ae60008f6c8d4f0004798469780023cca348c0011e5d19ce0008f348ce30004796466780023da2332c0011d5119660008e308c8f00046aa46418002355a31dc0011e9518ae0008e328c3700047164615800233ca302c0011e9918060008e288bff000471345f980023d222f6c0011e7917ae0008f408bb7000470845a580023ce22cec0011ec1165e0008f868b2b00047b3459380023d922c3c0011e7d15a60008f448abb00047bc454b800238ba2a4c0011ead14d60008f7c8a4f00047ae451b80023e2a289c0011edd13ae0008f4289cf00047c144c180023e3225dc0011ea512ae0008f3a894300047a7449f80023e3a248c0011c6d121e0008f7088f300046a34477800233c2238c0011a8511863ee93a112fd114632c8708889319d4a784433949e296421b8a50880b282437a8a16878f051c85e430fa5ca1c7c7b1830e8727008400a80e2859b092c1c9428d851a0b060008f58851b36d416040c7818e0a3484642c185825b52146c0011d1606647bd40178332005a106c3a5251e05b4272820d2a99031e745828d080a109c02f8091197a011c14a858d23fe5da413482cd27520a2c043808306060bbc0f683d90c3a07a406381d9014213e41e39289217d109e0008f7a851b3a2c20290df051a017c14a858d23fe0b34bb493a9051632f48ff81ed05ee0c0c02f9769124a02440238bb90066109c21983f30aee0062219cbb90032) (ReplayFast.packedGroup 6 0xa5404a808f0a96085465b9197014e39441d7839724a239021bbd685284d0b460a48c6a84b3005c1bb8e5105a23b240e0825918ea0f6c80c8c2b1f320ffc01d841717310b461bb8e5120560b44630900286ef0b448018d79002e3eac209949f20323b240e684ac85a335e400b8091052a066489f85d510f61384a0392e9205640b41ed85b70c66070476482d123ea265c25a93110bc602d47fb8637002a08dc91597e5187d0b460e0913f09c20a5443d85d51af2024431a846b05a200541bb80b9098a252c2c192f324550dde764817708d605c47cc9249039a403c0ad8b3685a3066472881c11d9200dc8b0878704d23e643ee900e82ff08041019042802f04340bf84eb0cb201f4332814905a2144c20b8017128a08dc250417f821a1964086837702fe01f43328513178256dc2be84a082ff152436885ed1b621b140bf8cc286ef01f433295972bde08c42f6410d821a01f4332959709d5043608685130287089c03e866509d60b0432092e50baa1c7431c922304020cd4250410d80fa080c33284eb0213563c97240ef806e5d8c38e86390e3244540a1820324fa2284452810d0212002402e92fb06ee45bc077416ba49e1242077c0ef02d5184601f80371d010bf622b83f7075a0edc17e460592c631fa17ec997057a0bf434e45ff840623322fcc31f129a09522edc5472d8916ae5d68c450d0116a626494848b4f01d4a3f45a38dda25d203ac0750e3911a62ad8468898b02441f685a307be1312155c13b007a090c155809c88d320d42e88e8e88b748ac22cc61319d1104612e913a82cf565c4728c4b1d0104ae2e3854f25fe10ac095845b08b2059c98e8d0127b9059e215854f0f9a171c04881c1025a44ec0b38582825704ac2158a250a9e171c61a8653252211a420881c102b62f62122ca691d1504ae47f842b0a9e1f342e3809103825e0488f84e524b616a405a812b048a0eac89d88d50b4e097402a8630848b171c12283cd0c7d16a6bc085c70b52340412245a9802a23fc263842b089a070489d922b0456105470e8e5129c23a2a2cbc09112c6124a2c4c6870b5e12122bec4f90ff515de34384848abf0c040328884870f4fe41c38c3882ef05dcb03455d8c2208aca5896d70e3a0fb43ce886b0b05152e03e85da8a4756142aa85228a57012c08e97ee8a2b54ac4bf41fb8d4a197c2de86330c6e07ea259c23f111e0a3a256c23116750a0634e8177050112165448a6d07f62a82155c7210e3e1db47b182ab287e066a238d54922925662219ce532f923a6a1d5d4a308550e2e58c85948673173c1644267865e1cd210bcd4f0fbe250c2678203212d078e0118b89075507069a881e329b2013c050808f22e6107410b854f0b8e160c3128c43221e070210bc04f00fa02840f194d901c210746998215011e029c98b821702b2008c033852504725dbc17f82f5185217ec3128878842f078ca6c804f0142033c0708d330eca45b410b80a3262e08540478339080615fc2e88266867318d410c83fb09c218dc62185830aa2227c16e41e380fa45b4115804f014204e498b82170146086410a808f0a1215dc2c0857d2686100c20084812a6e029c21981e3221e12b41d786370671078e0f1807d2a6e023c8b68577268615f420084030902013c05084850a12085c051931709ca05641c5802100ce02e411c8c0305da11c2219d343089a13e473590431032068c3a788491f65078e10a808f009e01f4a9b80a722da15f420085772686100c24080a10b0213e41158139262e085c0518219016e316c45891ab147212bc0f192650b521a3436d826906723ecc735904310325b3c3a743d78a6214ec6494339867210cc1518932867314544f5834113fd085612c804f00fa4c5c83d80a3042e086446183392166174465b84030802443c65f8193042a153c21580b709661484295868f0daa528c1e48a390a9611a446d865b01660f5c80781611f81152e9a882588a5730d49a88a248a43153c49f44b3924e16aa10ac259042e0ce4859807d0ba2443c05193171186086483d838b042a02e491a93510dc10e2e03e85d1221e32dc10b804f22da02840519317011e12248d480b505165a7401082ed13820e2c9a88d3315a218f407486fb083a15e40e04489a75202cc48f8885024607b401943398d4a09648b6804f0142028c98b808f0432230c29084b3215a0ce42e385730afe15f42a6934329b21d94244958b07f642e426487c6867312cc0518259262e230c10c86a5011e0ebc19c80a91176149e1c5836c8967028c12c931711860864352808f0c6a02a41d78527080656c419c8d330cfa33b4259866f096e168a290c0a304b24c5c46182190d4a41ec047858d0b7614848568635075e02a429388992f420ce2293c6a500fa02a4047863522da15cc2bf857d26861d941fd87df2f4612e405c452180fa096498b907b0b76163405188c304321a948b6808f093a1a1c2a68beb0afa2e8ca6c8bdf17ce562c2958bee84b3156c04785270bbe17bc2a98635215a028c31283f30ca6152c2c4858304b22f842e3907b2166077c10c88c30aba1a1c5ef855f11e6292c2908bef0a562f9a2afcbb517e218dc5f7454b8a4e028caf44527a2e602ba265c54f085602dc6a886ed099505666379160815f02bc2a78527281217d4a04907b0146157c0ac9051192242e20acc0a32812)) (q (ReplayFast.packedGroup 6 0x44cc00993c1215a16e4b3d4093827a39440a7816704ae04ac08b8e6b002207240c18e231c3216e41cb809309ae17442708b590266056a0c1c13d1ca2053c0b382570256045c00881c9067a13840998e4108a653a411583db11ce4c42099c17118721fc4099414f829e059e0c18e5c829f11a40a78e6b02ce09b409e8e510256045c11887630e421d8489981a11ca20de409593110a1a0154bb28a2306c22ddc902884d23ea2ff4563843f17ed059e72881b1027a053c09581171cd6004471187270462059c22984ad1c8106c609e8e51029e04ac08b8e6b002206c47118e9f04620e6e2278166836304f4728814f0256045c73581b11d024c4420a8e8d151e11a20d8c14f1cd604f4728812b022e00441da81b127821c643b18e1c836304f4728812b022e0044acb8e20829f175420083db0ab61a0a09ec13d25ea04f47288183029e095c73b860119ee33d47338515227e136c39984dd1cc20fd434385e32d161f24b46414f827a17540c1814f2166186c72c8515227e39fc26e97db19ca42b20a7c13d0baa060c0a78e671a2210640d8414f827a17540c18011029e145489f84dd2fb60e6c70a971b0e66398434385b718810e6e09e913f0baa06c412dc49909164c420d8d5e50279053e728813d0baa060c2a586150c02051c11d841909b63a040ea814f0c6606c42c58b20829f0754460413d9ca239ac1cd87831cd63944095839b0a2e1124008825b1c4a053c1e28633075e386424285730126018409e8e40890b075460a43c58022096c1e28e6a829f0e6c0a743c5845e38621becc1317f60df444d969c84b739ac728812b0736145c2428e81089208c401f94b113021c8438e8ea70eda1c1c3ce962f078a14e4296814f1cd604ac28b825b0a7a285a224ce510306004422444859cd63944095839b0a2e060c008931f0893385473389831cc90e6e0c185d109c619d413d839b1d023974988850d2c0619121cdc183002211c470a801109c617442388cef0cea09ec1cd8975089111c62e8855c889319d42718493082a125c09c85d104f6004464086650846184a1cdc0111c31060e0c18e76867b394473587830125096e7288e6b0ae61e0c04980611911060e0c18658849b13743af8ccc830711a412685150306096c0bb97310fca045c9fc97a91202390212dc18304b63a042ea8515227e3944048846903260cf42a684e5089245847468e91049a3a4c34385b7073632641588c4088933a3400a8295044e39446818e9108921e5c720444980c21444a1e897124550cf6234851503064bd408b97a90e3e451c12d8e810baa064c14a82271ca2051c126803d1d1a566419e865d0b0613e474887210ec21d540d193ce867b15442a983ed1d22340c62c8e411a660304bc6418388d2096c7408e51028e1454048824d007a06ac0088e6b04320e5c04e87210e3e1db43aa8f63090a11c46858d0d1d3e0cf4b1782ad1d4e16bc224855104ba147c0c1943688931124728447188d239440a3931b1cd51126238811709c64c7430c844888e3051c26684712cae19744958e40890b11a472881471cd64c6c234803d04b63a04728824d028e39ac04e87210eaa1db41cb81ab0432145404880111a16343419e82ad090a16bc270825d17165fa4a1b84d707e613e408b8423284114563e6812a890b0ebc5c381c9012511a60088e1c84b7096c1df80112bf6579470b425b9ca2051c2b340939cd604ac0a7863b0c9239440498e9f09a615f41fd8468812739ac095863b0c9200440498e210d0e096c2a683af14b9024e31d8e6b02561924728822b0a2e194c08b84d92a921c7c7b185150d0e58fc72080930a9a1212329c14f0c7639ac09585730c923944115809b0e3e3d8c0308e412c7e1452324c5171d4e00444c08e248c77053c2b980110c0618ec248873b075e01a231dc14f0ae615fc0958e6b0c76115c39d875f07e61c9c1d7826d11bd18ee0a78e5108d20fec095811709b215f61d78a52829f053c20145178b8616e475341c99ca204e4228811702920722228c73b0af234820e4c0110cca15f4728414f9ca239ac0a7839d0b860ebc913414f9ca239ac0958ea70b720ebc28b4131a3e63a0203dc4d9029201ec23d412b8b8e39ac095924f16d604c42e3854f0392160c0a7812a83930044095867b249e39ac2e3854f0cba11440e4873b02b5053e048854f0b8e053cbc041c98922170c0e444518256394433d84511912493c40f925688a304ac728867b1c82153c008825b07e6195470f84d7027e18ec270885f08a2056ca6e8e188c77394400885c71cd62dac712839d0b8618cc1d78c94826304c4248455d89c619d42ae412b8cb204ac5a6461381220fca2f1c0f31c8115f60088139027e49a47094515930e3a82256c67b2f1108d63f2816f070602e2047c03f013a1f74390871904d21d8488a85148023023c2568011023a39c410a80a30382395c74091731cda08d4a9b8e510ef20eec71d4011a2e6023c08e8e6d2a6e012c72880110ef238ec8a8822b04ce0ef45ff44ad811e0474368408f895a028c04791731cbe02542a581c11d02085472897832a6e38e411783ba896b39045ff8e76895b45cca9b8e8b1d1e394472083331ced104e197907e811f023c120c1ab0a55023e047821504825e0c0e08413169a045a209ce5103823a0410a80950a960eeca9b8e40811f) (q (ReplayFast.packedGroup 6 0x4c06a8015006a014402980b522c20274740872101be2b8c6d88d092c9233d206fc18101aa005405a895900365da41d480df0022004c13181c908d239440a486cb215e001c73f40d580360044009813d0302098c6818e5108d204cc00f81fb01aa062c0338065251e0c1c61489a10312273a0c5c091016a4584947828509110356681813d0182024407c80d500460416bb4861d22c103562348133003604f4681801301f206040c5801101aa07ec13180c10122007c46c8067060e4a3c61480b906de0e0cb088465020a283c50d89cf0d96129485641fb812204c416b8a2d2ccd060609e80c1026207ecafa80eb05a606020fdc1c908d2006c72881490266004c00881fa830304f40988d03030205bc0b681c908d2006c7288149018204cc048801300224a3c03391610c3a07ee02885908303030405a80b90cd6005403282d5070657d416f413d88d207244568133003e006c009801104c604f47388e9d1c8e42bc19782bb0f163a8c75285cb0cda281a09ec1c9003e57fc23488ad026604c42a3813d241a13e473b86690ad61f443eb9115229e451c0c0846f0992391209ec469039222b42a381331d02184404e87210fb204f433484fb0ad504f600d93c520f5001e23481c9031604cc0038e810c2204f404e41c99d16062e728809102624ddc053801b0022004c1318469031604cc6448e4101361c8438c871f0ec21e2488a8f63039207ec2718e77065e215c45f97370cba4a4cb1b41fb80360044009826308d204cc00f881f075e301c19790b32c7e42b20e4c01f003639bcb45907a831720a400984690266024400d80111c8e098c0538855215d060e3de95a882cf113c2d440079cee3a2c098801f241a13e41ae87d10b6254140038e8c827b0ed400f801b0e421c643ec96991cde5e1c8564007800e5a62098c41508d204c409e84211ca204cc0b3413d8262108472884690266105409e85bf048a3944099813d003e3a5426b88e5177639ea098c469026610540984173803639aa0b3c01f0036059a0b5ca2507124a420b3ce6f14d239b209ec01f00263a745348e968267006c009823f1155045e0b8885c803f004470e813d047e007a036c1491675007e0998117027a394400d924f00da007c7368e9b0b7e0e74319814f08660dac45b414faaa6100a00fce51022e493c09e82231ca204cc08b924f02ce3a04036813d0036004c84a865f0b7a18ccbdc801f02d6053c0fd416b80a60fec3b9842507a1007e00f840282cf1f8409e4133822e39445ab875f02ce53dc24881332b61059e08b809116ae115c26e80130156045c0488b5709ba0ff461883da822f006c7358e51027a059c08b95490e421f640b597871ced05ae72881172a921c843c487d92e2204f400d8013002205cc73f85bf1d02062c27883970cd20da4b538e6503f20b6c27c80552501059e09e8167274a49ac32e8139059a026c39387210e7616fc3ec966082cf10548f984211d0104ce26d8d2c81eb173c099970a807b1f2c1d285cf050602e42019585096e2b9200dc0131d1e03d4745816b1d22006c32c83a5002600442e7828304ca578200dc1671d02394407a801b0306173c01e81b189ca100a0c1c16b1d2100f62eb8295044e00f42668659050614740c1403d82d6196407a801b002238846828d071d3e3a542e782831ca2052420184c709ca513c19c81f9007a39840c1c5cd096900f611f803d09fa443439b416b80363a342d880f5018e113c1fa865902d6060c05c416b836203d406384c90b620fd432c815d016605ac749865f0d0e18cc1b287750d9905ae32c806502d616c46818295044e03d40638545074a175c1d382c71ca208ac4468e76836303d406385b1089e0fd432c9161030709a41278e7682d73a040b3c01126da387207ac0111c3a19640b5828325ea03d40b382b90566006c3f982690b5e08fc9b68e812f723a4c5c7865d051e1f443d683571d1905ae07a85cf1d22006c74692f51d26394426986870036196497a80f50b9e11a48b080150c664db47408ba70126334a0b3c0f50b9e3a4207ac01b1d1a196420192f50036004c008970b02665f6c0b3916b06d603d413282ca82cf3a4c6718e908267100c14a8227074a4bd40488283255e147405c8015083e56148d5922a81270fec38b401b8cb204cc0b38093002219940b386a51ca2173c0b584db0c0639042de863300360934315401b8cbe006c9e5416b8aae15541f880110cca059c35285cf002605ac0c1862b0cbe11dc30a86a50026014cbdc944b245616f4319845903f505ae0088665002630c40c1416782ce05aa0c1c7e71d01059e2e78011050602dc957851d017200549278e251a1e100c258958526da184c8d582751d01024e1d285cf050602e435284030962024a099c013012204ac7288011022e04cc09e8e1d1d220b440b3910f1d25059e32f85b30965053e029876f08b504f60098e8e8267004c048812b02660fec74785d70b5e045c72880111c3a3a4474982d1047e4db42ed83c31d0200d420a83d08267175c00980910256045c7288011070e39047478e1d1d223a4c11f83b3279504ae97a95b109ba173c17e40938a46184a03dc663048e01ea009c13d029e059c12b80130126152c39580ad0679004e09e8e51029e059c12b812b022e39ac115846900260e6c74f40138ec61c843b0876d0e32) (ReplayFast.packedGroup 6 0x56c00085c70a9e004400387cd200a08c43fc84f90b0619748f98415007e56b439087190ec244540768ff900a240441b3846105b62a42008c0010b8e1f3420181ad1249000e04880018022144c001800100fa199498f915909d604f40034011802e004400080030a9e01840bd83bf00fa199427585350ce604041608471033d005e00880032b66000600086bd002e144c21380030b8e01f43328417255a1e7c8a384eb09ae0524036847f04561974a334017884e004400b8007000601f433284eb02861ce41cb8594802f0d6c00140118d7a0006001807d0cca156c2c680010022109c01a801703ee2f0420a84a109d6329c29a401180021634001807d0cca109c27585130292005c20b803f27d614d2000c58d000601f433284eb0002001c8ac851302660b042dc84711306139a000c58d000601f4332806b000200442dc82c102e604ca008c4eb0a6a1344085800300fa1994035829313825724494867316fa058428984a30e2d000e00d800322b21c5c003801100021af438484eb021616c410585351382572426889290946058433940118e12032c008801b000621fc8ac8007058219cc04484eb0a6a134408580988197006c0019159000e004492c871d0c72489427540998276058411f80ca8007000c213401180060044213402581a6036c24a401b8006006c2b48513003645cc33287e70dbe17b48b981fa8037000c00d8513004a19943f386dd0e06018c4148690804b006c001811d22e61b7200fc0070c22042c277401b803e199400d95930a25007e0019173084d006e00d8007008a000c392870522e619949ac803f097608c404c91f30e421c7438f84150eda1e747b1822109f2007c0fc866501321c7c7b187210f12000c3928295215e4a040a3839705b60d8c1b4832d0cba4eb49d285a5159a146a00fc41500061c94b17849f09c65e5c85785a509e22b34b3b85b90a3605744c484c080370a5400192250e1e1c6c00d8705003e199411294b0803f000c0c0401ba44a1c3c3cd871b24b245343329173090d000e0af86650036000c003801f004a07bc2f585bf09ae48943878dc104e64b0c2c94025803e006c001800702be199408e8245229a1e8c046811d0536489483d401f8036000c003815f003e1992001c01b02be19949b595370272009436f87050b4a114ca00940f0f6e000c88a872e804b057c332951704564dac09c9537003606e40ea8183004a058c334883910561ae20eac5eb0b260ccc34b402589f619341de856d004a1f54229879d07821a5a012c56d0faa1f5c3ce9147078211ec26b85ea8037057c332801b0d1214aa00dc02502be199400d8587023a17b401885bf25a254dc09c82671f31006e00d84d7004a057c332811d20f60474a9b8bff0d21006e003810b09ae006c012815f0cca04742df820305265f8c8c182230b9627ea012c15f0cca047438186df004a001c10192230e263d8ca9890ae804b057c33286df023a1c0c025951707b207dcadb92b7215e13d420e8b45072e022c1ea80251906321421f8ad6831307f41bb415f8e1213ac12481d52b6e057c1ec957309f207dc212841502921af41fc825109ce12842eb820f0312224c04541d589d6001c972871d0c721c843b0801b0b1a057c14a823f0a8e0b3c0ea42498492144a005c7610c72002a124c7e702bf13acacb822502be092438285472a921c843ec85bf2c8e164a124c15f044a092438484f92a921c843ec871d0c7209340fb841511ca0f94ada424da44a001a124d5490e3e3d8cadb80072a6216520afc2252a921c7431c87210ec2565c38185490e1a11e42a3815f09f256dc003801b0b1a002a0afc54708f21c34aa4871d0c721c843b081490efe002c00383d903ee10540a487210e3e1f648a3957502be1d6c253859c848f135448242458dbe1a9c2f64225847e08c4381420ba2e6199429a84d1052616c42dc870902e60b020fdd5930cc90756323800a815756c426e8457105602aa005c23f006e3e6c911800b00ba016c1029481044a0dd413c41c999da200c1b6419f92fa139a0c5c60b0c79062617d82ef05ee0c0c180820b011504ce2ea85132e6232dc275853500fa199435e84e70d0e04cc25084e90f461c8c1e3859482e71754003864102e613aa099c25703aa2434423400180361af4099866500fa00040c0d1730e4904ce00d84270d7a001c0998c61058104ce0998709000e137422b891109d61754be98173883204f6250820124461c3c38d897b0b2904ce09986bd09d64ac42ca84f904a6051c3bf4133800e00dc9b685eb285e1c8438e87610c723e6c0058593105208fcb168696826308fc2ed401b8d7a001c00d8665006e0e2c01a410d8f1e0e8206fc149061d00d601a870880f705741874035821a001a00fc705023a1c0c36f82e1215d006e03e86bd0372001c85786df023a0e7c3814013872e080c93e9215049100468b98664800f19640e484691ca20524099801f002605cc008809b01721c7c0ae8f63000e3a7485784cd23f1001e0b981c908d239440a4800701be3a42008c01b006a0bb4177828b0022004c13181c908d239440a481330262007c04d8a0d0e3e3d8c06f8e9d215e113c266807b072e2844752819f088a101206fc1c908d2006c72881330022004c13182230b9603562df8a14806b0724234801b027a340c72881490266))))) (q (q (q (ReplayFast.packedGroup 6 0x5b40dc83a50332001c007810b023a02cc09783a6816700040dc800d0bae003c0cc80070216047497a810100e204546be8d851b02346c32e823f033d01c608e800101ea048c010800d0bae0a54113816d037205bc11a815f016601c409b82cb08ca119c13292bf03b5057e16482c7040e0992097cd7d1ada361468d8c0f1b11003e000800d0bae03d4201819902da0e940dc8295044e1494007812f109a048c11a807101720b1c1c783a70dea179c2f485590c26049c5a08ab10a5e2ad2038c001001a175c0cc816d109a005401092f5020206e405982b5026e119c25585ab00e104be000819905961bd43e781fa80e3312437d400f800208ac091805701ea0e9400685d70806040414a822725ea05b40dc816f033204bc05c815f03860b240fc81b3060e081c193800f25a22f1409386fb0c261944255400f800e003c01b88eb00e1003e0038f111db600e400741c38a4a1bd460d81fa82bf00040cc87cf109a0b22097c0010246008407a83a50a4a00342eb8101052a089c0b681b902de066405982af056204bc09a813708ca119c0af811301ae047417994b304c9057e4cf89af0a6226b209ac235000104be097930f26521bec08a830706522acc55885311551048e00080f5074a149400685d7052a089c97a81b90332001c8b08269046a048c10f815f056206cc00180010456015406083eb19f25b240d081c70386483409a932d0272035c30985430446042c76480372611057e000821f22c202d41d28525001a175c2018295044e4bd4080816d037205bc10682f30c4e06cc57f815f056a184c09380288247000407a83a5001a175c14a822725ea04040b681b9024609941f581a90bd217842f791e5074e12ac1658ae70df5048e0018001016a4b440278127024600cc9f18612844708ec1118ac10a6e2bba11dcaf3158614b457842238a5214c455f420f92a60d641af834d18d1067e264844f033d0606111903681eb000400685d700f70664b85400d8202003400085cf033203d40d8400d800205bc080819300f6060435081b90332001c11d800d099e13948158687041e18cc832420f820e133c3438cc1041e25bc21c8b6d2049003600084cf0332001c08584e50c66419434390e1001a43aa11dc07b030204040dc84e5204e437431984db001a4392112ccc915d101ee03d81ef823a3c5203dc001030204040c9816f0d420664003902d21d213948718349029201ea0c0c181023a06e443f820b21d906060f781810e2e0fec626418183de05bc08086a10372060487590e529a216220c0c001044a01842a1811d0b5e06e40cc8007047600dc9b68245030219848534245899e15da11dc633099e01842a1811d037208ec78080010d0e066400396e709f6453411587a10fc61c1c3e183570a820b0c367423b8002066400381811e12042c27d914d0f421e7c3ec87b50aca112c32e963c844b01842a1811d02023c3c0008199000e16bc01b936d203a198485642239d9a4db480e4221a1824db4787420f8d0e2bb4085902883030604768420ba18e4db478a416d800201940b680b483f707ec57b8ac30a662bca0fdc1fb158214bc56241fb8a6214ec57a41ef800204040cc81b110fe5c2a0eac5b70b7a40ea0dcc101227e06e441484e483730004974819907b6000400192f50372040489f84c725d217541d28295044e07040ea83c91a6610740f781392e924d0c9aa80010c4e0bcc3e685250382066400382dd0436126432e81fb07c237d46f38de91f2235e20fdcde703f634bc11d8dca83f7067c69741ef800217540ea87cd074a149497483c901820f2c89f8199100a0deca29858304ae1b9c16e948912da038a0eac0c1000206e408093c9074a0a5411392e903324834001890726220f3451c89710a1207520dcc00102024ba489f85d50f9a0e940cc8295016a02e42928021002a008c11a813707b6089c0dc81fb0a1a12040f741fb826e0fb42c28583055e1b9c16e41ef800634cc91593df03ab0bcc5688a2d01d106e622e84e482df000413f816f0171067e01b8ca4828304040a04181a0424db481d417b820203b40a0417387f605cca91843514e905ce21b843b14dd058e21a8aba82bf00041d291a50ab217a42fb929e828726bc4d182a3133d0506bc48000826741f466e40ed800204cc143846302e2184c26280ff01d904f6a038996826700040b880b8820300040b8809908c600840bb80ed8fca04da065d5ed000102663c3800081130004001849d012a11ac044873b0196023cad894f702ee0264312800126da40ec1d283bf2c42458413482b70ab24e2427688411ff9032e26e8089227e52c43908761200640ac2c7900e8133137422b96d71da25b9c767408f802e023c8b98099082a3b14ad290ae8133000439d8543274a49ac32e90171d8a42bc83d8139007e08fc1624091800617c41db408f80063e6419780a7011e45cc520408f847a00c48044017802e006c044c089077e5f4a044c4310001006e00d8089200e023cac99036811f00040018d811afe10ac2a785c72f02168cafd8ffa811300043e6936d206d01f60a08035800208ec047401ba2e63b3200bd02f1f320efc00b8ecb249e40d400d811d200a00d45a69030806b151c2e0966b1ff254cc80881390825006e000819923fe0044802826922e240c200bc01726da40c200bc0951f32) (ReplayFast.packedGroup 6 0x42c101813f09ae2c2406b8abc80eb03b40038097205a002c84a8037021601d404e88f511ad025e01b80ed012e02c40e688f50e3e3d8c08d94cf1f31046e01b8246816340941ce84db04062eba04bc00b006e03b4189977f0e3a1c7c3d99147012e4014085844a812f002c00180ed012e13649f494e1120a11346738fb8812f091c7cc409381da4d041e58425083a056c00580012b6e0d84426829916ee08643b8961b04ea17ecb4181eb129a0e4c2018001234e458203dc00b04c101e6000800b0006486c024805f292a56dc0fb8303010a44bc0df80da806b002c80082311d8d003600580a3043227b2005c00d00165cc401a9025000200d4006800b0f9a0962006c001001a00d4807807b00160e942ea8199012609a410d812e801b00d48078001001a040405c8269006a3e640cc800710ea01e2049c00100f206640038037001a00d43ee8f9880f700040058257052a00d443d85d525d206640d383da806b00041d2800b0baa4ba489f87cd00f202540068199006a01ec1ed85250932096c27286e724fe056c4e589c90a5e271a03dc0030002002c2ea803503324ba47b597310c6a0f6c98892f3093100d603d800b006a5cc4049905e806b01ec04b803520c1025e0068fa8812700040cc800700f200dc00681cd25ca0c3c38e815d0c72566c05a407b8002002c974819907b6000403c82370332001c100807b2446262c387407b80f202540068f95012500f626d9792806b046c000400b8006002c01e803500f61f2c095902d03aa00040cc800700f200dc0068097204901ee00080350162002c03d803d00f206640038037023a409458c900e823b000400692f5023a061c5d382f1002a247a08ec0030a9a04748138c1920590476813902d0b6218cc3438ceb07f632ca058c00b007a40aa04bc1cd0261002e000803d00f200d40cc8007006e0a5404b8df30a8e37bc94c872100161c7204bc07b00020664003810b074a16342928079006a00dc0068097047e4a6458087210e3a3ea43ec86392aea488c27c852d0a7252ac54b89ac812f00040018199000e042c01a85450b1a01e401b813b023a025c38e871f0c723d8c7cd8057016a05741878197098e136c2e990e905fa438a03dc079006a4db403d92f5217e4064006807900f64bd40e8803500020664003807925ca1c7c7b185d7012a00347e49221221e088203dc079006a0254006807b02a2074485f820b000201e40cc8007006e4a54006871f228e02c49e58fc8816301e400680b082a34db403c407b806a01e49b6800d1f920004001803502a2057405c8283025601ec80e8177204101ee03c813b00f50546000803503320544be9800100f206640038037012a43a4b81818082a305dc0d984c709a2054481041b3800206640038079006e406409d810b2e0105de2a29019023b00040cc800700f200dca71411b80f204ec0cc8007006e115491081610235024e0008199000e0c5403c4065ab1e5dfa01ec03d00c900d600080930332001c03c8037023a1c7431c9029027600d4187958d1f35047600080930332001c03c80372a8640a201ac003006a047486f41738006137422b83f6823b04ac8724035893a019487590290002066401a90c3012601e4003813b021613440b0922127c20c3c3a290df25621c5c21087ab25ea45741a781732da500d60068fd900f2025400682e5006a42ba049c00d1fb101ee00080790332001c01b800d1f9243048628545268d01962e7806480f3047400080790f9a01ea03cc11d00f101ee03d8f1080f301ec7888003000200340cc80070baa024c7b581772e6218d434e81b31d7a3b4478d8f290852114ca088f091a665ee40ad867d00f106ce00080932e623dac97485d5001a06641ed81b31e1a3b2463597b90b6e18cc0ad8b6480f3192c03c88cb16c906ce0498f6b1e2905be7878eb51d9205840af40939e2600040068eb51e1e34bc14a819925d20f6c11385d51d920cd476d87971df101be03786b3190d01ee03d87cb000201ec01e81b30126047400681991d6a3c540b78f0c82bf057c75a416f8b6205ba01ec03d000106ce08e8f1280f701ec08e8f0e825f0004006812e8127047403d80932b623c3a0afcec904ee3c3203dc093093a019403d811d0ab600347898f1507ea4bd43f58f0c80cb00041d2800d05064abc05c806515f501ee00186a5093a024c08e807b0a9a3c4c34397b9108d01ee000807b0127000408e8199000e173c0e180931e020ed4789854503721e648a64093800600040e385cf0386057c2eb81b30a9a04740cc8f13000e1a1c76484cf0c66042c0499064838f175c0f741c3823a06cc78741b9801a3ad49e18f128367000c0af84dd0bae173c2ad82fc82bf04747868001023a057c2e7800d03323ad42d78f1302df197c003854507463b2478093cb0f7e1eec3ec87b30216159464f844a82bf175c78a4137944a184a097d161059202e403286e08247051411e826682030bc49ce40f580061a8c32888648167255435f80b30d861aec64a40b38d7e325c3648ce880e300dc3ac400f806e02749728518801b0004007816d001a175c07a8283052a089c28e85cd074a0e9c16381b9023a0992007c001001a4bd407a800f02724b441d2816d052a089c0598071001a4bd407a800f02724b4457f40b395fe0e9a007c001001a03d414a822725ea)) (q (ReplayFast.packedGroup 6 0x2c00e817709c20484adb8219009e034416e831d0252014c90695512bb20bb40c082ef0dce1bd44f3800b172a244c12e813717250606000839301c65a2405a417780160484adb8219009e0344bdc82dc8243048400e4129801656dc10c804f01a2007409483fb079e51a4378958a8253000400595b7000e080c10c804f01a20b74094976922c20a2c17795d9241904a6000800b009e034416e801d002a019c91595d914560bb4145923481a30004b6395e70a49025e0058db4803b002c00e8db500160004adb801d0532189c02784031746001c1018b0e803b0004005804f0806025cadb85d101a200740bb813112d601545d1800704062c3c5bb811d025225340f194770afe1f9430f41778002002c2e88ba3000e086410189f514022c3c18e836b030e18dc44489e913da0c242fe89ff06160d4c1b9401d8016013c20180970ba2034484a801d02ed034600180010a9a0eb4140401d800600040058097009e100ca5585d112d601540c080cf01a2038400e857f120630a40f140e18002002c07041818016013c2018097026217444b580552b6e2ddc08e8129129a078ca3b857f120505deadb8177001605fc003417782ee05ac90641778002002cadb82190806025c2e8804f174605dcac58b0e82ef000400582192456005444282ef030e2f2a0b5c00123ea501cabc415182a22af20b1c443087a2f1a0a8c163157104de0058ee6825f0ca4303409780a6002c02781312b6e025c20185d9245647d412f916d026604bc17687e515b6002c099825f000e0c7437986e5191e2e4a097d5d915b5041600080030209033e000800b03b24e340d28884812f00040058097295601540278403174601dc0978131019e028413180e188e648e444240cf8002033cbb480e1271904c6000800b0abd033e0008003060e019c8cc80cf0c3904be000800b012e013c17782ed03b6221204bc00b000652ac02784030bb256dc1b08b77176647d408e9183129a087418f812928ee08ac13183dd0016000496881392956013c20185d90b5e56dc0038c1f0dfa12ac25f92b1025e042c04b412f9f3204ae814902504ce403a094c00b000204740278884823b000403381e722c103c60058eea8163042c764409380163bb483d814b1d8501d600588f2809f000c000804f00ea56dc05b882b2f024ac490684252f7219e408d80b1020e03e43e78903012643a2058c0030016046cbc0920d084a19e4bdc8007016203c408e83af120504760058203212903c600081930002002c085902d120603c461483b1063e111c21e8bce8237000c000838d0a4e02e2078c0010016240c1388c292a5d02c60008193012f26c44d5843b1351024e0059095000e438c264820300b2460c4d5404f8002000c005809325a25364246876507f602dc8b6804f038201d4adb84e504be02c41c280e126a2047404b8023271a288c5bb829918361bec46e8790812f0004005935129b202d448f8101060a00bcaec80f10f21024e00080752562139490684150126038409c84c72b6e025c89d842b02b60eac09b822b024e197405a80b900ae4e3413481f90236002c0038ec92a5a1dac3dd847f1df60a94776411b853e001a04bc0752562139402983d307f6025c37786e3023600040058c29016e4834adb84070752063c131813305d6512cbd6812e812f000400580752562139402983d3016e48341fd809301c256dc09581310c4e2ecc37386db2bb209d41768613186a05ac094812f108221f41308097172504c6001920d084a4ac409886250d0104c6000800b2b6e014c1e983fb016e04ac03a92b109ca024c90680e101ae045437d88dd0d26512c13a811d0c2605b40938263060e02d4a3b95bc8257089c0588097991e001a049d20d0016025c2e595b70256014cb0d809304e904ae00086130816025c2e5925b25fe138c03a95b7080202dc1e5816b02da119c212961b018217ec0988841026e04ac097413780161042098c00b0432460c4a68cba825f000400580071082098477385ff13c904ae005855b0b56098c09997ac82430fec9a0411d8002155409b411b8bde155c61a40b18016046a04bc07525621392049c29904dd01d6000800b01da01d490684e10ee256dcac5809303821d9402792d122fe02dca0394b70a560fec20e83af01c202c42aa809702370bac10e9668812f002c54c87910532025a058c0030016029c27083af093a19bc6768879197d024e03a80ed241a1374adb8053083a10941e9815b0125025e000832b10e647ec4b483068127586c04983fb09c2562c440409380160004a0380b716ee0a648c1894d23f60e4c30984b1016901d69068003249e01d4153885a80eb0004001800b26820f2c076958b084a01d40e080a1080619e407083af0b3e029c30f407580160ebc0018001084a562c03a822b227619e404980970166240c2cc85a10d320fbc05c40978016314a049c001001601d4115913b012656dc9a083cb083a1dc40038097212a3b4c78e8d411e4e080c26b81d704d62f4204bc00300164d041e5842500ea08ac89d86790126562c05880b312063b2c76185a109aa0a5a03ac00b012656dc07693410796562c20a800700ea025c0588ecb1d8618cc26a820317a502c6adb800709b6042c005958b2b6e18cc5e98cc715d6065429697e3024213cc1124097801642547698f1d1d7e) (q (ReplayFast.packedGroup 6 0x42c93e87150eda1c3c1398203003a1434283850f004213e402780651d6e3aec68a8d170b7e08cc3bb928d0ada58bc75e865d1d7e138c123406580f20124003810b040600748b68259133e270413f9173085e27b2027c04f00f20124003810b24fa1c3c139801d09f25f0400e850d215d013e03c8049000e042c93e87131ec61c543b68203072e08bc3c283bd0559008602480070042080c0278421083a00741e4841510f6008403c8049000e025c02a817f08da01c428682b505f9013e01080790092001c01b801d09f20894113820502fe14340ca804f00aa01940a484d70e720c3c5a987210e3a1c7c1b887d90c72451c0f9810d1f35013e00e84f90092001c03c802102fe14340ca804f019e05dc935823f249e04e43bf8120809f042c01b84d1009e015414184ef02c205744948234809f13440a48b530505008603c8049000e00dc496804f00420152032c007006e48cc94c8220809f008403c8049000e0074911870f0e36013c2868064809f1084024801d037e0d4c02784e322ba2a0413c4065800e0a0c13a94fc8043023c03c8049000e1084010926b02720192010c109011e01e40248007006e0074010810700e61c3c38d82e729ea185cb5590af0842140c28481d280430424047842100a600748809723038a140c284802103a74a3499f825c8043014c00e830505e6263407480210591071602481c5037e01e40e98006817f008405f82c883a70254118807b02162ada0e2c08f0842014c04a80790092001c0e281d32202019409d81471f810196118806483a70074286805300925f8c11e82e5063607640e941c5803a023c210804900460714a6a8829180602d2084c08f0842014c00e835302120b446e681c529a90426047801d026607e4276810909ba05dc185924f0ab10d4e00e813303f213b4084842114f64f1c9d2842c8267115c20641098842007415993a50325023e00e808f0a1a01e4024800709f2042482f824313ed042603c80490212001a047c08f00f20124003803724461c3c38d923321bd023e024800724b21c7431c922300f1002e0058132804b002c047400380060092055c003015508e6001838c8003002c11c8000869f002c000800309110566005815900010d36424800082ff002c0bf43498006195a140c28100010d162288000867b002c1be42ab8556000219cc3bb00010cd6005888500010cce00585f4842f002c10b4117822e0002195c0030c090c9e0018634862b165c00043138002000c265430b80060eb2184c00307bd064e0c9800085fb002c7d1412d800604b20d6c00b0359029e00180a685f7000c1c242e5800628b216fc0031a250b7600186228193002c06442db80165a720f2c0030016079216bc0030a990b46001868c859f002c48942cd80162522165c59f00010b2648f8000858f171400042c591fe0002161c00b103d0b0600588348577000c1b7402f801600ba15cc00b0f89063e005818e856f002c90242b58ee20002159c0030e810ac60018630855f000c39f42a780163002152c0030e150a6e614800084fb000c13e429980061baa14bc0030dd10a5600583448397002c0e541e9800607a2147c42b00010a2e0018962850f46a40004285801645da141c00b20f509fe00591b484f3002c84a42778016422a13ac00b20f903e607c800084e35da4000426fa80e0002135d3b30001099e9dd800084cb4a3c00042638c9e0002130d6210001097e85a800084bb000c321425b8006182212cc00b24ed095e8cb800084a347fc00041e183c2000206dc00301b5093e001863e849b000c31242498006187205bc0b70001091e001920a848b2494000423d8016460a11dc00b0bb102ee05d800080cf019c000423580163eca113c00b1b5d08960058db28447002c77842218016426210fc00b20110876005909c8437002c80342198016348a106c00b1b79082e0058db8840f002c84d420180163bb20fdc00b200907e600183f281a7000c06941f780160a2a0f7c00b1d5d07ae142800083cf002c1d441e380160eba0edc00b07610766005826283af002c12e41d58016097a0e3c00b2101070e005821c80bf017c00041bf801608620dcc00b1da906de00590468367002c82241a78016410a0ccc00b1fe100ce0018032817302e400040b5816a00020cbd161000105c60b8800082eb05d4000416380163bba0a8c00b1d8501c60058071211d04ae000800b00925f8c4e09351047101e60248007032e3b2400e80790a1a45b4968822b027245cc9a88f990016400c81485bf0255045600085ad18b60a1c1f6933f02a2045437d94a723f50546005818f07520bac8fd404f979618345d5815102c6013c5e4413d800204f40c940798092001c0cb8ec9038214aa024c00100be0f640248079010d05e60bc89a4832f04dc00e84f9032e1434118891d03321c720cbc197205106660db8ff6832f04dc92c87210fb22d1c00e4195801642420bbc003186104de00590028243002c84940cf8016423a02ac00b2119013e21c8bcc803b002c00e812124de0fec02780d100aa52ac06795b705ba04748c182dd295605ac3f68a7d0a52584a067c31d1766033a094c00b075e1e0c03441218002002c00e817709c2048409495b70432013c06882dd063a1bd4373920d2bb20bc417782ed026e4d4483d817d0172593c43c41378002) (ReplayFast.packedGroup 6 0x3ee5648c0b181203ec4ad8441065230320e1c45712220b744418579014e078c1618c0718e2136c166419188ae137448882dd003a11ac24e801f1d8a34647638025002e108c4418ed1274a0c5476985bb04da08bc2bc83990679062622b800309ba244416e801d08d6127493581890216346476384230049062693581c92baa0b74b4781c1038649ac26e801d08ae11ac24e8ad515562b4c0c481912b8e009476341c9a4d613744098457097a072415286d30805072616e845709ba12f4328828f0cea0ba20c4c45709ba244416e82df0312108c1698b151a49062e0c595d9274907060e081c9000503ee0ba80fb28a90726a7b81c5803a5652001c45700be069c26e826f04e2244402281c50222000c0168248838b56c40d382dd0b36017c1388045056e020a0e1c1e309be49ac409841b0dae0af20e0d27f02b6070401781e3038a071c27081c302162abc26b81c8838b017c022827104fe079c18f8082838307140e0805f0392007405a81cf02ba3bdc76293fb1d61073e0e4805f02b649fc19780b51d7a07bc7cc84d7072e2cfc0d6837e8383056c93f81cf0382080477d8ecb072e042c55641c18382070a0e7c15b065a00740e4826f12b60c6c0e08ec51f323b1c084809e8383007c00e815b24fe070426b81bf167e0e5c77b41c5838a072675b832f1df5071e190895a811f266c04789ba838b06c40e1c1f51d8906fe170941108a63ac20d8c4d724fe056c0d881bf138607062708128837f054411180ad04f20b0c0f18add0c662d0a0d8d27f01e200740d88ec51f323b1c229841708f906c600e8ef909ae0cc418b8453082e3aca0d5c2ef05da07da0d3c05f032d065615b80e083130d1416f406b80d6070a042c06b037d001e0428006810f021c00340838106001a045c08b000d043e08780068223044400341858422001a040c081000d05fe104800680ff01fc00340438086001a022c045000d011e023800680bf017c003417786265e020a5c14b067103be077801e82cb0fb419541618d4a07220a7c2ed0bf1051e37b8520828b16040b240abab6602aa09dc1450e6904d61168be2825f1b640d8412b8b4e007a002c005003d04866468064822f216400f4115851a007a05fc0c1017d01be03782d68227189c097410d812e488a084c65d041d036609a80a6819f08c403240cd84c60a52065d27d003d01262ba804881935cfc43d408580be0212043c05f010d020e02f8082815305c47cc40978406007a049c01d1bbd024600e8dd680f30c7c0ed407181260a0c0a6814703f5014e02881d901c1007e0358065077e007c025915104560f6c20080710146014a038c01f009645441158065034e05fcafe406f86120a02031c4af096e096c05c403d863a562c8b2915d22d60334074401f81e201ac03283bf00de04dc01e819500c608d40658929019e057400f828280c701940378137007a018c0ca406f80ca0154acb8136807b042c032809710f603cc037823504f204eca65871f1ec600f4141406f88e2019600e81c6803f134400f4011851e0cd2006c01d00ca003414881ab2a6e14ac19981f903be00440c2400d80de001c038804b22a254dc050822b02720034812900f1f32114c00e901903460d34b5c400d80e2001c0fe81ab00f208541cb81bf001a267c047c29b04fd01e61208071800e01bc032801d1e023c340c48ec880df01948b98ec9003a01948b98f0109fe07fc0378f1100e2001c93e870f0ea224f2038c05f04e232dc78a85c30c660e7426d814f05265324913406f803a44c47804065803a4d9c003805f04a20114134824f00ca01bc038935900f222748614079803a03cc65b8fc9218e170c1ce84db055501c69ac8dd680df01949b38007048a0574121801d26b242fc26b83e880cb57ec02cc01d2031014e2d7801d00a6151c0ca4053832a45ec0e3404fa04609e4a0c903c809313b463e402194da5bb4037401d80a60704295801d00a600848b681c1009e073c141806505f60124201805909ca1b8c3f8887880cb45cc02940598042014c20184e5003a016405e83c903820bec28780b72356064c08a404980a6016401080bd003a01248b68259009e001c1fd85cb059602a413c81e3042d016601080530382013c03c8049000e042c0ca80cf024213442d8812b05250086010804f01e20194027887b00f2012400e81c122da09bc17e83c901b202440ea899705f60164270830b2966189c30b868a80b30704054827903c60b0c02c406580a60704055804f00a6493c13c80a900f2078c0e0852b05860bec02cc0c90d8d014e01080f1009f0124003804f037e080c02c805313e101660248007009e080c0df801d079227ba029c4150092001c0278203037e007403297e301f2044c8d58053065227e41e889fd0a5e01645b3404f8092001c1018079003a13e4085927d0e2a1c1c02784d700e21504149862f2fc608f404784f513f601661fd8058811f007427c8049000e01e4085927d00e21c3c139850d224e0084788407180f20124003810b24fa1c4c7b1804f2a62007428685bf215d013e024801d0a0e143c010804f26a20194b558617265a0304038978d06924eb478640719382531c6e687e5022d0196024800700f2042c00e8065232626944d89691079226b44d3852f08820a4a032c049000e01e40858203133d013e03c8049000e)))) (q (q (ReplayFast.packedGroup 6 0x174400b85c7016a05640558172800f5b3408080070116011cb4f40ab802e18b451a8133027a102418a406b8282069a00dc203129d005e00d804d029e02ac00b806b0586078c00e8187080209840cb827102ee5b1c07a82b713d903d61eb8a5681570bc41778401003a0984164845d002101ae8b9804d0036138c03586f9070203d4ae882c703ad01ae00d9173003a054c271827b009a0b1c4ba81f90156154c0354153859e075c3068212815709ec4ba95d90925005e00d80ab002e56c465b811b03c625dc874414f89ba0b7422b93a51222108a00bc01b0ed202ac0a795b1003a407400b8ecc829f007420082572b62050e1308158815702ac20184e303c6127400d801d0802046c1308ced032e2dac0a0c1ab030d02ae20184e3009a007423590b3204636348b9814101e601f47cc406b85da0c8c98a401b8806137424181f9056615e400d402580ce017ca3b9239063201aa00dc4032276161433b848f003a100406c813104c20b2419a8303035d005e23580950286005c16e8457000a244402f95b1013202ac012830b196e0c540b582e8802f11ac0a1801b206e053c00b90391f32086c01f8978829f086c1188d8108ba0b1403096d7207242b433a90e903c616ec1cc81648037006c10d8231007e213c81c414389ba409a050c197016a010c0509151069e037414781270591050676984e31d95045eae28ec8819b3b2411880cc8177025c08b88a104d2015c05d413f8dca222209dc0fd000208e48d68637030e0c8c306888905da07643f28255215e42cc27d8c3d18221ab461d412f803a565413081a70b360b7403082c882230a6c0ed40eb809a09c4af180b480f30a6c03c40e7809a19dc2b8857b09ee0a2a06fc0450105035e2ad8000819b47cc76440bd812e0aa4450826900ae065a057c03b011313545e140059d9202240558141000902ae24e80ed002d029e0f8828e810f021c00f4089a64e007a043d5932051001600f823123e6022424e8417002e0014819404d80ee100c03b804d0be6179417b82f505d60be416a82d309ba138c34f91d903b6021c02f80a7049e0b24023845d2c160044247807b0e51021e03b804d09c60bd426e82eb05f2076c2f291d905a60b640558d8b02c2123c2458086815701dc02684e305ea0bac17c895b03b621ec085804f0285029e02f8043049d024e0518000809b02f405580a702720074bba80770be6024c201804d015e0bac17c895b134e042c6b891f11a31013616a8a3f05a628c419d8347149e29dc377804c8127000405580a7027200740498d3923e23772049c87b003a5dd403b80ab14e617042da80bd014e04e4049803b23e234c469d8d3f02ce493c69a409390f60074bba8077015629cc2e085b5017a029c09c8d291bb2024c6f080371916493c6ed40ab815602f602f8045049d02ae00e977505d60be416982d9015601444ad80e881570074bba82eb05f20b4c16c895b01d2005402580b502ba02ac20b8d2901be35c2055c87b1a62366c1718d7a814f0074bba82eb05f20b4c16c808781ce03ac4ad8044809f0474035404d85d60bd40ed403d865e19a409d81dd07cd008615b8086800345cc295801d009a54cc05380010156493caca840107fe0b2c263803d003a565433f81e305820074aca8021009d02ae00e959501790006053801d01565654200823b07fe1bc406881312a6646040268153017e0b24033800105da256c035946927ee5e9407440ab814e0074aca82fc814f54cc026805f034e09c40889181009a017c05a80dd04e2029c927953702f9029e05b9181009a017c05a80dd034e0074066953303c619fc09782c90212099c0c3862901ae12c4053840119da02aa06bc629003a240c6c68de31ad2035c701412f80be02d40d3812f024e029a091c03b2909044619a82b703da034c0414109822204160c2808281fb08aca8e800a81f708c400f40f780be044408240d788a64fec09f815d2822017c05a40ab87f602848a8801d00be069c13480d701ba0b2424e81ad015632fc06480f722e209e207bc2771fa6048c86740c9859206b400e80c921b1037617880fd01ee0a6404181bb03c9035e0ab812e8193057416481ad015640f487b93fb1fd9029e0fc80110b3608ea047c2f3016e017c0228111016a020c00581d90632053c4ac8354805705b405b8306800705ec001802b00be02d40ae802f803a057a015c01d000649fc015802f0216023c05381b1003e06fc7848ef71d661e143a38dc1107a08a433640a78216080475b8efb0f0a1d2404fc6390219023e001802b005e042c0ad927f09ae080477d8397011d00be883801d24fe3b2c7628f991d8e11d4229809f290a19743318311098e3b4c76783270ba251cc37f402b803a000c0ad927f038200ac555810b1d963e64763847508a6105ca428b2f087a111c5989305167100ae001801d02b649fc0e0802f165a029c4ad817515f20324015818d09c22cca064c15b24fe3b2c7628f991d8e105c04f8b2f01ba0422053c15b24fe0c9404b8b02805f00bc0e3402b83c60b0c59640038382115c00184dd05ba24440c481910216029c06b968f0056108c00581d9159100ae43d8d2500560e5c56940a78006064408582dd09ba07049d2824d0392029c2bc81c3019203ea053c1c10006064408584dd014d072619b91072a81029e00581d9014e) (q (ReplayFast.packedGroup 6 0x17c05b804511b2023c08491e5035100860008ec88037403c00a8ec9002f004c00e805f0142028c0568560802b001c02f80151af6031c6be801d206609c480d807d2bf601147cc8ff9021200aa00ad7a700b1004e35280130456008407e95d1002a01ac00a8027034d005635280630042007c00d801f0026008400a822b002e5474037839d0d4a018c04580bd244d005e00f86a500c6008400b801b80f20dac00d4017800e1a9403180210149005601080130456005407e95d1004a065c1388016804f0084009822b0d4a03f4ae88063035604444a84015802608ac01086a501fa574428580630092009c00a8197066a06ac03a86a523b20102024c6a5002603f403180210456574408e830d066a017c027831f12a1009e0108013045603f4ae886a5004e0cd491b91ad00920a6c15340498d4a018c020c02112a1009e00980fd0a0a142c0338303034a00cc013850b0d4a0bbc8ec82870606018c010804d00ea313c676845f0ade07e2010c0130456008407e804900ce0c0c05b811d0082069402880e080831a9402482ef23ae01d40098063008208ac0109181008e007c45d895707f649e47644051849a0134028853f108a0aca024c013008208ac01091811a5e001c00980fd049a1a94115802100ee4724200801d0092013429f814500d209f40a14077a276009419a4069800e0134bc080a709c9010600980fb0026033c0038021002608ac02686a5008201a400c820b01fa44ec053812c80d308c40094041807e017c05a80130cba0104118841709aa2a2c62f80a90435010632e80768043001c009801d004217240e5806900be02d40ae806f0082021c0a480c528fd021e0108edb008208b40094041800e004c010806f039600742e4865d00ee06e40208089089e000c0b1407789b200fc0a48417291e4b1a037c06f02a208dc0cc406f846208b47604069800e008400981cb003a172407e865d009615c40fc844d015d012e00e834a8043001c00980fd049a08ac3529151042a00540f191b7032e4ca41a14019800e031c103401780a20652009c00700261a94043801900de005c01091cb049a19f430588ba804301bc352801700d2012c010801f12a201dc40d916b017a0a8c36089fe80ef02ac4a840218d4a017c0d38077016a33b4059802081570fec352916b003e29ac53686ad04062ea2034c6a500d101be00386a509ca046c034c0b901150066003808700261a9400c84e5015602e4037801f00d2294a037c0070d4a13940378077120502e600391cb080502ae26a800709b6133c8174069800e007435282b905860e6408b9010803305ec034805f034e011405a80ab018602e402f8271034e01340ec81d703ee0adc1938303010614fc00c40ab80be02d405580b981720762034c007003a1a9400f80690252001415c40bd8d4a296c354801714b902e60d697808167240c67684b10b3607e203bc04500ed008602f8271034e0fec01040ab80be011401981ed066901be02f81a704e201ba052c4e50117022c52e8a5b0d56294a045c08b154e1b0c544408b8d5a1adc54340878d4a078a037c0070d4a139416b88ed0d3e16842ef86370165004e0378013143501be35280638236005e03780630d32100c15785a1097202e2009c685002e004c50a83fb1415004e35486af0d6a004a00bca1114361ac435b86ab0027285c50495611431001e003801f000e004c00b808b0229005e0438007011645cc00980a50272005c8578397017a000c05580cb0e96473205ec0070026022c05281390255022e04580868027021c003810b017a019400e8017019a45cc0098ef6819b007486140bd810e001c0528139003a005c04a89732efe027e04f871c8177092c1504087814a05547cc8007010e005c00e901f22e63b2401a801f123a1c7431c8719222a029409c80970b7e02ec14f815d00122fcc08c4087800e005c8b980871d9102ae0038017022a3c7a052c007002e029407c895b064a02ac07e809713c902960558007003e005c05280bd134208c47648003019a138c4d584d1050a42b2066c1e30586268a05ec007003e029400b80b1046202f450289b90116007406681e314120d4485787e12019033600e84e3131e0ffc5088261016a111c50b813f092e126c409845d0202576205ec007003e02940588231019a138c508831d01790336003801f014a005c0588231011600740f182df235a282408d8a1714361acc8118445019902f62238a168117042c003407f803e4964390871d0eda18e405e4077a2ca45ac041400780be069c04580f901ce001c1ff812f00fe01dc079c33501a20562073c08b00be09c405a95b110525b32068c1ed11b1022e045800709ba064c271805f016a0074055801701fa28544d08a0f04ee04ec3a640ab802e018600081d8800f138c26e805f04e202d40d3801707f6001c11d859b00c1022e0d3805f04e202d400b800108060ffc03b8193011601ec02380dd010604bc15b408b81fa28444d0843d141d01de201801701fa000416e859b288206ac09e818b03b22b6a011c2310985005e045801d002e56542e885c700ee53dc0c98131004602ac17980f3020102ae0c3895b02f1008e00e801701165654a7b819314be17442e3806f14da034414380b9016a27540fb82db0356008c25282ff149a061c07383b921d1022e414805f002e) (ReplayFast.packedGroup 6 0x1c018808b002600040408049020601da009c01b003a009c001800d000a028404c804322a203742ad802b00265e02013c003000a00c400d801d0142026402191510456085404595fb0296018a00ec0070062022cafd80488037002c0018021000e011c084802d0146006c013801c805b007c0038031011600048b88080800f00c400380390062022cafd805a800f002c00180450062022c084800700e200ec1188417004e07344a240078016000c0228109012a022c01a8027000d00ae00180af00e9009626b808680430574006401f84d2002a008c00504e1003600280b48017000c0d3400580be000e00f80050006003400594270f46023400880050ab604340104011803e4c9c005400d800a156c00080088017002c002855b00223b2408580248017035c002c00500220034005802b042a0e7c00f402b8016003408584d70056509c3cf87a31ec6023403495dd02ba015c05a402b801a002c00f810d0e263d8ca98802c80170034764802b0146025c04281c5001600c2015c215003e08bca13879903c2103a013c04d0055007600e8026804b007401240b3803a0afa001c0030175004e00980c8800f001c09440b1803a001c0b7402f800e00ba057c007018d02ae003801d03a102a6003801d186d029e00183e2814b013415d409f809a181a049c04d052d023e00388688117004c13c4089809a09aa043c003033502060098f2680ff004c769407d8006296203dc007044101e60018a5080ef001c0098f1c80eb004c00390f880e7001c0fd40718026001c81a406f800e1a02036c00720d101ae003801d219501a6001819c80cf001c870406380263eba030c04d060d0156003805480bb001c786405b80263ffa028c01d000e4162025c007036501260098ee48083001c7fc403b8026363201bc01d1e0900b600e8ef68037004c6a0400d800e007c78690250146042c006905e8033007400d4011800e007401b8011005a019400c901a805b001c812801f26721c3c0864019813e4cda008c01f264e000c00e8739203100160038003000a40a439c90de8017000c20083ff0dee2ea2002c0011e21000e002803b008201241cb80110002001401d804100920e5c0088065008a017c025802d006602fc001924f0032002c036404b800e0194105820d0432094cb6f402d805a0104022802901be014402580e280a3001c020802d0052037c0d381ed000a00ec02483970022017c05a8271008a013400e815b024a05b4132894d020a03a403d9167183e2502027c02d0302012e9ae935a8053011408780f68023001c02f80b5008a069c026801d0ba202b420080bf01420ac4019807103da0044ba48b9b0102044c0144049800e010402f80b5008a069c01d801d071e0a0c02485d1042a02b420080bf006607b400897491736043c07b808115fe26da024c2830076010402f80b5008a069c00280490b96000403080f3000e1274001817104be08c49414049a15e0a0c119806101a90106002803b003e0e5c025801f0b5e17445f08001008208c403f4041803a3bdc05881148057017c138802b001d00f607e87e1000e437a01dc2c3000900e6009800704f2565c9ac906e806b004c6fc4031802600748634027800e004c7858f1d27f63afa012c0071e06045478c401b800e42fa007c05f01a20cd2004c01d1e0100160038013000a019413c801f03f6017c00480ad0142086c0a8807125910026003828300ca087c000815100e2094c5a740058036403c0128009001e001476495ad0e3a1e7401394270069009e003801b201e009400784c7004e4092002c007098e000405180050062009c8194031800e00ec0138ff903fa13fc09a40058062001401a84e1053a3fea01ac013000e5c2481a4031802640fc2709038804f113c013400f800e004c0048025098e0074807901b20464084270901d089e003c018901f0cd25e1c3eb91472a6e30ac23d4031801e007400490210036403c0518ff50242036401c81fd2a8a068c3ae8753036a0cec01e400f8026001c00e901b004a408c270901d0012408400d82891d9100260038013004a131c00e801b201e00c480d902309c2407422780411d9200d4546800f203e1c6438e871f222a1eac31c914700110106009801d0062408c00d85cb201e100406c800101260a3c00e8ff503fa0e3c1308085016a27ac19f8793024e26da018c01b00623b24ad6871d0f3a509c00390248063403c00d8025098e0364018840f000e00040518ff903fa0cbc01ec08513d500c6000828f089a009e01d812306b22f0a002c007002600ec263903509ca001436c8417185629fc7cc402580360074ad34009800e007480d814d1ade35cc147844d0b1a08c41c88395012e0a7c039800900b601743c0877d0ffa1d0c013901d01de0092013c013029a23c40cf84c908720d04a3884a9023e05a2012c0ed1f31006e1c7900f0036008404a805f04e202d40d381d9004a0cd415b81ed00be011406f81e911b2034c34a8b14804b0e3c807801b00420254020814d00be02d40ae8271009a00740188025203e35d401e8026804b001c1c7900f0036008404a81d9008205340d38269006251fc39087610ac6011405b805f04e205b446c802503424fb4b9a4041800e0e3c807801b0042025402f8271009a00740638d7d203640cc03e80279f3200ac012c00702da))) (q (ReplayFast.packedGroup 4 0x455a00cc0150026000400d80ab0012005e0598059001b000401084d70032026a004c01b012200440058015000a004c00180010012006c03285bf002e011c0558109001a0c040bf81eb03da024c041805301fe034c06d8621137d003600280110016001c006800301d60cd40448061013e172c05f80dd01be2b3c6178c4910d9006e00480170fc2000200bc01301f9002600980fd002603340098001195a251420b803c8003004c00080050042002404c802e80130054004801f0026058c01b91711e3d0056009800080130024002800b00060084009801100ba011405f803303da34bc01480df005e3c440b68183129a524a009c005000e000c05680a10026002400280070022002c00180ad0142004c00a8d2f016205b402280bf012604240de4015800a001c00180ad014203c4009c01500aa001c010801500ca004c07284c702920064a484015800e008400980e5098e005400b81492b5a00668dc8086802f000c0578067000e008400a801301ca131c1479339028e1d1c0348007020e02b40c98079087e029c03e860f0151005600c8021000e004c07284c70292021cb6c874680270164009801700e6000c00a900e802f04dc0028007000602b40508116802700140018007015a028476440078006022c003801300fe005c00040138036) (q (ReplayFast.packedGroup 3 0x172c0c786fa8003000409c80030012001402288d90e7a002400280030022006c02288d9018200a402780de8003000400680150026005a006c013000200640354001800251fc38f8f63003e0034484801b004201b402084d1010d003600f80010026006ca3f871f228e003420b95a9195640dc2808ffa803f004c00a80010042007ca3f871f1ec6008c012808e803f004c07e80010026007c01f809d0e421d84013807b2ca6012a013c0010026006c01f809d0e3e451c20b95a9195606dc280821c803b05b4004401b82f6002200cc00100ca1d5c0284009802a004c000801f0012006c03280b301560064035805103fe) (ReplayFast.packedGroup 1 0x11003a002400580030026001c00080470182042404980a50bba179c313800f00de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34996 : (runProg 6 (evenMask 217) (s34996,get4 s34996 0) p34996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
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
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h52 h72 h74 h80 h85 h94 h99 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3891,(R Z7424 u80 80),(R u1 Z3 1)⟩,⟨(R u52 Z1005 52),(R (R Z4798 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z5431,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2950 57),Z6666,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z187,Z4178,(R (R Z7643 u35 35) u99 99),Z187⟩,⟨Z1183,(R (R Z4883 u8 8) u72 72),Z1183,Z1183⟩,⟨Z2356,Z5700,Z2356,Z2356⟩,⟨(R Z3209 u94 94),(R (R Z6839 u35 35) u99 99),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u91 Z555 91),Z4488,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),Z5073,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2560,(R (R Z5994 u35 35) u99 99),Z2560,Z2560⟩,⟨Z3315,(R (R Z6992 u35 35) u99 99),Z3315,Z3315⟩⟩,⟨⟨(R Z775 u80 80),Z4704,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1586 91),Z5299,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2797,(R Z6332 u80 80),Z2797,Z2797⟩,⟨Z3579,(R (R Z7143 u35 35) u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4006 u8 8) u72 72),(R Z7451 u80 80),(R u65 Z25 65)⟩,⟨(R u21 Z1044 21),(R (R Z4819 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u74 Z2161 74),(R Z5468 u36 36),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6726,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4242,(R (R (R Z7688 u35 35) u94 94) u99 99),(R (R Z295 u72 72) u102 102)⟩,⟨Z1212,(R (R Z4900 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2389,(R Z5765 u36 36),Z2389,Z2389⟩,⟨Z3262,Z6877,Z3262,Z3262⟩⟩,⟨⟨(R Z644 u5 5),Z4542,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1426 91),Z5099,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2642 u116 116),Z6054,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3378,Z7029,Z3378,Z3378⟩⟩,⟨⟨Z830,(R (R Z4736 u8 8) u72 72),Z830,Z830⟩,⟨Z1628,Z5339,Z1628,Z1628⟩,⟨Z2841,Z6390,Z2841,Z2841⟩,⟨Z3639,(R Z7305 u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4040 u8 8) u72 72),Z7502,(R u1 Z45 1)⟩,⟨Z1106,(R (R Z4842 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u44 Z2235 44),Z5505,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3105,(R (R Z6770 u35 35) u99 99),Z3105,Z3105⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4324,(R (R Z7736 u35 35) u99 99),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1245,Z4947,Z1245,Z1245⟩,⟨(R Z2432 u103 103),Z5822,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3279,(R Z6932 u80 80),Z3279,Z3279⟩⟩,⟨⟨Z679,Z4596,Z679,Z679⟩,⟨Z1504,Z5144,Z1504,Z1504⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6100,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,⟨Z3460,(R Z7072 u80 80),Z3460,Z3460⟩⟩,⟨⟨Z914,(R (R Z4760 u8 8) u72 72),Z914,Z914⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5379 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2874,Z6489,Z2874,Z2874⟩,⟨Z3749,(R (R (R Z7344 u35 35) u94 94) u99 99),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4110,(R (R Z7534 u35 35) u99 99),(R u65 Z116 65)⟩,⟨(R Z1144 u85 85),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z2316 101),Z5574,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3173,Z6801,Z3173,Z3173⟩⟩,⟨⟨(R u74 Z504 74),Z4380,(R (R Z7785 u35 35) u99 99),(R u74 Z504 74)⟩,⟨(R Z1330 u10 10),Z5022,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u104 Z2469 104),Z5860,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3299,Z6956,Z3299,Z3299⟩⟩,⟨⟨Z728,Z4658,Z728,Z728⟩,⟨Z1520,Z5183,Z1520,Z1520⟩,⟨Z2768,(R Z6234 u80 80),Z2768,Z2768⟩,⟨Z3524,Z7116,Z3524,Z3524⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4782 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1882 37),Z5408,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2932 121),Z6566,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3823,Z7385,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3980 u8 8) u72 72),(R Z7431 u80 80),(R u1 Z9 1)⟩,⟨Z1018,(R (R Z4802 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u121 Z2093 121),Z5445,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2955 57),Z6702,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z191,Z4194,Z7650,Z191⟩,⟨(R Z1195 u85 85),(R (R Z4888 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2362,Z5734,Z2362,Z2362⟩,⟨Z3233,Z6846,Z3233,Z3233⟩⟩,⟨⟨(R u44 Z574 44),Z4504,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1394,Z5081,Z1394,Z1394⟩,⟨Z2584,Z6018,Z2584,Z2584⟩,⟨Z3339,Z6999,Z3339,Z3339⟩⟩,⟨⟨Z783,Z4714,Z783,Z783⟩,⟨(R u91 Z1596 91),(R Z5317 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2804 u102 102),(R Z6344 u80 80),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3603,Z7162,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4016 u8 8) u72 72),(R (R (R Z7458 u35 35) u80 80) u99 99),(R u65 Z29 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4823 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2170,Z5476,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6734,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4256,(R Z7696 u94 94),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1224 u8 8),Z4905,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2405,(R Z5776 u36 36),Z2405,Z2405⟩,⟨Z3266,(R (R Z6892 u35 35) u99 99),Z3266,Z3266⟩⟩,⟨⟨Z654,Z4550,Z654,Z654⟩,⟨(R u91 Z1430 91),Z5116,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u52 Z2648 52),Z6062,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3385,Z7036,Z3385,Z3385⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4743 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5363 u36 36),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2855 u103 103),(R Z6450 u94 94),(R Z2855 u103 103),(R Z2855 u103 103)⟩,⟨Z3665,(R (R Z7311 u35 35) u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4048 u8 8) u72 72),Z7509,(R u65 Z65 65)⟩,⟨Z1110,(R (R Z4846 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5510,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z3132 121),Z6777,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4334,Z7754,(R u74 Z488 74)⟩,⟨(R Z1252 u72 72),Z4954,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2436 44),Z5844,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3283,(R (R (R Z6937 u35 35) u80 80) u99 99),Z3283,Z3283⟩⟩,⟨⟨Z686,Z4612,Z686,Z686⟩,⟨Z1508,(R Z5152 u36 36),Z1508,Z1508⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6122,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3471,(R Z7081 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z922,(R (R Z4764 u8 8) u72 72),Z922,Z922⟩,⟨Z1752,Z5383,Z1752,Z1752⟩,⟨Z2889,(R (R (R Z6498 u35 35) u94 94) u99 99),Z2889,Z2889⟩,⟨Z3757,(R (R Z7353 u35 35) u99 99),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4126,Z7552,(R Z139 u99 99)⟩,⟨Z1148,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1148,Z1148⟩,⟨Z2325,Z5587,Z2325,Z2325⟩,⟨Z3178,Z6819,Z3178,Z3178⟩⟩,⟨⟨(R u74 Z509 74),Z4410,(R (R Z7790 u35 35) u99 99),(R u74 Z509 74)⟩,⟨(R u27 Z1377 27),Z5037,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2511,Z5869,Z2511,Z2511⟩,⟨Z3303,Z6972,Z3303,Z3303⟩⟩,⟨⟨Z745,Z4666,Z745,Z745⟩,⟨Z1526,Z5189,Z1526,Z1526⟩,⟨(R Z2777 u38 38),Z6292,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3546,(R Z7122 u94 94),Z3546,Z3546⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4786 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1898 101),Z5412,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2936 121),(R (R Z6584 u35 35) u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3861,Z7390,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3992 u8 8) u72 72),(R (R Z7438 u80 80) u94 94),(R u1 Z16 1)⟩,⟨Z1029,(R (R Z4806 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u121 Z2109 121),Z5458,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2976 121),Z6713,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4210,(R (R Z7657 u35 35) u99 99),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1199,(R (R Z4892 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2374,Z5741,Z2374,Z2374⟩,⟨Z3245,(R (R Z6854 u35 35) u99 99),Z3245,Z3245⟩⟩,⟨⟨(R u74 Z605 74),Z4522,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1400 27),Z5086,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2588 u116 116),Z6028,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3353,(R (R Z7006 u35 35) u99 99),Z3353,Z3353⟩⟩,⟨⟨Z793,Z4724,Z793,Z793⟩,⟨Z1608,Z5324,Z1608,Z1608⟩,⟨Z2815,(R Z6358 u94 94),Z2815,Z2815⟩,⟨Z3615,(R Z7293 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4024 u8 8) u72 72),(R Z7476 u80 80),(R u65 Z33 65)⟩,⟨(R u21 Z1098 21),(R (R Z4829 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z2220 u99 99) u108 108),Z5487,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u52 (R u44 Z3066 44) 52),(R (R Z6739 u35 35) u99 99),(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨(R Z326 u5 5),Z4288,(R (R (R Z7703 u35 35) u94 94) u99 99),(R Z326 u5 5)⟩,⟨Z1229,Z4916,Z1229,Z1229⟩,⟨Z2412,(R Z5786 u36 36),Z2412,Z2412⟩,⟨Z3270,(R Z6921 u94 94),Z3270,Z3270⟩⟩,⟨⟨Z666,(R Z4568 u36 36),Z666,Z666⟩,⟨Z1470,Z5130,Z1470,Z1470⟩,⟨(R u52 Z2654 52),Z6078,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3441,(R Z7057 u94 94),Z3441,Z3441⟩⟩,⟨⟨Z898,(R (R Z4748 u8 8) u72 72),Z898,Z898⟩,⟨(R Z1657 u80 80),Z5369,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2860 52),(R (R Z6458 u35 35) u99 99),(R u52 Z2860 52),(R u52 Z2860 52)⟩,⟨Z3726,Z7333,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4084 u36 36),(R Z7516 u94 94),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1114,(R (R Z4851 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u37 Z2284 37),Z5535,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3142 121),(R (R (R Z6784 u35 35) u80 80) u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z495 74),Z4348,Z7760,(R u74 Z495 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4963,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2442 44),Z5850,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3291,(R Z6944 u80 80),Z3291,Z3291⟩⟩,⟨⟨(R Z697 u10 10),Z4632,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1512,Z5162,Z1512,Z1512⟩,⟨(R u101 Z2732 101),Z6130,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3489,Z7089,Z3489,Z3489⟩⟩,⟨⟨Z929,(R (R Z4770 u8 8) u72 72),Z929,Z929⟩,⟨(R Z1760 u102 102),Z5397,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u104 Z2899 104),(R Z6524 u94 94),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3810,Z7360,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4150 u36 36),Z7558,(R Z165 u36 36)⟩,⟨Z1158,(R (R Z4871 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2342,Z5656,Z2342,Z2342⟩,⟨Z3192,Z6826,Z3192,Z3192⟩⟩,⟨⟨(R u27 Z522 27),Z4444,Z7834,(R u27 Z522 27)⟩,⟨(R u91 Z1381 91),Z5043,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2525 121),Z5958,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3307,Z6979,Z3307,Z3307⟩⟩,⟨⟨Z765,Z4672,Z765,Z765⟩,⟨(R u27 Z1559 27),Z5202,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2781,(R Z6310 u80 80),Z2781,Z2781⟩,⟨Z3563,Z7131,Z3563,Z3563⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4790 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1903 101),Z5417,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2940 121),(R (R Z6594 u35 35) u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3875,(R Z7399 u80 80),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3998 u8 8) u72 72),(R (R (R Z7444 u35 35) u80 80) u99 99),(R u65 Z21 65)⟩,⟨(R Z1038 u116 116),(R (R Z4811 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2148,Z5463,Z2148,Z2148⟩,⟨(R u121 Z2980 121),(R Z6720 u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4226,Z7675,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1203,(R (R Z4896 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z2380 u102 102),Z5749,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3257,Z6872,Z3257,Z3257⟩⟩,⟨⟨(R Z639 u5 5),Z4532,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1422 91),Z5093,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2592,(R Z6042 u80 80),Z2592,Z2592⟩,⟨Z3372,Z7024,Z3372,Z3372⟩⟩,⟨⟨Z800,Z4732,Z800,Z800⟩,⟨Z1621,Z5333,Z1621,Z1621⟩,⟨Z2834,(R (R Z6368 u35 35) u99 99),Z2834,Z2834⟩,⟨Z3632,(R (R (R Z7298 u35 35) u80 80) u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4032 u8 8) u72 72),(R Z7481 u80 80),(R u1 Z38 1)⟩,⟨(R u21 Z1102 21),(R (R Z4835 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 Z2227 44),Z5496,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z3100 u116 116),Z6765,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4304,(R Z7721 u94 94),(R (R Z350 u72 72) u103 103)⟩,⟨Z1236,Z4943,Z1236,Z1236⟩,⟨Z2424,Z5798,Z2424,Z2424⟩,⟨Z3275,Z6927,Z3275,Z3275⟩⟩,⟨⟨Z671,(R Z4580 u36 36),Z671,Z671⟩,⟨(R (R Z1498 u85 85) u94 94),Z5135,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u52 Z2662 52),Z6090,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3447,Z7065,Z3447,Z3447⟩⟩,⟨⟨Z908,(R (R Z4753 u8 8) u72 72),Z908,Z908⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5375 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2866 52),Z6472,(R u52 Z2866 52),(R u52 Z2866 52)⟩,⟨Z3743,Z7340,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4094,Z7525,(R u1 Z89 1)⟩,⟨Z1137,(R (R Z4856 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u101 Z2307 101),(R Z5546 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3150 121),(R Z6795 u94 94),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4360,Z7767,(R u74 Z499 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5013 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2451,Z5854,Z2451,Z2451⟩,⟨Z3295,Z6949,Z3295,Z3295⟩⟩,⟨⟨(R u74 Z715 74),Z4644,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1516,Z5174,Z1516,Z1516⟩,⟨(R Z2748 u85 85),Z6146,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3517,(R (R Z7109 u35 35) u99 99),Z3517,Z3517⟩⟩,⟨⟨Z933,(R (R Z4777 u8 8) u72 72),Z933,Z933⟩,⟨(R u104 Z1857 104),Z5403,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2907 u116 116),Z6546,(R Z2907 u116 116),(R Z2907 u116 116)⟩,⟨Z3816,(R (R Z7367 u35 35) u99 99),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z176,Z4158,(R Z7633 u94 94),Z176⟩,⟨Z1173,(R (R Z4876 u8 8) u72 72),Z1173,Z1173⟩,⟨(R Z2351 u38 38),(R Z5667 u36 36),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3205,(R Z6833 u94 94),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z546 91),Z4464,Z7842,(R u91 Z546 91)⟩,⟨(R u91 Z1385 91),Z5061,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2541,Z5982,Z2541,Z2541⟩,⟨Z3311,(R (R (R Z6983 u35 35) u94 94) u99 99),Z3311,Z3311⟩⟩,⟨⟨(R Z771 u80 80),Z4688,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1571 27),Z5215,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2788,(R (R (R Z6316 u35 35) u80 80) u99 99),Z2788,Z2788⟩,⟨Z3572,Z7136,Z3572,Z3572⟩⟩,⟨⟨Z989,(R (R Z4794 u8 8) u72 72),Z989,Z989⟩,⟨(R u37 Z1974 37),Z5425,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2944 121),(R (R Z6600 u35 35) u99 99),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3882,(R Z7405 u80 80),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3974 u8 8) u72 72),(R (R (R Z7425 u35 35) u80 80) u99 99),(R u1 Z5 1)⟩,⟨(R u52 Z1008 52),(R (R Z4799 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z5432,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2951 57),Z6672,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z188 u72 72),Z4180,Z7646,(R Z188 u72 72)⟩,⟨Z1184,(R (R Z4885 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2358,(R Z5709 u36 36),Z2358,Z2358⟩,⟨(R Z3210 u94 94),Z6842,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u91 Z557 91),Z4498,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),Z5076,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2573,(R (R Z5996 u35 35) u99 99),Z2573,Z2573⟩,⟨Z3316,Z6995,Z3316,Z3316⟩⟩,⟨⟨Z776,Z4708,Z776,Z776⟩,⟨(R u91 Z1590 91),Z5307,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2800 u102 102),(R Z6338 u80 80),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3589,(R (R Z7144 u35 35) u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4008 u8 8) u72 72),(R Z7452 u80 80),(R u65 Z26 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4820 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u74 Z2162 74),(R Z5469 u36 36),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6729,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4244,(R Z7691 u94 94),(R (R Z296 u72 72) u102 102)⟩,⟨Z1219,(R (R Z4901 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2392,(R Z5771 u36 36),Z2392,Z2392⟩,⟨Z3263,Z6881,Z3263,Z3263⟩⟩,⟨⟨Z645,Z4544,Z645,Z645⟩,⟨(R u91 Z1427 91),Z5100,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6056,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3380,Z7030,Z3380,Z3380⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4740 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1629,(R Z5353 u36 36),Z1629,Z1629⟩,⟨Z2847,Z6392,Z2847,Z2847⟩,⟨Z3641,(R Z7306 u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4042 u8 8) u72 72),(R (R Z7503 u35 35) u99 99),(R u65 Z62 65)⟩,⟨Z1107,(R (R Z4843 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u44 Z2236 44),Z5506,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z3106 57),Z6773,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4328,(R (R Z7738 u35 35) u99 99),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1248 u72 72),Z4948,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2433 u103 103),Z5830,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3280,(R Z6934 u80 80),Z3280,Z3280⟩⟩,⟨⟨Z680,Z4600,Z680,Z680⟩,⟨Z1505,Z5145,Z1505,Z1505⟩,⟨Z2700,(R Z6110 u80 80),Z2700,Z2700⟩,⟨Z3463,(R (R (R Z7073 u35 35) u80 80) u99 99),Z3463,Z3463⟩⟩,⟨⟨Z916,(R (R Z4761 u8 8) u72 72),Z916,Z916⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5380 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u52 Z2877 52),Z6491,(R u52 Z2877 52),(R u52 Z2877 52)⟩,⟨Z3750,(R Z7347 u94 94),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4112,(R (R Z7536 u35 35) u99 99),(R u65 Z117 65)⟩,⟨(R (R Z1145 u85 85) u94 94),(R (R (R Z4862 u8 8) u36 36) u72 72),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u101 Z2317 101),Z5578,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3174,Z6803,Z3174,Z3174⟩⟩,⟨⟨(R u74 Z506 74),Z4392,(R (R Z7786 u35 35) u99 99),(R u74 Z506 74)⟩,⟨(R u74 Z1347 74),Z5026,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u104 Z2475 104),Z5861,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3300,Z6957,Z3300,Z3300⟩⟩,⟨⟨Z729,Z4660,Z729,Z729⟩,⟨Z1521,Z5184,Z1521,Z1521⟩,⟨Z2771,Z6238,Z2771,Z2771⟩,⟨Z3525,Z7117,Z3525,Z3525⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4783 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1883 37),Z5409,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2933 121),Z6568,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3824,Z7386,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3982 u8 8) u72 72),(R Z7433 u80 80),(R u1 Z10 1)⟩,⟨Z1021,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1021,Z1021⟩,⟨(R u121 Z2096 121),Z5447,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2973 121),Z6704,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z192 u72 72),Z4198,Z7651,(R Z192 u72 72)⟩,⟨(R Z1196 u85 85),(R (R Z4889 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2367,Z5735,Z2367,Z2367⟩,⟨Z3234,(R (R Z6850 u35 35) u99 99),Z3234,Z3234⟩⟩,⟨⟨(R u44 Z583 44),Z4512,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1395 27),Z5083,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2585,Z6022,Z2585,Z2585⟩,⟨Z3341,Z7000,Z3341,Z3341⟩⟩,⟨⟨Z784,Z4716,Z784,Z784⟩,⟨(R u91 Z1597 91),Z5320,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2805 u102 102),(R Z6346 u80 80),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3604,Z7164,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4018 u8 8) u72 72),(R (R (R Z7459 u35 35) u80 80) u99 99),(R u65 Z30 65)⟩,⟨Z1095,(R (R Z4825 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u44 Z2171 44),Z5478,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6736,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4264,(R (R (R Z7699 u35 35) u94 94) u99 99),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1225 u8 8),Z4909,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2406,(R Z5779 u36 36),Z2406,Z2406⟩,⟨Z3267,Z6895,Z3267,Z3267⟩⟩,⟨⟨Z657,Z4552,Z657,Z657⟩,⟨Z1446,Z5125,Z1446,Z1446⟩,⟨(R u52 Z2649 52),(R (R Z6065 u35 35) u99 99),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3386,(R Z7053 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z883,(R (R Z4744 u8 8) u72 72),Z883,Z883⟩,⟨(R Z1654 u94 94),Z5364,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2856 u103 103),Z6454,(R Z2856 u103 103),(R Z2856 u103 103)⟩,⟨Z3666,Z7317,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4050,Z7510,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1111,(R (R Z4847 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5519,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z3136 121),(R Z6779 u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4336,Z7756,(R u74 Z489 74)⟩,⟨(R Z1253 u72 72),Z4957,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2438,Z5845,Z2438,Z2438⟩,⟨Z3284,(R Z6940 u80 80),Z3284,Z3284⟩⟩,⟨⟨Z687,Z4616,Z687,Z687⟩,⟨Z1509,(R Z5154 u36 36),Z1509,Z1509⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6123,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3472,Z7083,Z3472,Z3472⟩⟩,⟨⟨Z924,(R (R Z4765 u8 8) u72 72),Z924,Z924⟩,⟨Z1753,Z5387,Z1753,Z1753⟩,⟨(R u104 Z2893 104),(R (R (R Z6500 u35 35) u94 94) u99 99),(R u104 Z2893 104),(R u104 Z2893 104)⟩,⟨Z3763,Z7356,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,Z4132,Z7554,Z141⟩,⟨(R u21 Z1151 21),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2329,Z5596,Z2329,Z2329⟩,⟨Z3180,(R (R Z6820 u35 35) u99 99),Z3180,Z3180⟩⟩,⟨⟨(R u74 Z510 74),Z4412,(R (R Z7794 u35 35) u99 99),(R u74 Z510 74)⟩,⟨(R u91 Z1378 91),Z5039,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2516 121),Z5870,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3304,(R (R Z6973 u35 35) u99 99),Z3304,Z3304⟩⟩,⟨⟨Z749,Z4668,Z749,Z749⟩,⟨Z1553,Z5190,Z1553,Z1553⟩,⟨(R Z2778 u38 38),(R (R Z6306 u80 80) u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3547,(R Z7125 u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4787 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1899 101),Z5414,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2937 121),(R (R Z6589 u35 35) u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3866,Z7395,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3994 u8 8) u72 72),(R (R Z7439 u80 80) u94 94),(R u1 Z17 1)⟩,⟨Z1032,(R (R Z4807 u8 8) u72 72),Z1032,Z1032⟩,⟨Z2112,Z5460,Z2112,Z2112⟩,⟨(R u121 Z2977 121),Z6715,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4212,(R (R Z7658 u35 35) u99 99),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1200 u85 85),(R (R Z4893 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2376 u102 102),Z5744,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3246,(R (R Z6855 u35 35) u99 99),Z3246,Z3246⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4524,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1401 27),Z5089,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2589 u116 116),Z6030,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3355,(R (R Z7007 u35 35) u99 99),Z3355,Z3355⟩⟩,⟨⟨Z796,Z4726,Z796,Z796⟩,⟨Z1609,Z5325,Z1609,Z1609⟩,⟨Z2824,(R Z6360 u94 94),Z2824,Z2824⟩,⟨Z3616,(R Z7295 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4026 u8 8) u72 72),(R Z7477 u80 80),(R u65 Z34 65)⟩,⟨(R u21 Z1099 21),(R (R Z4831 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z2221 u99 99) u108 108),Z5491,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u52 (R u44 Z3069 44) 52),Z6742,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨Z343,Z4292,(R (R (R Z7704 u35 35) u94 94) u99 99),Z343⟩,⟨Z1231,Z4917,Z1231,Z1231⟩,⟨Z2414,(R Z5787 u36 36),Z2414,Z2414⟩,⟨Z3271,Z6922,Z3271,Z3271⟩⟩,⟨⟨Z668,(R Z4572 u36 36),Z668,Z668⟩,⟨(R (R Z1494 u85 85) u94 94),Z5131,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u52 Z2656 52),Z6080,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3443,Z7058,Z3443,Z3443⟩⟩,⟨⟨Z901,(R (R Z4749 u8 8) u72 72),Z901,Z901⟩,⟨(R (R Z1658 u80 80) u94 94),Z5370,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2861,(R (R Z6459 u35 35) u99 99),Z2861,Z2861⟩,⟨Z3727,(R (R Z7334 u35 35) u99 99),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4088,(R Z7519 u94 94),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1115,(R (R Z4852 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u37 Z2285 37),Z5540,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3143 121),(R Z6787 u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z496 74),Z4352,Z7761,(R u74 Z496 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4991,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2445,Z5851,Z2445,Z2445⟩,⟨Z3292,(R Z6945 u80 80),Z3292,Z3292⟩⟩,⟨⟨(R u74 Z702 74),Z4636,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1513,Z5165,Z1513,Z1513⟩,⟨(R u101 Z2734 101),(R (R Z6134 u35 35) u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3491,Z7092,Z3491,Z3491⟩⟩,⟨⟨Z930,(R (R Z4773 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1761 u102 102),Z5400,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2900,(R Z6526 u94 94),Z2900,Z2900⟩,⟨Z3811,Z7361,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4152 u36 36),Z7559,(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 Z1160 21),(R (R Z4872 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2345,Z5659,Z2345,Z2345⟩,⟨Z3195,Z6827,Z3195,Z3195⟩⟩,⟨⟨(R u27 Z531 27),Z4448,Z7835,(R u27 Z531 27)⟩,⟨(R u91 Z1382 91),Z5047,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2529 121),Z5960,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3308,Z6980,Z3308,Z3308⟩⟩,⟨⟨Z766,Z4676,Z766,Z766⟩,⟨(R u27 Z1560 27),Z5211,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2783,(R Z6311 u80 80),Z2783,Z2783⟩,⟨Z3564,Z7132,Z3564,Z3564⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4791 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5420,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 Z2941 121),(R (R Z6595 u35 35) u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3879,(R (R Z7400 u80 80) u94 94),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4000 u8 8) u72 72),(R Z7447 u80 80),(R u65 Z22 65)⟩,⟨(R Z1039 u116 116),(R (R Z4812 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u74 Z2150 74),(R Z5464 u36 36),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2981 121),Z6721,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4230,Z7676,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1206,(R (R Z4897 u8 8) u72 72),Z1206,Z1206⟩,⟨(R Z2381 u102 102),Z5750,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3258,Z6873,Z3258,Z3258⟩⟩,⟨⟨(R Z640 u5 5),Z4536,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1423 91),Z5095,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2593 u116 116),(R Z6044 u80 80),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3373,Z7025,Z3373,Z3373⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4733 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1622,Z5334,Z1622,Z1622⟩,⟨Z2836,Z6378,Z2836,Z2836⟩,⟨Z3633,(R Z7301 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4034 u8 8) u72 72),(R Z7486 u80 80),(R u1 Z39 1)⟩,⟨(R u21 Z1103 21),(R (R Z4836 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u44 Z2229 44),Z5497,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z3101 u108 108),Z6767,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z352 u103 103),Z4308,(R Z7724 u94 94),(R Z352 u103 103)⟩,⟨Z1238,Z4944,Z1238,Z1238⟩,⟨Z2427,Z5799,Z2427,Z2427⟩,⟨Z3276,Z6929,Z3276,Z3276⟩⟩,⟨⟨Z673,(R Z4584 u36 36),Z673,Z673⟩,⟨Z1501,Z5136,Z1501,Z1501⟩,⟨(R u52 Z2665 52),Z6094,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3449,(R Z7068 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z910,(R (R Z4757 u8 8) u72 72),Z910,Z910⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5376 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2868,Z6482,Z2868,Z2868⟩,⟨Z3745,Z7341,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4096,Z7526,(R u1 Z90 1)⟩,⟨Z1140,(R (R Z4857 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u101 Z2310 101),(R Z5548 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3155,Z6796,Z3155,Z3155⟩⟩,⟨⟨(R u74 Z500 74),Z4364,Z7768,(R u74 Z500 74)⟩,⟨Z1307,(R Z5014 u36 36),Z1307,Z1307⟩,⟨(R u44 Z2454 44),Z5855,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3296,(R (R Z6950 u35 35) u99 99),Z3296,Z3296⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4646,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1517,Z5177,Z1517,Z1517⟩,⟨Z2753,Z6158,Z2753,Z2753⟩,⟨Z3519,Z7112,Z3519,Z3519⟩⟩,⟨⟨Z934,(R (R Z4778 u8 8) u72 72),Z934,Z934⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z5404,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u57 Z2929 57),Z6550,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3817,(R (R Z7368 u35 35) u99 99),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z177,Z4160,(R (R (R Z7634 u35 35) u94 94) u99 99),Z177⟩,⟨Z1180,(R (R Z4878 u8 8) u72 72),Z1180,Z1180⟩,⟨(R Z2353 u38 38),Z5688,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3206 u94 94),(R Z6834 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u91 Z548 91),Z4468,Z7846,(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),Z5065,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u52 Z2553 52),(R Z5986 u94 94),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3312,(R Z6986 u94 94),Z3312,Z3312⟩⟩,⟨⟨(R Z772 u80 80),Z4692,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1580 91),Z5216,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2790,(R Z6326 u80 80),Z2790,Z2790⟩,⟨Z3574,(R (R Z7139 u35 35) u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u52 Z999 52),(R (R Z4795 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u104 Z2054 104),Z5427,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2945 121),Z6654,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3883,(R Z7406 u80 80),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3976 u8 8) u72 72),(R Z7428 u80 80),(R u1 Z6 1)⟩,⟨(R u52 Z1009 52),(R (R Z4800 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z2064,Z5441,Z2064,Z2064⟩,⟨(R u57 Z2952 57),Z6678,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z189 u72 72),Z4184,Z7647,(R Z189 u72 72)⟩,⟨Z1193,(R (R Z4886 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2359,(R Z5714 u36 36),Z2359,Z2359⟩,⟨Z3211,Z6843,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z558 91),Z4500,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),(R Z5078 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2574,Z6010,Z2574,Z2574⟩,⟨Z3322,Z6996,Z3322,Z3322⟩⟩,⟨⟨Z780,Z4710,Z780,Z780⟩,⟨(R u91 Z1591 91),Z5313,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2802 u102 102),(R Z6340 u80 80),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3598,Z7160,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R (R Z7455 u35 35) u80 80) u99 99),(R u65 Z27 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4821 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u74 Z2163 74),(R Z5470 u36 36),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6730,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4246,(R Z7694 u94 94),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1222 u8 8),(R (R Z4902 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2401,(R Z5774 u36 36),Z2401,Z2401⟩,⟨Z3264,Z6882,Z3264,Z3264⟩⟩,⟨⟨Z647,Z4546,Z647,Z647⟩,⟨(R u91 Z1428 91),Z5104,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6058 u94 94),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3382,Z7034,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1641,Z5359,Z1641,Z1641⟩,⟨Z2850,Z6394,Z2850,Z2850⟩,⟨Z3661,Z7308,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4044 u8 8) u72 72),Z7506,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1108,(R (R Z4844 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u44 Z2239 44),Z5507,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3112 57),Z6774,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4330 u36 36),(R (R Z7739 u35 35) u99 99),(R u65 Z450 65)⟩,⟨(R Z1250 u72 72),Z4949,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2434 u103 103),Z5839,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3281,(R (R Z6935 u80 80) u94 94),Z3281,Z3281⟩⟩,⟨⟨Z681,Z4608,Z681,Z681⟩,⟨Z1506,Z5146,Z1506,Z1506⟩,⟨(R u37 Z2703 37),Z6114,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3469,(R Z7076 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z918,(R (R Z4762 u8 8) u72 72),Z918,Z918⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5381 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2887,(R Z6494 u94 94),Z2887,Z2887⟩,⟨Z3752,(R Z7350 u94 94),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4114,(R (R Z7537 u35 35) u99 99),(R u65 Z125 65)⟩,⟨(R (R Z1146 u85 85) u94 94),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u101 Z2320 101),Z5580,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3175,Z6804,Z3175,Z3175⟩⟩,⟨⟨(R u74 Z507 74),Z4396,(R (R Z7788 u35 35) u99 99),(R u74 Z507 74)⟩,⟨(R u74 Z1353 74),Z5029,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5863,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3301,Z6958,Z3301,Z3301⟩⟩,⟨⟨Z733,Z4662,Z733,Z733⟩,⟨Z1524,Z5187,Z1524,Z1524⟩,⟨(R Z2774 u38 38),Z6240,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3539,(R Z7118 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4784 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1885 37),Z5410,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2934 121),(R (R Z6578 u35 35) u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3835,Z7387,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3984 u8 8) u72 72),(R (R Z7434 u80 80) u94 94),(R u1 Z11 1)⟩,⟨Z1026,(R (R Z4804 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u121 Z2102 121),Z5451,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2974 121),Z6706,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z193 u72 72),Z4202,(R (R Z7654 u35 35) u99 99),(R Z193 u72 72)⟩,⟨(R Z1197 u85 85),(R (R Z4890 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2368,Z5736,Z2368,Z2368⟩,⟨Z3236,(R (R Z6851 u35 35) u99 99),Z3236,Z3236⟩⟩,⟨⟨(R u44 Z585 44),(R Z4514 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1397 27),Z5084,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2586,Z6024,Z2586,Z2586⟩,⟨Z3351,(R (R Z7003 u35 35) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z787,Z4720,Z787,Z787⟩,⟨(R u91 Z1598 91),Z5321,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2806,(R Z6348 u80 80),Z2806,Z2806⟩,⟨Z3613,Z7170,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4020 u8 8) u72 72),(R (R (R Z7460 u35 35) u80 80) u99 99),(R u65 Z31 65)⟩,⟨(R u21 Z1096 21),(R (R Z4826 u8 8) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z2217 u99 99) u108 108),Z5481,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6737 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4272,(R (R (R Z7700 u35 35) u94 94) u99 99),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1227 u8 8),Z4910,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2409,(R Z5780 u36 36),Z2409,Z2409⟩,⟨Z3268,(R Z6917 u80 80),Z3268,Z3268⟩⟩,⟨⟨Z660,(R Z4556 u36 36),Z660,Z660⟩,⟨Z1447,Z5127,Z1447,Z1447⟩,⟨(R u52 Z2651 52),(R (R Z6066 u35 35) u99 99),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3388,Z7054,Z3388,Z3388⟩⟩,⟨⟨Z894,(R (R Z4746 u8 8) u72 72),Z894,Z894⟩,⟨(R (R Z1655 u80 80) u94 94),Z5365,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2857 u103 103),Z6456,(R Z2857 u103 103),(R Z2857 u103 103)⟩,⟨Z3668,Z7318,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4054,(R Z7512 u94 94),(R u65 Z67 65)⟩,⟨Z1112,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1112,Z1112⟩,⟨Z2276,Z5521,Z2276,Z2276⟩,⟨(R u121 Z3137 121),(R Z6781 u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4342,Z7757,(R u74 Z491 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4959,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2439,Z5847,Z2439,Z2439⟩,⟨Z3285,(R Z6941 u80 80),Z3285,Z3285⟩⟩,⟨⟨Z691,Z4622,Z691,Z691⟩,⟨Z1510,Z5159,Z1510,Z1510⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6124,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3475,(R Z7084 u94 94),Z3475,Z3475⟩⟩,⟨⟨Z926,(R (R Z4768 u8 8) u72 72),Z926,Z926⟩,⟨Z1754,Z5390,Z1754,Z1754⟩,⟨Z2894,(R Z6510 u94 94),Z2894,Z2894⟩,⟨Z3765,Z7357,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4144,Z7555,(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1152 21),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2332,Z5606,Z2332,Z2332⟩,⟨Z3181,Z6823,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z511 74),Z4414,(R (R Z7795 u35 35) u99 99),(R u74 Z511 74)⟩,⟨(R u91 Z1379 91),Z5041,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2519 121),Z5871,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3305,Z6976,Z3305,Z3305⟩⟩,⟨⟨Z761,Z4670,Z761,Z761⟩,⟨(R u27 Z1554 27),Z5191,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2779 u38 38),(R (R Z6308 u80 80) u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3550,(R Z7126 u94 94),Z3550,Z3550⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4788 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1901 101),Z5415,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2938 121),(R (R Z6590 u35 35) u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3868,Z7396,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3995 u8 8) u72 72),(R (R Z7441 u80 80) u94 94),(R u65 Z19 65)⟩,⟨Z1036,(R (R Z4809 u8 8) u72 72),Z1036,Z1036⟩,⟨Z2117,Z5461,Z2117,Z2117⟩,⟨(R u121 Z2978 121),Z6717,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z247,(R Z4214 u36 36),(R (R Z7659 u35 35) u99 99),Z247⟩,⟨Z1201,(R (R Z4894 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2377 u102 102),Z5747,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3247,Z6869,Z3247,Z3247⟩⟩,⟨⟨Z621,Z4526,Z621,Z621⟩,⟨(R u27 Z1404 27),Z5090,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2590 u116 116),Z6038,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3357,(R (R Z7008 u35 35) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R Z798 u8 8),Z4728,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1617,Z5326,Z1617,Z1617⟩,⟨Z2829,Z6362,Z2829,Z2829⟩,⟨Z3619,(R (R Z7296 u80 80) u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4028 u8 8) u72 72),(R Z7478 u80 80),Z35⟩,⟨(R u21 Z1100 21),(R (R Z4832 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u44 Z2224 44),Z5493,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u52 (R u44 Z3072 44) 52),Z6746,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4296,(R Z7718 u94 94),(R (R Z348 u72 72) u103 103)⟩,⟨Z1232,Z4918,Z1232,Z1232⟩,⟨Z2415,Z5789,Z2415,Z2415⟩,⟨Z3273,(R (R Z6923 u35 35) u99 99),Z3273,Z3273⟩⟩,⟨⟨Z669,(R Z4576 u36 36),Z669,Z669⟩,⟨(R (R Z1495 u85 85) u94 94),Z5132,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u52 Z2658 52),Z6082,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3445,(R (R Z7059 u35 35) u99 99),Z3445,Z3445⟩⟩,⟨⟨Z904,(R (R Z4751 u8 8) u72 72),Z904,Z904⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5372,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2863,(R (R Z6460 u35 35) u99 99),Z2863,Z2863⟩,⟨Z3729,Z7337,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4090,(R Z7520 u94 94),(R u65 Z71 65)⟩,⟨Z1133,(R (R Z4853 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u37 Z2291 37),(R Z5544 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3144 121),(R Z6790 u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4356,Z7762,(R u74 Z497 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4995,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2447 44),Z5852,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3293,Z6947,Z3293,Z3293⟩⟩,⟨⟨(R u74 Z704 74),Z4638,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1514,Z5171,Z1514,Z1514⟩,⟨(R u101 Z2738 101),(R (R Z6135 u35 35) u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3495,Z7093,Z3495,Z3495⟩⟩,⟨⟨Z931,(R (R (R Z4774 u8 8) u36 36) u72 72),Z931,Z931⟩,⟨Z1762,Z5401,Z1762,Z1762⟩,⟨(R u104 Z2901 104),(R (R Z6534 u35 35) u99 99),(R u104 Z2901 104),(R u104 Z2901 104)⟩,⟨Z3813,(R (R Z7364 u35 35) u99 99),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4154,Z7565,(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1162 21),(R (R Z4873 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2348,Z5661,Z2348,Z2348⟩,⟨Z3198,(R Z6829 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z541 91),Z4456,Z7840,(R u91 Z541 91)⟩,⟨(R u91 Z1383 91),Z5048,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2532 121),Z5974,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3309,Z6981,Z3309,Z3309⟩⟩,⟨⟨Z768,Z4680,Z768,Z768⟩,⟨(R u27 Z1564 27),(R Z5212 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2784,(R Z6312 u80 80),Z2784,Z2784⟩,⟨Z3566,Z7134,Z3566,Z3566⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z4792 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1972 37),(R Z5421 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2942 121),(R (R Z6596 u35 35) u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3880,(R Z7401 u80 80),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4002 u8 8) u72 72),(R Z7448 u80 80),(R u65 Z23 65)⟩,⟨(R Z1040 u116 116),(R (R Z4815 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u74 Z2152 74),(R Z5465 u36 36),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2982 121),(R (R Z6722 u35 35) u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4238,Z7679,(R (R Z272 u5 5) u38 38)⟩,⟨Z1208,(R (R Z4898 u8 8) u72 72),Z1208,Z1208⟩,⟨Z2382,(R Z5758 u36 36),Z2382,Z2382⟩,⟨Z3259,Z6875,Z3259,Z3259⟩⟩,⟨⟨(R Z642 u5 5),Z4538,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1424 91),Z5096,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2594,Z6046,Z2594,Z2594⟩,⟨Z3375,Z7026,Z3375,Z3375⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4734 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1626,Z5337,Z1626,Z1626⟩,⟨Z2837,Z6380,Z2837,Z2837⟩,⟨Z3635,(R Z7302 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4036 u8 8) u72 72),(R Z7487 u80 80),(R u1 Z41 1)⟩,⟨(R u21 Z1104 21),(R (R Z4838 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 Z2230 44),Z5498,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z6768 u94 94),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z406,Z4312,(R Z7730 u94 94),Z406⟩,⟨Z1240,Z4945,Z1240,Z1240⟩,⟨(R Z2429 u103 103),Z5809,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3277,Z6930,Z3277,Z3277⟩⟩,⟨⟨Z674,(R Z4588 u36 36),Z674,Z674⟩,⟨Z1502,Z5137,Z1502,Z1502⟩,⟨(R u52 (R Z2668 u36 36) 52),Z6096,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,⟨Z3451,(R Z7070 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z911,(R (R (R Z4758 u8 8) u36 36) u72 72),Z911,Z911⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5377 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2870 52),Z6484,(R u52 Z2870 52),(R u52 Z2870 52)⟩,⟨Z3746,Z7342,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4104,Z7528,(R u1 Z91 1)⟩,⟨(R (R Z1142 u85 85) u94 94),(R (R Z4858 u8 8) u72 72),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u101 Z2311 101),Z5568,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3158,(R (R Z6797 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z501 74),Z4368,(R (R Z7782 u35 35) u99 99),(R u74 Z501 74)⟩,⟨(R Z1328 u10 10),(R Z5018 u36 36),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u104 Z2463 104),Z5856,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3297,Z6953,Z3297,Z3297⟩⟩,⟨⟨Z724,Z4652,Z724,Z724⟩,⟨Z1518,Z5178,Z1518,Z1518⟩,⟨Z2755,Z6162,Z2755,Z2755⟩,⟨Z3521,Z7113,Z3521,Z3521⟩⟩,⟨⟨Z935,(R (R Z4780 u8 8) u72 72),Z935,Z935⟩,⟨(R u37 Z1879 37),Z5405,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2930 121),Z6558,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3818,(R (R Z7369 u35 35) u99 99),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z181,Z4170,(R Z7640 u94 94),Z181⟩,⟨Z1181,(R (R Z4879 u8 8) u72 72),Z1181,Z1181⟩,⟨(R Z2354 u38 38),Z5693,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3207 u94 94),(R Z6836 u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u91 Z550 91),Z4472,Z7848,(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),Z5066,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u52 Z2554 52),(R Z5988 u94 94),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3313,(R Z6989 u94 94),Z3313,Z3313⟩⟩,⟨⟨(R Z773 u80 80),Z4696,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1584 91),Z5221,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2792,(R Z6328 u80 80),Z2792,Z2792⟩,⟨Z3575,(R (R Z7140 u35 35) u99 99),Z3575,Z3575⟩⟩,⟨⟨Z1001,(R (R Z4796 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z5428,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨Z2946,Z6656,Z2946,Z2946⟩,⟨Z3886,(R Z7408 u80 80),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3978 u8 8) u72 72),(R Z7429 u80 80),(R u1 Z7 1)⟩,⟨Z1016,(R (R Z4801 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u57 Z2067 57),Z5443,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2953 57),Z6680,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z190 u72 72),Z4190,Z7649,(R Z190 u72 72)⟩,⟨Z1194,(R (R Z4887 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2361,(R Z5715 u36 36),Z2361,Z2361⟩,⟨Z3219,Z6845,Z3219,Z3219⟩⟩,⟨⟨Z565,Z4502,Z565,Z565⟩,⟨(R u91 Z1393 91),Z5079,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2577,Z6012,Z2577,Z2577⟩,⟨Z3326,Z6998,Z3326,Z3326⟩⟩,⟨⟨Z781,Z4712,Z781,Z781⟩,⟨(R u91 Z1592 91),Z5316,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2803 u102 102),(R Z6342 u80 80),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3602,Z7161,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R (R Z7456 u35 35) u80 80) u99 99),(R u65 Z28 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4822 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z2164 u108 108),Z5474,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6733 u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z300,Z4250,(R Z7695 u94 94),Z300⟩,⟨Z1223,(R (R Z4903 u8 8) u72 72),Z1223,Z1223⟩,⟨Z2404,(R Z5775 u36 36),Z2404,Z2404⟩,⟨Z3265,Z6883,Z3265,Z3265⟩⟩,⟨⟨Z648,Z4548,Z648,Z648⟩,⟨(R u91 Z1429 91),Z5115,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2646 u99 99),(R Z6060 u94 94),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3384,Z7035,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4742 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1650,Z5361,Z1650,Z1650⟩,⟨(R Z2853 u103 103),Z6398,(R Z2853 u103 103),(R Z2853 u103 103)⟩,⟨Z3663,(R Z7309 u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4046 u8 8) u72 72),Z7507,(R u65 Z64 65)⟩,⟨Z1109,(R (R Z4845 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u44 Z2242 44),Z5508,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3118 57),Z6776,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4332 u36 36),(R (R Z7740 u35 35) u99 99),(R u74 Z486 74)⟩,⟨(R Z1251 u72 72),Z4952,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2435,Z5840,Z2435,Z2435⟩,⟨Z3282,(R Z6936 u80 80),Z3282,Z3282⟩⟩,⟨⟨Z685,Z4610,Z685,Z685⟩,⟨Z1507,(R Z5149 u36 36),Z1507,Z1507⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6121,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3470,(R Z7079 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z921,(R (R Z4763 u8 8) u72 72),Z921,Z921⟩,⟨(R Z1737 u38 38),Z5382,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u104 Z2888 104),(R Z6496 u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3756,(R Z7351 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4122,(R (R Z7538 u35 35) u99 99),(R u65 Z126 65)⟩,⟨(R Z1147 u94 94),(R (R (R Z4864 u8 8) u36 36) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u101 Z2322 101),Z5584,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3177,Z6805,Z3177,Z3177⟩⟩,⟨⟨(R u74 Z508 74),Z4408,(R (R Z7789 u35 35) u99 99),(R u74 Z508 74)⟩,⟨(R Z1355 u94 94),Z5033,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u57 Z2490 57),Z5868,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3302,(R Z6971 u94 94),Z3302,Z3302⟩⟩,⟨⟨Z739,Z4664,Z739,Z739⟩,⟨Z1525,Z5188,Z1525,Z1525⟩,⟨(R Z2776 u38 38),Z6248,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3545,(R (R (R Z7119 u35 35) u94 94) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4785 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5411,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2935 121),(R (R Z6580 u35 35) u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3854,Z7389,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3988 u8 8) u72 72),(R (R (R (R Z7435 u35 35) u80 80) u94 94) u99 99),(R u1 Z15 1)⟩,⟨Z1027,(R (R Z4805 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u121 Z2106 121),Z5452,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),Z6710,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4206,(R (R Z7655 u35 35) u99 99),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1198 u85 85),(R (R Z4891 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2371,Z5737,Z2371,Z2371⟩,⟨Z3239,(R (R Z6853 u35 35) u99 99),Z3239,Z3239⟩⟩,⟨⟨(R u74 Z593 74),(R Z4516 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1399 27),Z5085,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2587,Z6026,Z2587,Z2587⟩,⟨Z3352,(R (R Z7004 u35 35) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z789,Z4722,Z789,Z789⟩,⟨Z1606,Z5322,Z1606,Z1606⟩,⟨Z2811,Z6354,Z2811,Z2811⟩,⟨Z3614,Z7171,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4022 u8 8) u72 72),(R Z7474 u80 80),(R u65 Z32 65)⟩,⟨(R u21 Z1097 21),(R (R Z4827 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R Z2219 u108 108),Z5484,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3052,Z6738,Z3052,Z3052⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4276 u36 36),(R (R (R Z7702 u35 35) u94 94) u99 99),(R (R Z324 u5 5) u8 8)⟩,⟨Z1228,Z4914,Z1228,Z1228⟩,⟨Z2411,(R Z5783 u36 36),Z2411,Z2411⟩,⟨Z3269,Z6920,Z3269,Z3269⟩⟩,⟨⟨Z665,(R Z4560 u36 36),Z665,Z665⟩,⟨(R u21 Z1455 21),Z5129,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u52 Z2652 52),(R (R Z6068 u35 35) u99 99),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3390,Z7056,Z3390,Z3390⟩⟩,⟨⟨Z896,(R (R Z4747 u8 8) u72 72),Z896,Z896⟩,⟨(R (R Z1656 u80 80) u94 94),Z5366,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2859,(R (R Z6457 u35 35) u99 99),Z2859,Z2859⟩,⟨Z3670,Z7319,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R (R (R Z7513 u35 35) u94 94) u99 99),(R u65 Z68 65)⟩,⟨Z1113,(R (R Z4850 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u37 Z2278 37),Z5530,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3138 121),(R (R Z6782 u80 80) u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z492 74),Z4344,Z7758,(R u74 Z492 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4962,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2441 44),Z5848,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3289,(R Z6943 u80 80),Z3289,Z3289⟩⟩,⟨⟨(R Z694 u10 10),Z4624,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1511,Z5160,Z1511,Z1511⟩,⟨(R u101 Z2729 101),(R Z6126 u94 94),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3488,(R (R Z7086 u35 35) u99 99),Z3488,Z3488⟩⟩,⟨⟨Z927,(R (R Z4769 u8 8) u72 72),Z927,Z927⟩,⟨(R Z1759 u102 102),Z5394,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u104 Z2895 104),(R Z6512 u94 94),(R u104 Z2895 104),(R u104 Z2895 104)⟩,⟨Z3799,Z7359,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4148,Z7556,(R (R Z164 u8 8) u36 36)⟩,⟨Z1154,(R (R Z4869 u8 8) u72 72),Z1154,Z1154⟩,⟨Z2341,Z5641,Z2341,Z2341⟩,⟨Z3187,Z6824,Z3187,Z3187⟩⟩,⟨⟨(R u27 Z518 27),Z4416,(R (R Z7796 u35 35) u99 99),(R u27 Z518 27)⟩,⟨(R u91 Z1380 91),Z5042,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2523 121),Z5954,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3306,Z6977,Z3306,Z3306⟩⟩,⟨⟨Z764,Z4671,Z764,Z764⟩,⟨(R u27 Z1558 27),Z5192,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2780,(R Z6309 u80 80),Z2780,Z2780⟩,⟨Z3551,(R (R Z7128 u35 35) u99 99),Z3551,Z3551⟩⟩,⟨⟨(R u91 Z977 91),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1902 101),Z5416,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2939 121),(R (R Z6593 u35 35) u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3874,Z7397,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3996 u8 8) u72 72),(R (R Z7442 u80 80) u94 94),(R u65 Z20 65)⟩,⟨(R Z1037 u116 116),(R (R Z4810 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u44 Z2128 44),Z5462,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2979 121),Z6719,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4222,Z7673,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1202,(R (R Z4895 u8 8) u72 72),Z1202,Z1202⟩,⟨(R Z2379 u102 102),Z5748,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3251,Z6871,Z3251,Z3251⟩⟩,⟨⟨Z628,Z4528,Z628,Z628⟩,⟨(R u91 Z1421 91),Z5091,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2591 u116 116),Z6040,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3359,Z7022,Z3359,Z3359⟩⟩,⟨⟨(R Z799 u8 8),Z4730,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1620,(R Z5330 u36 36),Z1620,Z1620⟩,⟨Z2830,(R (R Z6366 u35 35) u99 99),Z2830,Z2830⟩,⟨Z3620,(R Z7297 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4030 u8 8) u72 72),(R Z7480 u80 80),(R u1 Z36 1)⟩,⟨(R u21 Z1101 21),(R (R Z4834 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 Z2226 44),Z5494,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R (R Z3099 u108 108) u116 116),Z6747,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4300,(R Z7720 u94 94),(R (R Z349 u72 72) u103 103)⟩,⟨Z1234,Z4937,Z1234,Z1234⟩,⟨Z2418,Z5793,Z2418,Z2418⟩,⟨Z3274,Z6926,Z3274,Z3274⟩⟩,⟨⟨Z670,(R Z4578 u36 36),Z670,Z670⟩,⟨(R Z1496 u94 94),Z5134,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u52 Z2660 52),Z6084,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3446,Z7062,Z3446,Z3446⟩⟩,⟨⟨Z906,(R (R Z4752 u8 8) u72 72),Z906,Z906⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5373 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2864 52),Z6470,(R u52 Z2864 52),(R u52 Z2864 52)⟩,⟨Z3742,Z7338,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z88,Z4092,(R (R Z7522 u35 35) u99 99),Z88⟩,⟨Z1134,(R (R Z4855 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u101 Z2304 101),(R Z5545 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3149 121),Z6794,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4358,Z7766,(R u74 Z498 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5002 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2448 44),Z5853,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3294,(R Z6948 u94 94),Z3294,Z3294⟩⟩,⟨⟨Z706,Z4640,Z706,Z706⟩,⟨Z1515,Z5173,Z1515,Z1515⟩,⟨(R u101 Z2740 101),(R (R Z6136 u35 35) u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3496,Z7108,Z3496,Z3496⟩⟩,⟨⟨Z932,(R (R Z4776 u8 8) u72 72),Z932,Z932⟩,⟨(R Z1763 u102 102),Z5402,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u104 Z2905 104),(R (R Z6536 u35 35) u99 99),(R u104 Z2905 104),(R u104 Z2905 104)⟩,⟨Z3814,(R (R Z7365 u35 35) u99 99),Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z175,Z4156,Z7566,Z175⟩,⟨(R u21 Z1164 21),(R (R Z4874 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2350 u38 38),(R Z5664 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3201,(R (R (R Z6830 u35 35) u94 94) u99 99),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z544 91),Z4460,Z7841,(R u91 Z544 91)⟩,⟨(R u91 Z1384 91),Z5051,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2537,Z5976,Z2537,Z2537⟩,⟨Z3310,(R Z6982 u94 94),Z3310,Z3310⟩⟩,⟨⟨Z770,Z4684,Z770,Z770⟩,⟨(R u27 Z1565 27),Z5214,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2786,(R (R (R Z6314 u35 35) u80 80) u99 99),Z2786,Z2786⟩,⟨Z3570,Z7135,Z3570,Z3570⟩⟩,⟨⟨Z985,(R (R Z4793 u8 8) u72 72),Z985,Z985⟩,⟨(R u37 Z1973 37),Z5423,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2943 121),(R (R Z6598 u35 35) u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3881,(R (R (R Z7402 u35 35) u80 80) u99 99),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4004 u8 8) u72 72),(R Z7450 u80 80),(R u65 Z24 65)⟩,⟨(R Z1041 u116 116),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2160,(R Z5467 u36 36),Z2160,Z2160⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6725,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z294 u72 72),Z4240,Z7680,(R Z294 u72 72)⟩,⟨Z1210,(R (R Z4899 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2388,(R Z5761 u36 36),Z2388,Z2388⟩,⟨Z3260,Z6876,Z3260,Z3260⟩⟩,⟨⟨(R Z643 u5 5),Z4540,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1425 91),Z5097,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2641 u99 99) u116 116),Z6048,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3376,Z7028,Z3376,Z3376⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4735 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1627,Z5338,Z1627,Z1627⟩,⟨Z2839,Z6382,Z2839,Z2839⟩,⟨Z3637,(R Z7304 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4038 u8 8) u72 72),(R Z7488 u80 80),(R u1 Z42 1)⟩,⟨(R u21 Z1105 21),(R (R Z4840 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 Z2233 44),Z5503,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R (R Z3103 u108 108) u116 116),Z6769,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4323,(R (R Z7735 u35 35) u99 99),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1242,Z4946,Z1242,Z1242⟩,⟨(R Z2430 u103 103),Z5820,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3278,Z6931,Z3278,Z3278⟩⟩,⟨⟨Z675,Z4592,Z675,Z675⟩,⟨Z1503,Z5141,Z1503,Z1503⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6098,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,⟨Z3456,(R (R Z7071 u80 80) u94 94),Z3456,Z3456⟩⟩,⟨⟨Z913,(R (R Z4759 u8 8) u72 72),Z913,Z913⟩,⟨Z1712,(R Z5378 u36 36),Z1712,Z1712⟩,⟨(R u52 Z2872 52),Z6486,(R u52 Z2872 52),(R u52 Z2872 52)⟩,⟨Z3747,(R Z7343 u94 94),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4108,(R (R Z7533 u35 35) u99 99),(R u65 Z115 65)⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R (R Z4860 u8 8) u36 36) u72 72),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u101 Z2313 101),Z5572,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3172,Z6800,Z3172,Z3172⟩⟩,⟨⟨(R u74 Z502 74),Z4378,(R (R Z7784 u35 35) u99 99),(R u74 Z502 74)⟩,⟨Z1329,Z5021,Z1329,Z1329⟩,⟨Z2464,Z5857,Z2464,Z2464⟩,⟨Z3298,Z6954,Z3298,Z3298⟩⟩,⟨⟨Z726,Z4656,Z726,Z726⟩,⟨Z1519,Z5181,Z1519,Z1519⟩,⟨Z2764,Z6166,Z2764,Z2764⟩,⟨Z3522,Z7115,Z3522,Z3522⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4781 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),Z5407,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2931 121),Z6562,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3820,Z7383,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z182,Z4176,(R Z7642 u94 94),Z182⟩,⟨Z1182,(R (R Z4882 u8 8) u72 72),Z1182,Z1182⟩,⟨(R Z2355 u38 38),Z5696,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3208 u94 94),(R Z6837 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4476 u36 36),Z7852,(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),Z5072,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u52 Z2557 52),Z5990,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3314,(R Z6990 u94 94),Z3314,Z3314⟩⟩,⟨⟨(R Z774 u80 80),Z4700,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1585 91),Z5223,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2794,(R Z6330 u80 80),Z2794,Z2794⟩,⟨Z3578,(R (R Z7142 u35 35) u99 99),Z3578,Z3578⟩⟩,⟨⟨(R u52 Z1002 52),(R (R Z4797 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z5430,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2947 57),Z6664,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3887,(R Z7410 u80 80),Z3887,Z3887⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34996 ok34996)
