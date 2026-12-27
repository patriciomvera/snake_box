import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s40440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 8781650055176219508748) (lf 57349)) (node (lf 8412526040113556504708) (lf 1116999922857476160) (lf 1071977666184069212) (lf 8412526040113556504708)) (node (lf 12027664488512300269574) (lf 1080959579355201576) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407277777063) (lf 1062926485121556492) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10268778629) (lf 3195211) (lf 8781713106670514438158) (lf 10268778629)) (node (lf 130303739076749) (lf 1116978479696379932) (lf 130303739076749) (lf 130303739076749)) (node (lf 22549364817) (lf 900825490133614636) (lf 22549364817) (lf 22549364817)) (node (lf 139104396091627) (lf 13959299123) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268893331) (lf 3375485) (lf 8707755005684329529380) (lf 10268893331)) (node (lf 1466519) (lf 1026943870544150624) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 8412580087702768582708) (lf 14967070931) (lf 14967070931)) (node (lf 2056371) (lf 6936669400828223897608) (lf 2056371) (lf 2056371))) (node (node (lf 2080563215) (lf 878297596123529256) (lf 120959567364166) (lf 2080563215)) (node (lf 106115557187741) (lf 954873082634993692) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838175) (lf 1144039663100477540) (lf 8657838175) (lf 8657838175)) (node (lf 70926889361469) (lf 8559928838321111941132) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1597573) (lf 3211553) (lf 738668407033200654) (lf 1597573)) (node (lf 3825541157) (lf 131955624009812) (lf 3825541157) (lf 3825541157)) (node (lf 1044949476249747592) (lf 8265006128515753967656) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789404901) (lf 1044933529370951694) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1206980094170578948) (lf 3277149) (lf 8560136011600552755226) (lf 1206980094170578948)) (node (lf 61026049810447) (lf 109962438311976) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430134419) (lf 9150593961442522431532) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 16577839214) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 50031738724379) (lf 107213659242536) (lf 1071960072789655594) (lf 50031738724379)) (node (lf 12416622761) (lf 6420223628153316507676) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861148) (lf 1080969476167958586) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114357) (lf 9127149576) (lf 16712114357) (lf 16712114357))) (node (node (lf 8191210140077751713934) (lf 864785695783780396) (lf 14764998748) (lf 8191210140077751713934)) (node (lf 139100905971869) (lf 1080989265364287516) (lf 139100905971869) (lf 139100905971869)) (node (lf 123709958095056) (lf 9372081019704308629600) (lf 123709958095056) (lf 123709958095056)) (node (lf 1139548161054703804) (lf 7674584201973245181964) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 106501) (lf 3326251) (lf 1044913185855193102) (lf 106501)) (node (lf 1044936279962468488) (lf 1035953271707844708) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1925339) (lf 1080987067146305576) (lf 1925339) (lf 1925339)) (node (lf 136905372803273) (lf 846775147242684452) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11745222791) (lf 3457383) (lf 8117504225823265783834) (lf 11745222791)) (node (lf 167130062766124) (lf 864786796167823406) (lf 167130062766124) (lf 167130062766124)) (node (lf 6376054855) (lf 9150422825756193669166) (lf 6376054855) (lf 6376054855)) (node (lf 140203773485231) (lf 999913478498795600) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286173) (lf 138551552573564) (lf 999913472794427434) (lf 1286173)) (node (lf 138001528627387) (lf 1080958479038251036) (lf 138001528627387) (lf 138001528627387)) (node (lf 1826911) (lf 1080980471687053376) (lf 1826911) (lf 1826911)) (node (lf 2039929) (lf 120955406614536) (lf 2039929) (lf 2039929))) (node (node (lf 11208532131) (lf 878307492130979886) (lf 936857582734803014) (lf 11208532131)) (node (lf 12953575611) (lf 7084324430306089467934) (lf 12953575611) (lf 12953575611)) (node (lf 64328745951333) (lf 846775145363636232) (lf 64328745951333) (lf 64328745951333)) (node (lf 70927023841401) (lf 103363488743436) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 8707754993589701623822) (lf 11208302727)) (node (lf 33538124898341) (lf 1135043458626453624) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448519) (lf 8264925065921484406828) (lf 14027448519) (lf 14027448519)) (node (lf 7449960491) (lf 114361222430762) (lf 7449960491) (lf 7449960491))) (node (node (lf 679955) (lf 3342703) (lf 999889283538305060) (lf 679955)) (node (lf 134702591025317) (lf 109964048924736) (lf 134702591025317) (lf 134702591025317)) (node (lf 189122443133012) (lf 8265096203806836424750) (lf 189122443133012) (lf 189122443133012)) (node (lf 132507124957392) (lf 130853897240686) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 4093878285) (lf 131951865454620) (lf 114361826410556) (lf 4093878285)) (node (lf 68723570860077) (lf 9150395794262824747036) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862815) (lf 9372062987713613070400) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523833403) (lf 8191345235418162102280) (lf 8523833403) (lf 8523833403))) (node (node (lf 99517145063587) (lf 1144021519816441908) (lf 8707854109065387671632) (lf 99517145063587)) (node (lf 1056833) (lf 9150611968144450551838) (lf 1056833) (lf 1056833)) (node (lf 1099008067021611234) (lf 806234502648332300) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3318163) (lf 8560181039900245147660) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 3326223) (lf 8781713105571002810380) (lf 548869)) (node (lf 6912598055) (lf 1144021520621748288) (lf 6912598055) (lf 6912598055)) (node (lf 127008023044231) (lf 6862999535715749363752) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266394310) (lf 98415686975500) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13490135177) (lf 3211601) (lf 7674584209669826576410) (lf 13490135177)) (node (lf 129753983254668) (lf 810734804546256926) (lf 129753983254668) (lf 129753983254668)) (node (lf 132506252353737) (lf 9298023798844391161900) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104127639725) (lf 14764703795) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429642899) (lf 3539325) (lf 936838891037130788) (lf 14429642899)) (node (lf 1368215) (lf 1135030261601239136) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 9371810779537410097204) (lf 16846119067) (lf 16846119067)) (node (lf 9224480056518695862450) (lf 8117261021547782684680) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375858207) (lf 109964250382376) (lf 130855172161606) (lf 6375858207)) (node (lf 139100906021045) (lf 1117002669220626460) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838175) (lf 136355549610104) (lf 8657838175) (lf 8657838175)) (node (lf 114852675792889672658288700) (lf 84671790792716) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597575) (lf 3326241) (lf 7674584203072756809742) (lf 1597575)) (node (lf 7046897705) (lf 1026943873429831776) (lf 7046897705) (lf 7046897705)) (node (lf 647235) (lf 9371810772940340330536) (lf 647235) (lf 647235)) (node (lf 136905372803303) (lf 98416625795098) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10537246853) (lf 3211615) (lf 120956614574106) (lf 10537246853)) (node (lf 104465350049934) (lf 783720903363379244) (lf 104465350049934) (lf 104465350049934)) (node (lf 6241820755) (lf 1135039059036438572) (lf 6241820755) (lf 6241820755)) (node (lf 13503584176538449985582) (lf 1112503470458011718) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 85232590831888008332066826) (lf 102264783069242) (lf 14898937898) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 8264898035527627112476) (lf 12953526425) (lf 12953526425)) (node (lf 123709890977949) (lf 1135017069743407162) (lf 123709890977949) (lf 123709890977949)) (node (lf 16443547861) (lf 999873890375516168) (lf 16443547861) (lf 16443547861))) (node (node (lf 6510092317) (lf 1008900883859898412) (lf 14899216478) (lf 6510092317)) (node (lf 9298023808194401697948) (lf 9150620974244193681436) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101313232) (lf 1117024664419237990) (lf 15101313232) (lf 15101313232)) (node (lf 2089087) (lf 8781388846397831544844) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 8781496933888400261134) (lf 11074084997)) (node (lf 32438747488291) (lf 1135032463510175844) (lf 32438747488291) (lf 32438747488291)) (node (lf 1695823) (lf 1080989266169593896) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063176) (lf 936847139790258212) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9597722761) (lf 3457387) (lf 8191345245313766752282) (lf 9597722761)) (node (lf 483379) (lf 131953073520686) (lf 483379) (lf 483379)) (node (lf 122609976631447) (lf 8412580084404233699374) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372026984762366017710) (lf 114361222824016) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6241361947) (lf 878294296783290396) (lf 999920069864292394) (lf 6241361947)) (node (lf 9224227824150620029082) (lf 7084333436405832597532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 1080987068756918336) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905641238713) (lf 130851011411976) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351717) (lf 131954482987054) (lf 8781641079862801956934) (lf 1351717)) (node (lf 12819325103) (lf 7084360459103108497438) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418583777378) (lf 16577003528) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70927023808577) (lf 8781496932788888633356) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 8560226076996030562318) (lf 13355835527)) (node (lf 59927477723179) (lf 711654513232298012) (lf 59927477723179) (lf 59927477723179)) (node (lf 14966972615) (lf 9371729710346070769708) (lf 14966972615) (lf 14966972615)) (node (lf 15906726115) (lf 129754385449002) (lf 15906726115) (lf 15906726115))) (node (node (lf 14161240211) (lf 3473779) (lf 8117414159328276348964) (lf 14161240211)) (node (lf 1098981675520925874) (lf 116561655562324) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376104027) (lf 9298167915131978907694) (lf 6376104027) (lf 6376104027)) (node (lf 1007715) (lf 8559919828922833928200) (lf 1007715) (lf 1007715))) (node (node (lf 103914386186381) (lf 1135014318951071772) (lf 129754989428796) (lf 103914386186381)) (node (lf 68723839311925) (lf 8264979100320919928860) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 1135023667752697940) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980598971) (lf 8560289124092278980616) (lf 16980598971) (lf 16980598971))) (node (node (lf 99517413531813) (lf 131954483085370) (lf 8781650092559614853200) (lf 99517413531813)) (node (lf 12953567420) (lf 7084324435803647606824) (lf 12953567420) (lf 12953567420)) (node (lf 1099008066820260004) (lf 9395658764) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211529) (lf 8117504218126684389388) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548871) (lf 3277077) (lf 693632410759413774) (lf 548871)) (node (lf 11745419427) (lf 126457260564582) (lf 11745419427) (lf 11745419427)) (node (lf 8486466154191170060422) (lf 7084387486198430908456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 9529876494) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 3342673) (lf 936833390257455130) (lf 106507)) (node (lf 3154468903) (lf 963857191877132318) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670280) (lf 1035937877001551916) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 139104127590573) (lf 14899634270) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101165338640520) (lf 3441023) (lf 990882086565675044) (lf 101165338640520)) (node (lf 1515577) (lf 138554572472444) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 8486511179185817124916) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121131061) (lf 738665108498317320) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076303) (lf 1026927928699289640) (lf 127557308317776) (lf 122606218076303)) (node (lf 106115557138605) (lf 1080980469271134236) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010313297) (lf 1144052857240010876) (lf 70925010313297) (lf 70925010313297)) (node (lf 139105067180253) (lf 8191048000041778364428) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1335443) (lf 3309861) (lf 8781388847497343172622) (lf 1335443)) (node (lf 128104447402149) (lf 131956428505155) (lf 128104447402149) (lf 128104447402149)) (node (lf 876635) (lf 1035937876733116456) (lf 876635) (lf 876635)) (node (lf 136904835915945) (lf 1112497969947000858) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3514795) (lf 130852219371546) (lf 1171471)) (node (lf 1071961176664227982) (lf 954857689203769388) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14765695186) (lf 9372080991117006307372) (lf 14765695186) (lf 14765695186)) (node (lf 132507192090799) (lf 1044943977214443590) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 102815008792731) (lf 13423018123) (lf 1048618) (lf 102815008792731)) (node (lf 16711622809) (lf 9150341751067296202780) (lf 16711622809) (lf 16711622809)) (node (lf 123709890928797) (lf 9298167921729048674362) (lf 123709890928797) (lf 123709890928797)) (node (lf 991351) (lf 103363220307976) (lf 991351) (lf 991351))) (node (node (lf 1297089473536049180) (lf 131952938418187) (lf 130857722298476) (lf 1297089473536049180)) (node (lf 4362592315) (lf 9298275991627431346204) (lf 4362592315) (lf 4362592315)) (node (lf 15772475619) (lf 1144050660901109880) (lf 15772475619) (lf 15772475619)) (node (lf 115457138711704186634616894) (lf 891789696731267084) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1006706695) (lf 3375413) (lf 122055320911886) (lf 1006706695)) (node (lf 90068884532267570048622602) (lf 1135033563021803622) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465167) (lf 1117024660258488360) (lf 5436465167) (lf 5436465167)) (node (lf 9150666052579047833768) (lf 1071955128611618852) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9530605704) (lf 3309933) (lf 8781650062872800903194) (lf 9530605704)) (node (lf 1532083) (lf 864790094702706740) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951382) (lf 9371810776238875213870) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372022478413690945710) (lf 1062971569863491678) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537051025421) (lf 878304192388087836) (lf 1044957166320730154) (lf 33537051025421)) (node (lf 35738222026805) (lf 9150368772665060474908) (lf 35738222026805) (lf 35738222026805)) (node (lf 105784551419033653416149022) (lf 1080989267780206656) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1121531563521933496) (lf 8191246156226359771144) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 55528894308389) (lf 1144021519413788718) (lf 8781650087062056714310) (lf 55528894308389)) (node (lf 17114325167) (lf 1080969474288910366) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418583777316) (lf 1044933528968298504) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 70926889394241) (lf 122055186694156) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1122313) (lf 3309885) (lf 8191345238716696985614) (lf 1122313)) (node (lf 7315234853) (lf 810733705034629148) (lf 7315234853) (lf 7315234853)) (node (lf 14966972559) (lf 1080962878158569516) (lf 14966972559) (lf 14966972559)) (node (lf 1126030764565946594) (lf 12617932860) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1243022086335774724) (lf 3375481) (lf 122056797306916) (lf 1243022086335774724)) (node (lf 93696104730989123072213014) (lf 136352864862328) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376087635) (lf 1135039059170656302) (lf 6376087635) (lf 6376087635)) (node (lf 2007267) (lf 639585916695986184) (lf 2007267) (lf 2007267))) (node (node (lf 103364630364300) (lf 864777999202385950) (lf 8117459208518689669180) (lf 103364630364300)) (node (lf 33538661785629) (lf 7822284264148849655836) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161129118) (lf 1026943873765376096) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16846250171) (lf 8781713103371979554824) (lf 16846250171) (lf 16846250171))) (node (node (lf 125905424130181) (lf 963877535526600768) (lf 1071971069114302544) (lf 125905424130181)) (node (lf 581699) (lf 1080958479843557416) (lf 581699) (lf 581699)) (node (lf 61029942616135) (lf 891811141905858572) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326217) (lf 936825696897597452) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 8191048001141289992206) (lf 1106053)) (node (lf 15503515783) (lf 138551888011388) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147913) (lf 9371783751342576058408) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500754985) (lf 891790799531458574) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155211) (lf 3277145) (lf 1071941381091835930) (lf 1155211)) (node (lf 3154436111) (lf 774711505085366312) (lf 3154436111) (lf 3154436111)) (node (lf 14430150867) (lf 1144024268058640428) (lf 14430150867) (lf 14430150867)) (node (lf 1135037413930598572) (lf 15839158380) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 101165338640520) (lf 107215269134347) (lf 12616957994) (lf 101165338640520)) (node (lf 4362543145) (lf 7084261378811794538524) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 9150611980239078457396) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852564533) (lf 8117306057544056471560) (lf 7852564533) (lf 7852564533))) (node (node (lf 999886538786652302) (lf 1135014319756378152) (lf 122060555403356) (lf 999886538786652302)) (node (lf 139101174472877) (lf 9150593952646429409308) (lf 139101174472877) (lf 139101174472877)) (node (lf 794705) (lf 1135039062526099552) (lf 794705) (lf 794705)) (node (lf 139104664527037) (lf 693631317019148300) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1089541) (lf 3162411) (lf 891790796242894862) (lf 1089541)) (node (lf 128105521160329) (lf 1135030260728823904) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925327) (lf 1144024267790204968) (lf 1925327) (lf 1925327)) (node (lf 132506789388457) (lf 1062947928685772826) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961593105863866925062) (lf 3539301) (lf 8191246166121964421146) (lf 9961593105863866925062)) (node (lf 4362444841) (lf 1116987275789402156) (lf 4362444841) (lf 4362444841)) (node (lf 16376365269) (lf 1080962878292787246) (lf 16376365269) (lf 16376365269)) (node (lf 140203907735727) (lf 108863664685126) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8043492070650799079562) (lf 126456924668006) (lf 1044943972181000234) (lf 8043492070650799079562)) (node (lf 94905178124558541550665770) (lf 7084324429206577840156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008927827197329564) (lf 1117002671636545600) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2040055) (lf 8560136001704948105224) (lf 2040055) (lf 2040055))) (node (node (lf 2885984291) (lf 1135014320024813612) (lf 8191291226307494019142) (lf 2885984291)) (node (lf 4228341791) (lf 8264898036627138740254) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 806222407751811080) (lf 1876069) (lf 1876069)) (node (lf 1148555360443678942) (lf 1044912086343565324) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 9530507278) (lf 2617368583)) (node (lf 3020251173) (lf 138554572365948) (lf 3020251173) (lf 3020251173)) (node (lf 7449862223) (lf 9372062974519473537064) (lf 7449862223) (lf 7449862223)) (node (lf 7315742819) (lf 1466410) (lf 7315742819) (lf 7315742819))) (node (node (lf 13959790728) (lf 3244399) (lf 11006197796) (lf 13959790728)) (node (lf 4094074917) (lf 1008908581313708090) (lf 4094074917) (lf 4094074917)) (node (lf 6510272597) (lf 131954818531374) (lf 6510272597) (lf 6510272597)) (node (lf 132507057856721) (lf 127555362357352) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 761885) (lf 954848892238331932) (lf 127551939608618) (lf 761885)) (node (lf 33539064504365) (lf 900818891990007836) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862875) (lf 1117024661869101120) (lf 140202833862875) (lf 140202833862875)) (node (lf 8389615723) (lf 8117504215927661133832) (lf 8389615723) (lf 8389615723))) (node (node (lf 88255274414894044227608610) (lf 1026927929504596020) (lf 1062958372301406278) (lf 88255274414894044227608610)) (node (lf 532541) (lf 131954818400286) (lf 532541) (lf 532541)) (node (lf 134706081112293) (lf 98415418540040) (lf 134706081112293) (lf 134706081112293)) (node (lf 14167680481138641207360) (lf 9396289548) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1188972292462395396) (lf 3227975) (lf 8781650056275731136526) (lf 1188972292462395396)) (node (lf 59926403915789) (lf 954848893110747164) (lf 59926403915789) (lf 59926403915789)) (node (lf 184724396580942) (lf 900822191598682156) (lf 184724396580942) (lf 184724396580942)) (node (lf 1639378441399517284) (lf 1071960077420576828) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10182981059645553131524) (lf 3473785) (lf 11006902308) (lf 10182981059645553131524)) (node (lf 1515671) (lf 131955623657556) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 8264979113515059462196) (lf 14967087323) (lf 14967087323)) (node (lf 2023635) (lf 8117206978352254140424) (lf 2023635) (lf 2023635))) (node (node (lf 120958896808076) (lf 131954482855966) (lf 891816088902877244) (lf 120958896808076)) (node (lf 95509714830349899919622172) (lf 1080969474154692636) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690051153) (lf 1144037464077221984) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889607277) (lf 7305550241306580729868) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6641602578041397330052) (lf 1035935129564659776) (lf 8707908158857985982556) (lf 6641602578041397330052)) (node (lf 1859779) (lf 7084333443002902364200) (lf 1859779) (lf 1859779)) (node (lf 108203214755541699262988326) (lf 999897532962947084) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260685) (lf 8781641047976964751372) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 999876091680899084) (lf 90117)) (node (lf 8412526040113757855876) (lf 1135012668542779456) (lf 8781713150650979549278) (lf 8412526040113757855876)) (node (lf 12027736546106338197510) (lf 9150368779262130241576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608413863) (lf 1062947927746248716) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11342520453) (lf 3293515) (lf 1062927585975828494) (lf 11342520453)) (node (lf 130304812884109) (lf 756691609017712670) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448521) (lf 8265006130714777223212) (lf 14027448521) (lf 14027448521)) (node (lf 132507057873069) (lf 13960110160) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671562903) (lf 3391869) (lf 891802894763343908) (lf 10671562903)) (node (lf 1564839) (lf 1035951069798908000) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 1080969475765305396) (lf 16846151899) (lf 16846151899)) (node (lf 1859795) (lf 84671522357256) (lf 1859795) (lf 1859795))) (node (node (lf 6375596055) (lf 878300894658461736) (lf 122059079008326) (lf 6375596055)) (node (lf 139101174472891) (lf 1008916278163537948) (lf 139101174472891) (lf 139101174472891)) (node (lf 794719) (lf 131956832010342) (lf 794719) (lf 794719)) (node (lf 68727329366109) (lf 8707502790911056789516) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1138823) (lf 3244321) (lf 6936714440123032567822) (lf 1138823)) (node (lf 2751766537) (lf 1117009268907638868) (lf 2751766537) (lf 2751766537)) (node (lf 127556839325832) (lf 1080969474959999016) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835916005) (lf 1062947927880466446) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1206988890263601156) (lf 3293533) (lf 8781496940485470027802) (lf 1206988890263601156)) (node (lf 91277957943849737030778894) (lf 1008898685709058088) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569875) (lf 9298167914032467279916) (lf 14698569875) (lf 14698569875)) (node (lf 13503584176538450182222) (lf 1466496) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 32437673615379) (lf 107213927677996) (lf 13288128554) (lf 32437673615379)) (node (lf 12416622745) (lf 6862945485923151052828) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441811996) (lf 9150449853951027707962) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980549861) (lf 891787497708011528) (lf 16980549861) (lf 16980549861))) (node (node (lf 4362330141) (lf 878307491996762156) (lf 127558247841886) (lf 4362330141)) (node (lf 139100905906333) (lf 9150611967044938924060) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709958095056) (lf 1080990369707769956) (lf 123709958095056) (lf 123709958095056)) (node (lf 1139548161054572732) (lf 8117306059743079727116) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483134469) (lf 3440943) (lf 1062927584633110542) (lf 2483134469)) (node (lf 1044936279962452104) (lf 131956696973379) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1794187) (lf 9150593959243499175976) (lf 1794187) (lf 1794187)) (node (lf 136905372803241) (lf 12013830180) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745353871) (lf 3539303) (lf 8191291202118238208026) (lf 11745353871)) (node (lf 167130062766120) (lf 109962840965166) (lf 167130062766120) (lf 167130062766120)) (node (lf 52232641470535) (lf 9297996778346138517550) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203773452463) (lf 1112511167710609488) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 237595) (lf 139651064201342) (lf 1044949469739221034) (lf 237595)) (node (lf 138001394393243) (lf 9150359765465805717532) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701911) (lf 9298122889031309770816) (lf 69825498701911) (lf 69825498701911)) (node (lf 8121131113) (lf 122054918258696) (lf 8121131113) (lf 8121131113))) (node (node (lf 15235063971) (lf 109962840858670) (lf 8191345269503022563398) (lf 15235063971)) (node (lf 12953575599) (lf 8264916051025648255006) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 9127223304) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841377) (lf 7305757406889440149516) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 891790800135438350) (lf 13355786375)) (node (lf 24741897609229) (lf 1144050654123114616) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 8486285994806401679404) (lf 14966989007) (lf 14966989007)) (node (lf 8255266859) (lf 120958292295722) (lf 8255266859) (lf 8255266859))) (node (node (lf 1812127763) (lf 3482023) (lf 1062939679261016100) (lf 1812127763)) (node (lf 134702859460773) (lf 954868684320047168) (lf 134702859460773) (lf 134702859460773)) (node (lf 189124053827670) (lf 1080980470479093806) (lf 189124053827670) (lf 189124053827670)) (node (lf 132506990739664) (lf 76974940848136) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 6241361933) (lf 131954482839580) (lf 120958896275516) (lf 6241361933)) (node (lf 68723570860061) (lf 9297969746852769595420) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612375) (lf 9372081002112122585152) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114833147) (lf 8560280116893024223240) (lf 17114833147) (lf 17114833147))) (node (node (lf 125905424130211) (lf 878307492936286266) (lf 8781641085360360095824) (lf 125905424130211)) (node (lf 106115624304824) (lf 9150620975343705309214) (lf 106115624304824) (lf 106115624304824)) (node (lf 9003074085041039229092) (lf 98415686270988) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3547567) (lf 8707754992490189996044) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 90119) (lf 3178773) (lf 1062926486464200716) (lf 90119)) (node (lf 11342766243) (lf 117661167542358) (lf 11342766243) (lf 11342766243)) (node (lf 8486466157489772093634) (lf 7084360464600666636328) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870068535266394278) (lf 806234502782550030) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13490266249) (lf 3244369) (lf 8117306067439661121562) (lf 13490266249)) (node (lf 129754989961356) (lf 864778000074801182) (lf 129754989961356) (lf 129754989961356)) (node (lf 15101206729) (lf 9371810775139363586092) (lf 15101206729) (lf 15101206729)) (node (lf 139104396091621) (lf 14765416540) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429708439) (lf 3359103) (lf 8191345250811324891172) (lf 14429708439)) (node (lf 2023591) (lf 1144037460855996512) (lf 2023591) (lf 2023591)) (node (lf 9224371956933029675162) (lf 1008916279774150708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007157) (lf 8191047997842755108872) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915343) (lf 954870334661230632) (lf 13288603718) (lf 52228882915343)) (node (lf 103916399599773) (lf 1135017067730141212) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510321745) (lf 138554572865660) (lf 6510321745) (lf 6510321745)) (node (lf 114852675792889672121417788) (lf 7305604284502109274124) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1204363) (lf 3195173) (lf 8117306060842591354894) (lf 1204363)) (node (lf 7046766601) (lf 1035951072684589152) (lf 7046766601) (lf 7046766601)) (node (lf 745551) (lf 954873083440300072) (lf 745551) (lf 745551)) (node (lf 132506789404873) (lf 12013748250) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11610988677) (lf 3244383) (lf 122056126218266) (lf 11610988677)) (node (lf 130854635823270) (lf 810742501127651372) (lf 130854635823270) (lf 130854635823270)) (node (lf 696403) (lf 1144046258291195948) (lf 696403) (lf 696403)) (node (lf 13503584176538181550126) (lf 990900781685899334) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 85232590957989897477251082) (lf 107214867202106) (lf 15570108458) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 8412471988117571960860) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766869) (lf 1144024268998164538) (lf 139103053766869) (lf 139103053766869)) (node (lf 16443547829) (lf 1044909887320309768) (lf 16443547829) (lf 16443547829))) (node (node (lf 158333969612828) (lf 1008913530458210348) (lf 129757942218856) (lf 158333969612828)) (node (lf 9298023808194401632412) (lf 1117024659453181980) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101296848) (lf 1135039062928752742) (lf 15101296848) (lf 15101296848)) (node (lf 70927023726687) (lf 738667313292935180) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11074117765) (lf 3260721) (lf 108861181181966) (lf 11074117765)) (node (lf 58827831894059) (lf 1144039662764933220) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 9150611973642008690728) (lf 5436465223) (lf 5436465223)) (node (lf 9150666052579048063144) (lf 990890335318802468) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14026924173) (lf 3178861) (lf 8560280126788628873242) (lf 14026924173)) (node (lf 417827) (lf 1116988375301029934) (lf 417827) (lf 417827)) (node (lf 118211661586583) (lf 8486367060699206123566) (lf 118211661586583) (lf 118211661586583)) (node (lf 8855513644349823500462) (lf 1044956071842349148) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1946378253) (lf 878296495806578716) (lf 1044956066809085994) (lf 1946378253)) (node (lf 1126003273486450842) (lf 7822203199355556839452) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364451359) (lf 9150593972437638709312) (lf 69825364451359) (lf 69825364451359)) (node (lf 136905708437736) (lf 9127854088) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 29140078338083) (lf 1116999921649516590) (lf 990900778263347270) (lf 29140078338083)) (node (lf 12819325087) (lf 7084387480700872769566) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280612) (lf 936847137911209992) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023611969) (lf 108861046964236) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355901063) (lf 3178813) (lf 8707800029585975410702) (lf 13355901063)) (node (lf 59926403964941) (lf 756690509506084892) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714439) (lf 6862999537914772619308) (lf 16040714439) (lf 16040714439)) (node (lf 16846266603) (lf 130853897093162) (lf 16846266603) (lf 16846266603))) (node (node (lf 945853788618670227) (lf 3506547) (lf 108862657576996) (lf 945853788618670227)) (node (lf 1098979476296319140) (lf 117661167190102) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869907) (lf 9371954891426951331886) (lf 6241869907) (lf 6241869907)) (node (lf 111830139851395718072385586) (lf 8707493781512778776584) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506572230797) (lf 1144021518205829148) (lf 130854501072956) (lf 121506572230797)) (node (lf 35738221912093) (lf 8486340029205837201436) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699514015) (lf 1144030867007455316) (lf 140202699514015) (lf 140202699514015)) (node (lf 17114816747) (lf 8707863076682223829000) (lf 17114816747) (lf 17114816747))) (node (node (lf 95119098552453) (lf 109964048818240) (lf 999913475076243536) (lf 95119098552453)) (node (lf 12953567416) (lf 900814494748737576) (lf 12953567416) (lf 12953567416)) (node (lf 1099008067021611172) (lf 12013633548) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3227913) (lf 8191291194421656813580) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286739) (lf 3326229) (lf 6936669404126758780942) (lf 286739)) (node (lf 15503515811) (lf 16107765899) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 900822191330246696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 12013649934) (lf 1908841) (lf 1908841))) (node (node (lf 122891) (lf 3195219) (lf 990876586591207450) (lf 122891)) (node (lf 4228243499) (lf 1008893188150919198) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 131954818514988) (lf 6107603027) (lf 6107603027)) (node (lf 1135039063399416036) (lf 16577708126) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268885128) (lf 3539327) (lf 8707863092075386617892) (lf 10268885128)) (node (lf 4362543157) (lf 1135043455740772472) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057749) (lf 1080987067951611956) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566565) (lf 6936714436824497684488) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218043535) (lf 1035935127954047016) (lf 129756331606096) (lf 122606218043535)) (node (lf 106115557138589) (lf 9298113862040845713436) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510321745) (lf 1080989269927690336) (lf 6510321745) (lf 6510321745)) (node (lf 139105067180221) (lf 8559982881516640485388) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597587) (lf 3326245) (lf 738668412804562958) (lf 1597587)) (node (lf 101716168319113) (lf 131956429316192) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175328519692063621130) (lf 131954818482216) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 128108608430249) (lf 936847139119169562) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43433863667727) (lf 3375461) (lf 10335813658) (lf 43433863667727)) (node (lf 3154485289) (lf 963864888458526764) (lf 3154485289) (lf 3154485289)) (node (lf 134155184283858) (lf 6862999539014284247086) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203907735783) (lf 1062958375723958342) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 120407194837147) (lf 13423370392) (lf 936857579513495594) (lf 120407194837147)) (node (lf 9150449853405299277976) (lf 9297915703657241051164) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218653) (lf 963880284305670208) (lf 139103322218653) (lf 139103322218653)) (node (lf 1040503) (lf 7305757404690416893960) (lf 1040503) (lf 1040503))) (node (node (lf 158336117375006) (lf 131952938606636) (lf 15838740588) (lf 158336117375006)) (node (lf 4362592287) (lf 9372062967922403770396) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 1144052859924365436) (lf 15504007331) (lf 15504007331)) (node (lf 140204578824415) (lf 936825693676060684) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 127552879132686) (lf 1543577607)) (node (lf 90068884532266470469812234) (lf 1144040762276560998) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6375989319) (lf 1135039058768003112) (lf 6375989319) (lf 6375989319)) (node (lf 9150666052578913616040) (lf 98417297588260) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 114358739894408) (lf 3342701) (lf 1044919784536080410) (lf 114358739894408)) (node (lf 1466531) (lf 963869286505037876) (lf 1466531) (lf 1466531)) (node (lf 1108003719927611542) (lf 1008916279371497518) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 132507192107241) (lf 1071978769118249054) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 51131384569883) (lf 864776899690758172) (lf 1062971565098647594) (lf 51131384569883)) (node (lf 35738222026797) (lf 9297942725255005323292) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424664121374) (lf 1080990367291850816) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 136905708339384) (lf 8560181037701221892104) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 55528088969221) (lf 878304193998700596) (lf 999907977518104646) (lf 55528088969221)) (node (lf 17114325151) (lf 9150449838557864919070) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132963) (lf 1112516660436992008) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926620958785) (lf 127552744914956) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1188972292462395396) (lf 3350935) (lf 8560280120191559106574) (lf 1188972292462395396)) (node (lf 4094009357) (lf 837755302798901276) (lf 4094009357) (lf 4094009357)) (node (lf 16040714383) (lf 9150395803058917769260) (lf 16040714383) (lf 16040714383)) (node (lf 1941613) (lf 12617441340) (lf 1941613) (lf 1941613))) (node (node (lf 1243039678521819140) (lf 3408249) (lf 127554355527716) (lf 1243039678521819140)) (node (lf 1515699) (lf 139651399745662) (lf 1515699) (lf 1515699)) (node (lf 8255168603) (lf 9298276001523035996206) (lf 8255168603) (lf 8255168603)) (node (lf 2007251) (lf 78074452492296) (lf 2007251) (lf 2007251))) (node (node (lf 120956816408716) (lf 878307491057238046) (lf 8191246184813662093372) (lf 120956816408716)) (node (lf 68723570810925) (lf 7896071240443822080028) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371950412022486253726) (lf 131956429357152) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16846119099) (lf 5682236762817187397644) (lf 16846119099) (lf 16846119099))) (node (node (lf 125906229502117) (lf 1008911878976176192) (lf 8560289170271767347292) (lf 125906229502117)) (node (lf 680003) (lf 9150359772062875484200) (lf 680003) (lf 680003)) (node (lf 61029808136231) (lf 1112497969007476748) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178765) (lf 8191345237617185357836) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3277083) (lf 8559982882616152113166) (lf 1138821)) (node (lf 8486285992611741450374) (lf 138551888470140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035209) (lf 900825489865179176) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500738601) (lf 1112497969141694478) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1171595) (lf 3490139) (lf 103364428267546) (lf 1171595)) (node (lf 4228243471) (lf 783718704340123688) (lf 4228243471) (lf 4228243471)) (node (lf 14698586323) (lf 8412724198492798189612) (lf 14698586323) (lf 14698586323)) (node (lf 1135039063399366828) (lf 15972810803) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 12349284488) (lf 85772108652572) (lf 891816085010481194) (lf 12349284488)) (node (lf 8120705081) (lf 7822131141761518780444) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861204) (lf 9371972909123995729972) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980582645) (lf 8707601867903835865096) (lf 16980582645) (lf 16980582645))) (node (node (lf 999903581552459926) (lf 1144021519011135528) (lf 127558113624156) (lf 999903581552459926)) (node (lf 139101174472861) (lf 9298167905236374257692) (lf 139101174472861) (lf 139101174472861)) (node (lf 1056865) (lf 1144046261780856928) (lf 1056865) (lf 1056865)) (node (lf 139104664395965) (lf 738667307521572876) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 872488965) (lf 3195179) (lf 936826793187688462) (lf 872488965)) (node (lf 828755251310133384) (lf 1135030264486920288) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695883) (lf 1080980470076440616) (lf 1695883) (lf 1695883)) (node (lf 136904835899593) (lf 1071955127940530202) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961593105864873598986) (lf 3359079) (lf 8560181047596826542106) (lf 9961593105864873598986)) (node (lf 1369129474180087848) (lf 1135001674298916908) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1761367) (lf 9150395804158429397038) (lf 1761367) (lf 1761367)) (node (lf 132507191861423) (lf 135802974634054) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 8043618172539944263818) (lf 16107372611) (lf 1062958370958917674) (lf 8043618172539944263818)) (node (lf 94905178124558541550665754) (lf 900814493943431196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 1135017070146060352) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2089207) (lf 8781496930589865377800) (lf 2089207) (lf 2089207))) (node (node (lf 6644080675) (lf 1144021519279570988) (lf 8560226107782356140102) (lf 6644080675)) (node (lf 8523341883) (lf 1080956280149180446) (lf 8523341883) (lf 8523341883)) (node (lf 59930430972003) (lf 806229004821676040) (lf 59930430972003) (lf 59930430972003)) (node (lf 1148555360443678910) (lf 1062926485121482764) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 7674737325460087685134) (lf 4764852231)) (node (lf 4094009387) (lf 138554572824700) (lf 4094009387) (lf 4094009387)) (node (lf 6375989263) (lf 9372080988917983051816) (lf 6375989263) (lf 6375989263)) (node (lf 8255283307) (lf 2023466) (lf 8255283307) (lf 8255283307))) (node (node (lf 1204243) (lf 3260783) (lf 891802890870800420) (lf 1204243)) (node (lf 7852171301) (lf 1035930179077980218) (lf 7852171301) (lf 7852171301)) (node (lf 8120885333) (lf 1117002670428586030) (lf 8120885333) (lf 8120885333)) (node (lf 132507124990184) (lf 1071986465699643500) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 4093878285) (lf 1008892087766876188) (lf 1071986461069115434) (lf 4093878285)) (node (lf 33539064504349) (lf 7896017197248293535772) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862871) (lf 1135039060378615872) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389615707) (lf 8191291192222633558024) (lf 8389615707) (lf 8389615707))) (node (node (lf 88255274378863047984037892) (lf 131954483036212) (lf 1071965571556163654) (lf 88255274378863047984037892)) (node (lf 8657575997) (lf 1144024267119116318) (lf 8657575997) (lf 8657575997)) (node (lf 130307766132901) (lf 806222408020246540) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162371) (lf 7674737324360576057356) (lf 3162371) (lf 3162371)))) (node (node (node (lf 145138219294724) (lf 3293511) (lf 999877191192526862) (lf 145138219294724)) (node (lf 59927477723149) (lf 963856092365504540) (lf 59927477723149) (lf 59927477723149)) (node (lf 22549241934) (lf 8264979109117012951084) (lf 22549241934) (lf 22549241934)) (node (lf 1639370194860933164) (lf 13288128563) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1243039680132513796) (lf 3539321) (lf 7674737337554715590692) (lf 1243039680132513796)) (node (lf 2023609) (lf 1117009266021957716) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 9297996781644673400884) (lf 14832853203) (lf 14832853203)) (node (lf 2023603) (lf 8559928836122088685576) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 774711497837576203) (lf 8560280145480326545468) (lf 1302559)) (node (lf 95509714830349899516968988) (lf 9150449837458353291292) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329693) (lf 1035953272043389028) (lf 70925010329693) (lf 70925010329693)) (node (lf 68727732019293) (lf 7674485122781442850828) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8412526040113757855906) (lf 131954281373760) (lf 8781695135152958406748) (lf 8412526040113757855906)) (node (lf 1630279) (lf 8264925063722461151272) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 1112511163147206668) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293453) (lf 990868892426141708) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3260687) (lf 8707908114877520871436) (lf 155653)) (node (lf 3154452519) (lf 1135014321366990912) (lf 1071978765695696990) (lf 3154452519)) (node (lf 127008023060679) (lf 9297942731852075089960) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526599) (lf 1062926485860220940) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 13490004101) (lf 3440975) (lf 90170288537626) (lf 13490004101)) (node (lf 103365704188044) (lf 774706007527227422) (lf 103365704188044) (lf 103365704188044)) (node (lf 132506252353743) (lf 1080969475228434476) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104127639781) (lf 13959618640) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893319) (lf 3416479) (lf 8117504231320823922724) (lf 10268893319)) (node (lf 1564823) (lf 131956428963936) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 9150449850652492824628) (lf 14967070875) (lf 14967070875)) (node (lf 1859763) (lf 7305604282303086018568) (lf 1859763) (lf 1859763))) (node (node (lf 4228112399) (lf 878304193193394216) (lf 127556637229126) (lf 4228112399)) (node (lf 103916399665325) (lf 1026930676673052700) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329681) (lf 1117019164847833190) (lf 70925010329681) (lf 70925010329681)) (node (lf 68726792364093) (lf 693631311247785996) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1204359) (lf 3277089) (lf 90169483231246) (lf 1204359)) (node (lf 7046766629) (lf 1135023667417153620) (lf 7046766629) (lf 7046766629)) (node (lf 1044949476249747592) (lf 9150449844055423057960) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108608659657) (lf 1071955127135223822) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1206988891270258698) (lf 3342685) (lf 108861986488346) (lf 1206988891270258698)) (node (lf 131403384938639) (lf 1026913084218572840) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 9371954890327439704108) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503584176538450182190) (lf 2023552) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 50031738740763) (lf 107214061895726) (lf 13959299114) (lf 50031738740763)) (node (lf 16711622837) (lf 7084306414808068325404) (lf 16711622837) (lf 16711622837)) (node (lf 123709890978005) (lf 9298023806540972556346) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549845) (lf 936823494652805128) (lf 16980549845) (lf 16980549845))) (node (node (lf 6509813789) (lf 109962706640940) (lf 129757271130206) (lf 6509813789)) (node (lf 7084401006900703232156) (lf 9298185919634883772444) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101313244) (lf 1117024664285020260) (lf 15101313244) (lf 15101313244)) (node (lf 1139548160517701820) (lf 8191093036038052151308) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 303109) (lf 3178801) (lf 103363622961166) (lf 303109)) (node (lf 32438747504683) (lf 131956697751652) (lf 32438747504683) (lf 32438747504683)) (node (lf 1925259) (lf 9298167911833444024360) (lf 1925259) (lf 1925259)) (node (lf 132506789159081) (lf 16577232932) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13892837519) (lf 3228009) (lf 8707800036183045177370) (lf 13892837519)) (node (lf 167130062749736) (lf 954858788715397166) (lf 167130062749736) (lf 167130062749736)) (node (lf 103367511432038389123694614) (lf 900825490267832366) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140203773255855) (lf 1044949474772582480) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1946378253) (lf 711654512359882780) (lf 1062963868517138474) (lf 1946378253)) (node (lf 855787295844221082) (lf 9371720694350722990108) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690001951) (lf 8412724209487914467392) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658034793) (lf 127552476479496) (lf 8658034793) (lf 8658034793))) (node (node (lf 15235080355) (lf 109964250431534) (lf 8560280150977884684358) (lf 15235080355)) (node (lf 12953575583) (lf 1080958479172468766) (lf 12953575583) (lf 12953575583)) (node (lf 64328477483045) (lf 12013600776) (lf 64328477483045) (lf 64328477483045)) (node (lf 70927023841345) (lf 8117414146134136815628) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 8117504219226196017166) (lf 10134610055)) (node (lf 59926403964965) (lf 1144050657881211000) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040730831) (lf 1080959579623637036) (lf 16040730831) (lf 16040730831)) (node (lf 109412288176133265261609002) (lf 122057803939882) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 10403111059) (lf 3359091) (lf 103365099356196) (lf 10403111059)) (node (lf 846777897163571364) (lf 1008911879848591424) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 189124053827668) (lf 1080987067548958766) (lf 189124053827668) (lf 189124053827668)) (node (lf 1007733) (lf 7305541231908302716936) (lf 1007733) (lf 1007733))) (node (node (lf 6241624093) (lf 1116978478823964700) (lf 122058407919676) (lf 6241624093)) (node (lf 35738221977645) (lf 7084387479601361141788) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610245099679) (lf 1008922878186094676) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980599019) (lf 8781641045777941495816) (lf 16980599019) (lf 16980599019))) (node (node (lf 125905692565667) (lf 109963646165050) (lf 990906275821486160) (lf 125905692565667)) (node (lf 106115624304824) (lf 6420241649148895789096) (lf 106115624304824) (lf 106115624304824)) (node (lf 1062977070778040484) (lf 135799081615372) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3383707) (lf 8781541968785162420236) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155655) (lf 3195157) (lf 1071933685718958092) (lf 155655)) (node (lf 11745435815) (lf 123158725681248) (lf 11745435815) (lf 11745435815)) (node (lf 7896134315035445444742) (lf 1080962877890134056) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076843046387410583718) (lf 98415820488718) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 110512261243017) (lf 3260753) (lf 10335109146) (lf 110512261243017)) (node (lf 1062952877763625100) (lf 109961767223326) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16174948553) (lf 1008916279237279788) (lf 16174948553) (lf 16174948553)) (node (lf 132507057823917) (lf 14764925020) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429642887) (lf 3383707) (lf 8707854084876131860516) (lf 14429642887)) (node (lf 2023575) (lf 131956697399396) (lf 2023575) (lf 2023575)) (node (lf 1810525) (lf 1135017069340753972) (lf 1810525) (lf 1810525)) (node (lf 8389599349) (lf 8559982879317617229832) (lf 8389599349) (lf 8389599349))) (node (node (lf 87421577519247) (lf 1008898684836642856) (lf 120960238452816) (lf 87421577519247)) (node (lf 139100906021037) (lf 1144024266984898588) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838173) (lf 139654084493438) (lf 8657838173) (lf 8657838173)) (node (lf 114852565098911132447113276) (lf 7674539165976971395084) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335435) (lf 3227941) (lf 8191093037137563779086) (lf 1335435)) (node (lf 89464347826474012186542088) (lf 131956428505099) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 876623) (lf 1008916278968844328) (lf 876623) (lf 876623)) (node (lf 132506789404841) (lf 16577151002) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11611119757) (lf 3277151) (lf 127553684439066) (lf 11611119757)) (node (lf 130853629116558) (lf 864785696656195628) (lf 130853629116558) (lf 130853629116558)) (node (lf 761941) (lf 9298276000423524368428) (lf 761941) (lf 761941)) (node (lf 132507192090855) (lf 1112510067527876678) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 85232590957988797898440714) (lf 105563317952576) (lf 15838576682) (lf 85232590957988797898440714)) (node (lf 12416524441) (lf 8486258964412544385052) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766813) (lf 8486511182484352008250) (lf 139103053766813) (lf 139103053766813)) (node (lf 16443416757) (lf 1062924286098227208) (lf 16443416757) (lf 16443416757))) (node (node (lf 158336117096476) (lf 1026927928967725100) (lf 130857453863016) (lf 158336117096476)) (node (lf 9298010295745849426076) (lf 1135039057962696732) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6913040483) (lf 1144046262183510118) (lf 6913040483) (lf 6913040483)) (node (lf 69827243663455) (lf 846753699786473484) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 90169349832837) (lf 3309873) (lf 114358739402766) (lf 90169349832837)) (node (lf 90067113590792198824411146) (lf 131956831969382) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 9371972902526925963304) (lf 6376005711) (lf 6376005711)) (node (lf 8855486620552901755048) (lf 999889283538378788) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14026924169) (lf 3195245) (lf 8781641055673546145818) (lf 14026924169)) (node (lf 417811) (lf 1135002773810544686) (lf 417811) (lf 417811)) (node (lf 122609976533143) (lf 1080969475362652206) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372026984762365821102) (lf 1071977669606621276) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 4093878299) (lf 878297595318222876) (lf 1062970465587003434) (lf 4093878299)) (node (lf 1126004372998078618) (lf 8264925057125391384604) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418591) (lf 9298167925027583557696) (lf 69825364418591) (lf 69825364418591)) (node (lf 1121531563521933496) (lf 7674737322161552801800) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 29140078370853) (lf 1135014320159031342) (lf 8560289158177139441734) (lf 29140078370853)) (node (lf 17114325179) (lf 900822190659158046) (lf 17114325179) (lf 17114325179)) (node (lf 13134568226422340206628) (lf 1112503466297262088) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 70926889590881) (lf 114358605185036) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13356032135) (lf 3195197) (lf 8781587005880947834894) (lf 13356032135)) (node (lf 4094009381) (lf 774704908015599644) (lf 4094009381) (lf 4094009381)) (node (lf 13893165199) (lf 7084360466799689891884) (lf 13893165199) (lf 13893165199)) (node (lf 16040943843) (lf 12013535274) (lf 16040943843) (lf 16040943843))) (node (node (lf 5704687635) (lf 3539315) (lf 114360215797796) (lf 5704687635)) (node (lf 1098981675319574692) (lf 123158725328992) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8255152219) (lf 9150620984139798331438) (lf 8255152219) (lf 8255152219)) (node (lf 2023669) (lf 5682236760618164142088) (lf 2023669) (lf 2023669))) (node (node (lf 121508719730843) (lf 783713205909569566) (lf 12617515068) (lf 121508719730843)) (node (lf 68723839311917) (lf 9297996768450533867548) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194702) (lf 1008923977697722454) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114816731) (lf 999873892657643528) (lf 17114816731) (lf 17114816731))) (node (node (lf 125905692598437) (lf 109964250579008) (lf 1044949471350030416) (lf 125905692598437)) (node (lf 12953551032) (lf 8264916056523206393896) (lf 12953551032) (lf 12953551032)) (node (lf 1892455) (lf 9396215820) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 8560226075896518934540) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3162395) (lf 84671925010446) (lf 548899)) (node (lf 11745419399) (lf 16107765955) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035271) (lf 8264979106917989695528) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500755045) (lf 9530433550) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 221195) (lf 3539287) (lf 999883785980166170) (lf 221195)) (node (lf 3154468879) (lf 1026907586660433950) (lf 3154468879) (lf 3154468879)) (node (lf 6107619411) (lf 1117002670294368300) (lf 6107619411) (lf 6107619411)) (node (lf 1080994218402152620) (lf 15570722920) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12349284502) (lf 3277185) (lf 8781650068370359042084) (lf 12349284502)) (node (lf 3825639465) (lf 1144050654995529848) (lf 3825639465) (lf 3825639465)) (node (lf 53332555767837) (lf 9150593965840568942644) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566549) (lf 90169080578056) (lf 8389566549) (lf 8389566549))) (node (node (lf 122608365592719) (lf 131954482937896) (lf 130855843250256) (lf 122608365592719)) (node (lf 139101174472885) (lf 8412724189696705167388) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838173) (lf 1080990369439334496) (lf 8657838173) (lf 8657838173)) (node (lf 139105067049149) (lf 8707556834106585333772) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597603) (lf 3457321) (lf 846754799298101262) (lf 1597603)) (node (lf 128105521160357) (lf 1117015862219309152) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695939) (lf 1117002670025932840) (lf 1695939) (lf 1695939)) (node (lf 136905372803301) (lf 1112503467505221658) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9961448981879698046982) (lf 3391845) (lf 7674737332057157451802) (lf 9961448981879698046982)) (node (lf 4362461229) (lf 1008900884732313644) (lf 4362461229) (lf 4362461229)) (node (lf 16376307922) (lf 7084360467899201519662) (lf 16376307922) (lf 16376307922)) (node (lf 132507192058031) (lf 1112518863621029958) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120407194820755) (lf 116561320018004) (lf 990900775847247914) (lf 120407194820755)) (node (lf 1531963) (lf 6641602571436743295004) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 1008916280579457088) (lf 139103053717661) (lf 139103053717661)) (node (lf 974951) (lf 8117414143935113560072) (lf 974951) (lf 974951))) (node (node (lf 158336117375004) (lf 131954482970668) (lf 15972958318) (lf 158336117375004)) (node (lf 8523358271) (lf 9372080982320913285148) (lf 8523358271) (lf 8523358271)) (node (lf 15772442787) (lf 9372081032898448162936) (lf 15772442787) (lf 15772442787)) (node (lf 140204578824383) (lf 990868890009813004) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4764803079) (lf 3473717) (lf 129751902421006) (lf 4764803079)) (node (lf 90068884532267569981440010) (lf 136355549110392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 1144046258022760488) (lf 7449731143) (lf 7449731143)) (node (lf 1925227) (lf 103366105989162) (lf 1925227) (lf 1925227))) (node (node (lf 13959807116) (lf 3162479) (lf 8781713113267584204826) (lf 13959807116)) (node (lf 1466515) (lf 109963646271546) (lf 1466515) (lf 1466515)) (node (lf 1108007568553853078) (lf 1026930677881012270) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507192107217) (lf 1062977067421630568) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 237581) (lf 878307490923020316) (lf 1071978764487606314) (lf 237581)) (node (lf 35738222026781) (lf 6862999529118679597084) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424395685918) (lf 9298194946625347829824) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2056315) (lf 8707754990291166740488) (lf 2056315) (lf 2056315))) (node (node (lf 55528894341157) (lf 878307492533633076) (lf 1044943973791891526) (lf 55528894341157)) (node (lf 1581121) (lf 963880282023968798) (lf 1581121) (lf 1581121)) (node (lf 128108474425509) (lf 1062947927477813256) (lf 128108474425509) (lf 128108474425509)) (node (lf 14167680482238421270592) (lf 129751768203276) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 145136138895364) (lf 3547567) (lf 8781641049076476379150) (lf 145136138895364)) (node (lf 7315365933) (lf 864776900563173404) (lf 7315365933) (lf 7315365933)) (node (lf 1712209) (lf 9297969755648862617644) (lf 1712209) (lf 1712209)) (node (lf 68726792478821) (lf 891816092325429308) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1243039680132513810) (lf 3424633) (lf 129753378816036) (lf 1243039680132513810)) (node (lf 1564857) (lf 963886878691082324) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 7084387492795500675124) (lf 6376087579) (lf 6376087579)) (node (lf 2007219) (lf 7305550239107557474312) (lf 2007219) (lf 2007219))) (node (node (lf 120958896808090) (lf 109961767116830) (lf 8560181066288524214332) (lf 120958896808090)) (node (lf 68723570810909) (lf 8265006121918684200988) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 1117015866312949856) (lf 1843297) (lf 1843297)) (node (lf 9372081034554964132026) (lf 639588115719241740) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125905692565637) (lf 1008913531800387648) (lf 8781650099156684619868) (lf 125905692565637)) (node (lf 1630403) (lf 9297933724652820332584) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118798918) (lf 936847138179645452) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195149) (lf 8560280119092047478796) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3293467) (lf 8781343811501069385742) (lf 1204357)) (node (lf 1384489) (lf 139651400097918) (lf 1384489) (lf 1384489)) (node (lf 127557309112518) (lf 7822284270745919422504) (lf 127557309112518) (lf 127557309112518)) (node (lf 1621353597059760168) (lf 936847138313863182) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1269899) (lf 3178845) (lf 7305757414586021543962) (lf 1269899)) (node (lf 7449468943) (lf 837761899868667944) (lf 7449468943) (lf 7449468943)) (node (lf 14295916691) (lf 8486511174787770613804) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 15973376110) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 107212853936156) (lf 1044938474622779434) (lf 1269787)) (node (lf 8120639529) (lf 1080950782456741916) (lf 8120639529) (lf 8120639529)) (node (lf 12839366271999406669852) (lf 1135039059573309492) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16712114405) (lf 8781388844198808289288) (lf 16712114405) (lf 16712114405))) (node (node (lf 999903581552459918) (lf 878297596391964716) (lf 129757136912476) (lf 999903581552459918)) (node (lf 103915996946589) (lf 9371954881531346681884) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838161) (lf 9298276029010826690656) (lf 8657838161) (lf 8657838161)) (node (lf 139104127525053) (lf 90169349013516) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 73733) (lf 3244331) (lf 990869989521440782) (lf 73733)) (node (lf 1044936279962468516) (lf 1144037459983581280) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1794243) (lf 8412724196293774934056) (lf 1794243) (lf 1794243)) (node (lf 136904835899561) (lf 1112519960179884058) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81605370723245044522893318) (lf 3408231) (lf 8707755000186771390490) (lf 81605370723245044522893318)) (node (lf 1369129474180087848) (lf 1144008873553674284) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6376054867) (lf 9297969756748374245422) (lf 6376054867) (lf 6376054867)) (node (lf 140203773485287) (lf 990906279244038224) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 8043618171440365453450) (lf 16107724952) (lf 108860241657898) (lf 8043618171440365453450)) (node (lf 94905178124557991190806554) (lf 8264916049926136627228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135028616763703452) (lf 1144024269400817728) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023655) (lf 108860778528776) (lf 2023655) (lf 2023655))) (node (node (lf 2886000675) (lf 878300895061114926) (lf 8707800060372300988486) (lf 2886000675)) (node (lf 8523341871) (lf 9150341752166807830558) (lf 8523341871) (lf 8523341871)) (node (lf 57731139264549) (lf 806234502379896840) (lf 57731139264549) (lf 57731139264549)) (node (lf 1148555360443547838) (lf 1071933684510441484) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 8191246159524894654478) (lf 9597689991)) (node (lf 3020251149) (lf 139654084452478) (lf 3020251149) (lf 3020251149)) (node (lf 7449731087) (lf 7084333445201925619756) (lf 7449731087) (lf 7449731087)) (node (lf 7315742763) (lf 108863664209962) (lf 7315742763) (lf 7315742763))) (node (node (lf 188435) (lf 3285391) (lf 936838887815594020) (lf 188435)) (node (lf 93091568025198314593337380) (lf 1116994972370796602) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967255) (lf 1135017068938100782) (lf 8120967255) (lf 8120967255)) (node (lf 1085498367919587536) (lf 1112519965682810988) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6241361933) (lf 1008913529384468508) (lf 130850474541098) (lf 6241361933)) (node (lf 68723570860085) (lf 8264952078723155656732) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162911) (lf 1144046259633373248) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389615675) (lf 8707800026287440527368) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274414894044227608580) (lf 1116999922052169780) (lf 8191345275000580702288) (lf 88255274414894044227608580)) (node (lf 8657575997) (lf 8265096195010743402526) (lf 8657575997) (lf 8657575997)) (node (lf 134705812644005) (lf 806229005090111500) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195139) (lf 8117459182130410602508) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11342520455) (lf 3342663) (lf 8707908115977032499214) (lf 11342520455)) (node (lf 103915460010125) (lf 1008892088639291420) (lf 103915460010125) (lf 103915460010125)) (node (lf 184724396580942) (lf 9150422824656682041388) (lf 184724396580942) (lf 184724396580942)) (node (lf 1639378441399517228) (lf 13289021510) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 2080563219) (lf 3187075) (lf 8117459195324550135844) (lf 2080563219)) (node (lf 1564851) (lf 1008923974476496982) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 7896071253637961613364) (lf 16846135515) (lf 16846135515)) (node (lf 2056419) (lf 8707502788712033533960) (lf 2056419) (lf 2056419))) (node (node (lf 2080595983) (lf 774711499381112872) (lf 8781641074365243818044) (lf 2080595983)) (node (lf 106115557187765) (lf 9298023790048298139676) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338141) (lf 131956697792612) (lf 6510338141) (lf 6510338141)) (node (lf 70926889492573) (lf 8117206980551277395980) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8412490009117514285188) (lf 131954483134528) (lf 1044956068419797084) (lf 8412490009117514285188)) (node (lf 56630687948871) (lf 8412499016312405999656) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608643271) (lf 1044933529236733964) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326221) (lf 8560289126291302236172) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286725) (lf 3293455) (lf 1044912087954685964) (lf 286725)) (node (lf 6912548903) (lf 1144019867797536832) (lf 1071986462277091436) (lf 6912548903)) (node (lf 127008023109831) (lf 9371729708147047514152) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 1071955127001006092) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11342651529) (lf 3178833) (lf 7305649328194964455450) (lf 11342651529)) (node (lf 129754989961380) (lf 783713206781984798) (lf 129754989961380) (lf 129754989961380)) (node (lf 16174948559) (lf 9150449846254446313516) (lf 16174948559) (lf 16174948559)) (node (lf 130307900350637) (lf 16577593424) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14429659287) (lf 3473789) (lf 8191291207615796346916) (lf 14429659287)) (node (lf 2023615) (lf 1117015863091724384) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 9298023803242437673012) (lf 14698569883) (lf 14698569883)) (node (lf 1728691) (lf 7674539163777948139528) (lf 1728691) (lf 1728691))) (node (node (lf 6375596047) (lf 878307491728326696) (lf 129755660517446) (lf 6375596047)) (node (lf 103916399665309) (lf 131954818383900) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510338129) (lf 1144040762612105318) (lf 6510338129) (lf 6510338129)) (node (lf 114852675792889672658419772) (lf 6936669403027247153164) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335431) (lf 3293473) (lf 7305649321597894688782) (lf 1335431)) (node (lf 57727112224777) (lf 1144030866671910996) (lf 57727112224777) (lf 57727112224777)) (node (lf 127557309112456) (lf 9298023796645367906344) (lf 127557309112456) (lf 127557309112456)) (node (lf 128108608659625) (lf 98415821193230) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 9887652997285959254020) (lf 3162463) (lf 114359544709146) (lf 9887652997285959254020)) (node (lf 131404458745999) (lf 131952670867496) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 1117024660526923820) (lf 1744981) (lf 1744981)) (node (lf 13503516619794991923246) (lf 936857586157355078) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 85231410240267290920763402) (lf 107214464548916) (lf 14764703786) (lf 85231410240267290920763402)) (node (lf 12953526441) (lf 900812294920142876) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218715) (lf 9371810782835944980538) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549813) (lf 990866690986557448) (lf 16980549813) (lf 16980549813))) (node (node (lf 6510092319) (lf 109964250415148) (lf 130856782774366) (lf 6510092319)) (node (lf 9298023808194401697964) (lf 1080990364875931676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123709958095056) (lf 1135039062794535012) (lf 123709958095056) (lf 123709958095056)) (node (lf 1139544861982818492) (lf 8707601870102859120652) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 9463472261) (lf 3211569) (lf 7305757407988951777294) (lf 9463472261)) (node (lf 58827831877675) (lf 1117018065000661092) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173398139018) (lf 9371954888128416448552) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 136904835670185) (lf 891811143516471332) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7600842271574514024582) (lf 3309929) (lf 936833393478991898) (lf 7600842271574514024582)) (node (lf 434227) (lf 1008901984243941422) (lf 434227) (lf 434227)) (node (lf 122609976631495) (lf 8265006131814288850990) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372026984762366017742) (lf 1062963873282097232) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 4093878299) (lf 878288799225069596) (lf 114357799878698) (lf 4093878299)) (node (lf 1126004373065261234) (lf 6862972507520915324956) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701855) (lf 8486511185782886891584) (lf 69825498701855) (lf 69825498701855)) (node (lf 113643749955258445950943288) (lf 129751499767816) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1017911383462019235) (lf 1008913530592428078) (lf 8707854103567829532742) (lf 1017911383462019235)) (node (lf 17114341567) (lf 1080959578684112926) (lf 17114341567) (lf 17114341567)) (node (lf 64328745918501) (lf 9127780360) (lf 64328745918501) (lf 64328745918501)) (node (lf 70927023808609) (lf 8560136003903971360780) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 8191291195521168441358) (lf 11208351879)) (node (lf 33538124898317) (lf 1144052856904466556) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448463) (lf 9150368781461153497132) (lf 14027448463) (lf 14027448463)) (node (lf 16040960235) (lf 127555362160682) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 3391859) (lf 7305757420083579682852) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 131954281480256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794139) (lf 9150593962542034059310) (lf 1794139) (lf 1794139)) (node (lf 958563) (lf 7674476113383164837896) (lf 958563) (lf 958563))) (node (node (lf 51131384569869) (lf 1116999920441557020) (lf 127555966140476) (lf 51131384569869)) (node (lf 35738221977629) (lf 900822190524940316) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699612319) (lf 131955624050772) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980599003) (lf 990866693402886152) (lf 16980599003) (lf 16980599003))) (node (node (lf 125906229436579) (lf 954870335869190202) (lf 8707863116264642429008) (lf 125906229436579)) (node (lf 106115624304824) (lf 6862963506918730334248) (lf 106115624304824) (lf 106115624304824)) (node (lf 1099005867797004452) (lf 846775145632071692) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3178761) (lf 891789700623810572) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286727) (lf 3227925) (lf 6051225688587089690638) (lf 286727)) (node (lf 15503532199) (lf 125357748936804) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 9297969753449839362088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 846775145766289422) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793297612932) (lf 3293521) (lf 891797393312661530) (lf 7379454317793297612932)) (node (lf 1433647) (lf 954849992622374942) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 1026930677746794540) (lf 16175079633) (lf 16175079633)) (node (lf 139104396091565) (lf 14898937907) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7895918115861830975622) (lf 3408255) (lf 8781641061171104284708) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 136355549216888) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605909) (lf 1144024268595511348) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121131109) (lf 8781343808202534502408) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014032031887) (lf 1008913530189774888) (lf 122059750096976) (lf 105014032031887)) (node (lf 139100906021021) (lf 8265096193911231774748) (lf 139100906021021) (lf 139100906021021)) (node (lf 794717) (lf 1144050658216755320) (lf 794717) (lf 794717)) (node (lf 114852675792886373586534460) (lf 8117261023746805940236) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1597579) (lf 3260709) (lf 8707601871202370748430) (lf 1597579)) (node (lf 92919941079177) (lf 131956428857440) (lf 92919941079177) (lf 92919941079177)) (node (lf 647179) (lf 1026930677478359080) (lf 647179) (lf 647179)) (node (lf 136904835915977) (lf 891811142845382682) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 774704907278172292) (lf 3318163) (lf 129752707727386) (lf 774704907278172292)) (node (lf 130854635823246) (lf 109962706747436) (lf 130854635823246) (lf 130854635823246)) (node (lf 134155184283858) (lf 9372062976718496792620) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203907735787) (lf 999907980940656710) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85232590957989897410068490) (lf 107215269855296) (lf 15972810794) (lf 85232590957989897410068490)) (node (lf 16711622825) (lf 1080956280014962716) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 9150593969139103825978) (lf 139103322218709) (lf 139103322218709)) (node (lf 9298276040562678857908) (lf 1071931485487185928) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1297089473536049180) (lf 1035935128222482476) (lf 15570305128) (lf 1297089473536049180)) (node (lf 9298023808193998979228) (lf 1144046257217454108) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504023779) (lf 1135043461646352504) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711704186634747966) (lf 9395585036) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1105927) (lf 3326257) (lf 120955809267726) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1117019164512288870) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 1080990365681238056) (lf 7449747535) (lf 7449747535)) (node (lf 9150634525732254580904) (lf 1062947929356861476) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14026907785) (lf 3260781) (lf 8560289133987883630618) (lf 14026907785)) (node (lf 1482931) (lf 837768496938434612) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951430) (lf 9298023799943902789678) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372026984762097385646) (lf 120958292590684) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6241361947) (lf 878300893853155356) (lf 1071977664975962154) (lf 6241361947)) (node (lf 1548349) (lf 1080959578549895196) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424664186958) (lf 9371954901322555981888) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 136905708437688) (lf 8117459179931387346952) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 55528357437477) (lf 1144009972192886830) (lf 8707863110767084290118) (lf 55528357437477)) (node (lf 12819226783) (lf 8265006123018195828766) (lf 12819226783) (lf 12819226783)) (node (lf 13134604255219359170596) (lf 990890333439754248) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 70926889590849) (lf 120955675049996) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 936826796409225230) (lf 7305658333200028598407)) (node (lf 3020201997) (lf 783712107270357020) (lf 3020201997) (lf 3020201997)) (node (lf 16040845519) (lf 8264952087519248678956) (lf 16040845519) (lf 16040845519)) (node (lf 16846282987) (lf 12616958003) (lf 16846282987) (lf 16846282987))) (node (node (lf 5704687645) (lf 3252619) (lf 120957285662756) (lf 5704687645)) (node (lf 466983) (lf 16107765912) (lf 466983) (lf 466983)) (node (lf 6241869851) (lf 9298194936729743179822) (lf 6241869851) (lf 6241869851)) (node (lf 2056437) (lf 6051171642093026263048) (lf 2056437) (lf 2056437))) (node (node (lf 121508719730829) (lf 878300893987373086) (lf 7674737350748855124028) (lf 121508719730829)) (node (lf 68723839311901) (lf 900825489059872796) (lf 68723839311901) (lf 68723839311901)) (node (lf 8265145767599913156766) (lf 1144031966519083094) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816699) (lf 1044909888931430408) (lf 17114816699) (lf 17114816699))) (node (node (lf 125906229469349) (lf 954870336271843392) (lf 1062963869859545168) (lf 125906229469349)) (node (lf 1597507) (lf 8412490009113151242280) (lf 1597507) (lf 1597507)) (node (lf 57731273482311) (lf 16577036300) (lf 57731273482311) (lf 57731273482311)) (node (lf 3293449) (lf 8707800028486463782924) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195163) (lf 7674539167076483022862) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 136352865214584) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614601) (lf 9297996775047603634216) (lf 114912455614601) (lf 114912455614601)) (node (lf 57731273498665) (lf 891811142040076302) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 352267) (lf 3227993) (lf 1044919782924959770) (lf 352267)) (node (lf 7449468971) (lf 1134993977717522462) (lf 7449468971) (lf 7449468971)) (node (lf 102157552558725185994768402) (lf 1135017068803883052) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135039063399415980) (lf 16577790056) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 101165338640520) (lf 3309953) (lf 8781713118765142343716) (lf 101165338640520)) (node (lf 8120639541) (lf 1144052854018785404) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 9298167918430513791028) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566517) (lf 7674584199774221926408) (lf 8389566517) (lf 8389566517))) (node (node (lf 855771350710796430) (lf 1116999921246863400) (lf 13959692368) (lf 855771350710796430)) (node (lf 106115557073053) (lf 1080987066340999196) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838161) (lf 1117024664016584800) (lf 8657838161) (lf 8657838161)) (node (lf 139104664527069) (lf 8781343810401557757964) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7158066364012550996100) (lf 3522857) (lf 9529802766) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 1117015865977405536) (lf 128104447385737) (lf 128104447385737)) (node (lf 1794255) (lf 1135017068535447592) (lf 1794255) (lf 1794255)) (node (lf 132506789388489) (lf 1044933530176258074) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961593097067773902854) (lf 3457381) (lf 8117459189826991996954) (lf 9961593097067773902854)) (node (lf 4362461225) (lf 131952939302956) (lf 4362461225) (lf 4362461225)) (node (lf 134155184283858) (lf 900818893197967406) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203907735759) (lf 1071965574978715718) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6862900449933387776138) (lf 125357413040228) (lf 999907975236206634) (lf 6862900449933387776138)) (node (lf 33539064422427) (lf 6862963500321660567580) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135030266232520916) (lf 131954818678848) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 974935) (lf 8191201120230085984264) (lf 974935) (lf 974935))) (node (node (lf 1335331) (lf 1116999921515298860) (lf 8117504250012521594950) (lf 1335331)) (node (lf 4228341807) (lf 6346436652957855711262) (lf 4228341807) (lf 4228341807)) (node (lf 8634112179769926238370) (lf 806221308240166920) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 140203773386943) (lf 999876089398771724) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1543626759) (lf 3522869) (lf 130851414065166) (lf 1543626759)) (node (lf 1417261) (lf 136355549569144) (lf 1417261) (lf 1417261)) (node (lf 5302181903) (lf 9298275998224501112872) (lf 5302181903) (lf 5302181903)) (node (lf 7449976939) (lf 417834) (lf 7449976939) (lf 7449976939))) (node (node (lf 13959807112) (lf 3211631) (lf 1071941382300352538) (lf 13959807112)) (node (lf 1482805) (lf 963872585039921210) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1035937877135769646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192074449) (lf 1071984266676387944) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 499741) (lf 109961632899100) (lf 122054381387818) (lf 499741)) (node (lf 68723839311931) (lf 7084360458003596869660) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025195735) (lf 9371981922920320254016) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523849851) (lf 891787501600555016) (lf 8523849851) (lf 8523849851))) (node (node (lf 88253503491431971867082756) (lf 109963243511860) (lf 8781713137456840015942) (lf 88253503491431971867082756)) (node (lf 532543) (lf 1008916278297755678) (lf 532543) (lf 532543)) (node (lf 130307497681061) (lf 1071955126732570632) (lf 130307497681061) (lf 130307497681061)) (node (lf 14167680482238152835136) (lf 130851279847436) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1188972292462395396) (lf 3162439) (lf 8707863079980758712334) (lf 1188972292462395396)) (node (lf 7315234829) (lf 109961633005596) (lf 7315234829) (lf 7315234829)) (node (lf 184724396580942) (lf 7084387488397454164012) (lf 184724396580942) (lf 184724396580942)) (node (lf 68726792429613) (lf 1044938479656304700) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1243039680132431876) (lf 3449251) (lf 130852890460196) (lf 1243039680132431876)) (node (lf 1515687) (lf 1008922874964869204) (lf 1515687) (lf 1515687)) (node (lf 104576584825608357357961242) (lf 900822192135553076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 7674485120582419595272) (lf 2056439) (lf 2056439))) (node (node (lf 990895282651873420) (lf 954870333990141982) (lf 8707755018878469062716) (lf 990895282651873420)) (node (lf 95507501207548606221221916) (lf 8486367050803601473564) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510338141) (lf 1135030264822464608) (lf 6510338141) (lf 6510338141)) (node (lf 2072701) (lf 78074720927756) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436549) (lf 1026927930309902400) (lf 999920072146010204) (lf 125906229436549)) (node (lf 1728707) (lf 6641611585233067819048) (lf 1728707) (lf 1728707)) (node (lf 108203214782563847118798886) (lf 936825696293617676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244301) (lf 8707854071681992327180) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 693632416530776078) (lf 1335429)) (node (lf 2751782921) (lf 1026937276360065108) (lf 2751782921) (lf 2751782921)) (node (lf 114362699792520) (lf 7896071247040891846696) (lf 114362699792520) (lf 114362699792520)) (node (lf 1621361843598295080) (lf 1112503466699915278) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 1155085) (lf 3195229) (lf 8117414153830718210074) (lf 1155085)) (node (lf 25841409253391) (lf 864783497632940072) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698602707) (lf 1080987067414741036) (lf 14698602707) (lf 14698602707)) (node (lf 69826438324327) (lf 15972884590) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 32437673631771) (lf 107212988153886) (lf 1062952873400696874) (lf 32437673631771)) (node (lf 12953526453) (lf 6346436651858344083484) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715726983196) (lf 8265006138411358617658) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16712114389) (lf 738665114269679624) (lf 16712114389) (lf 16712114389))) (node (node (lf 999903581552427150) (lf 878300894926897196) (lf 130856648556636) (lf 999903581552427150)) (node (lf 139100905971885) (lf 8486529180390187106332) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025212113) (lf 9372063005305799114848) (lf 123710025212113) (lf 123710025212113)) (node (lf 1139548161054703836) (lf 7305649320498383061004) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483101701) (lf 3309867) (lf 999877188910399502) (lf 2483101701)) (node (lf 1044928033423917192) (lf 1144037463741677664) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925315) (lf 8486511172588747358248) (lf 1925315) (lf 1925315)) (node (lf 128108474212521) (lf 98417296883748) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671480967) (lf 3424615) (lf 891797397205205018) (lf 10671480967)) (node (lf 167128854790184) (lf 837765198403551278) (lf 167128854790184) (lf 167128854790184)) (node (lf 5839151175) (lf 7084387489496965791790) (lf 5839151175) (lf 5839151175)) (node (lf 131407411994799) (lf 1112510068198965328) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8043618172539877081226) (lf 136352529318008) (lf 990906273405468714) (lf 8043618172539877081226)) (node (lf 105016045559963) (lf 8412490002516081475612) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135030266232471708) (lf 8265096213702441074752) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023639) (lf 114358336749576) (lf 2023639) (lf 2023639))) (node (node (lf 6644129827) (lf 878304193596047406) (lf 8781587036667273412678) (lf 6644129827)) (node (lf 8523341855) (lf 6420241643651337650206) (lf 8523341855) (lf 8523341855)) (node (lf 59930162520101) (lf 98415417835528) (lf 59930162520101) (lf 59930162520101)) (node (lf 1148553160883421374) (lf 76974404222988) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 10134560903) (lf 3473719) (lf 8560181040999756775438) (lf 10134560903)) (node (lf 7315234859) (lf 1135043454868357240) (lf 7315234859) (lf 7315234859)) (node (lf 100949364644900102929432590) (lf 900815594528817196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255299691) (lf 135802974158890) (lf 8255299691) (lf 8255299691))) (node (node (lf 221203) (lf 3309935) (lf 990882084149346340) (lf 221203)) (node (lf 103916265447589) (lf 1135009370880311354) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967253) (lf 1144024268192858158) (lf 8120967253) (lf 8120967253)) (node (lf 132507124990160) (lf 129754385612908) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 6241624093) (lf 1026927927893983260) (lf 108864268189756) (lf 6241624093)) (node (lf 33539064438813) (lf 1080962877084827676) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862863) (lf 9298276011418640646208) (lf 140202833862863) (lf 140202833862863)) (node (lf 8523833435) (lf 936823497874341896) (lf 8523833435) (lf 8523833435))) (node (node (lf 95119098552483) (lf 1135014320561684532) (lf 8560280156475442823248) (lf 95119098552483)) (node (lf 532537) (lf 8412724190796216795166) (lf 532537) (lf 532537)) (node (lf 134706081079461) (lf 1112473779751305228) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227907) (lf 8191246158425383026700) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13490004103) (lf 3162443) (lf 8781695092272004923406) (lf 13490004103)) (node (lf 130304812884133) (lf 131951865561116) (lf 130304812884133) (lf 130304812884133)) (node (lf 184724396580942) (lf 9297996777246626889772) (lf 184724396580942) (lf 184724396580942)) (node (lf 1639378441399468076) (lf 16577511494) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 5838725143) (lf 3219847) (lf 8191246171619522560036) (lf 5838725143)) (node (lf 1466535) (lf 1117010365533585494) (lf 1466535) (lf 1466535)) (node (lf 14832853147) (lf 8265006135112823734324) (lf 14832853147) (lf 14832853147)) (node (lf 2056403) (lf 6051225685288554807304) (lf 2056403) (lf 2056403))) (node (node (lf 6375596059) (lf 878296496611885096) (lf 114362497499206) (lf 6375596059)) (node (lf 106115557187757) (lf 9371810766343270563868) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510338129) (lf 1117018065336205412) (lf 6510338129) (lf 6510338129)) (node (lf 70926889492541) (lf 8190993956846249820172) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8412526037914533249156) (lf 1116998270033264704) (lf 1062970466929311836) (lf 8412526037914533249156)) (node (lf 12027736550504854511682) (lf 8486285992607378423848) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407277777095) (lf 1112516660705427468) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162383) (lf 8707863078881247084556) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p40440 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11d41f4859d269227d48e384f9266d4d4604d917708923f8c9a288ff108e0b04162828f043a031c0128019004e01747aa803b0446028c88087fb115e21c49a7814102ce05448e387a721794d3e1bd82d7051607e29a6c59709014d167f1842f0fea4d2a99fd177085e15d49a491c7268a0fa4468933f115e3f8c3fd934b82b602929a4d17702ca10ac2909347914223744468480a68b15d4216867d22ee10bc1f4933f1fc6056c05293438ffa4d06439889109014cfe2ba83db267614cc99ec0ad19114cee228906101361124240888f112222bc439884d10520b040da828f028e031c85e80250f4d4ce621691cf22e609d433e53378ae2352499ad2eb0dbd4cce3fa88cd085a19f47aa8fe3266300ec051532f89024cb6162932ba606223a994c42d26254c9e39f873b0ae54c9639f873b0ad94c8e17f87050c154c863a48708a63f0b5c0ff531d8b2e472a98dc03b00ed206e46e881aa6330aa43685317844a499a98ac21705554c4e98580a2a6231e1413d8167261f19f491280a4a61b0b541698036a617489433e5309845630ca983c8af11a219f2932c03b04564992982c7770cf94c0e457884ca603224445284790856147297ed2fd25ff4bfc2bf858b23ed4bfe97e91e50aee47aa97ec5810b2e16348ee402b8056007405752fb87ea487c187840f0822082c21d8469006e128426852f9812201040aa80a0a5ef081c90452f58b261202979c041014e489433d52f1915e2342977c32d02314bb621c84410add4bae35b86af088d4ba608484d0a50b1cec1e692848f7b1cec3de4a5f871a1da43d04a55859e0c8c174434585a20d1251eca3d14a928d603a89ff8ffe23f43f3419d93fe067452f8a34a5cf1fd447f87e900e94b9623c92e38ffa21cc448434587960d123a7c7390e9d2bee39c8afaa5c323bc3f547538e720cac3208752a5bf1ce43a952dd8552085c36352db90024b6647f88cca47b1ce491e52a38132026c95152d7866248f296ac43b0922026404d808901a14b4e0858196a5a3040c08a433b85920cea967c09d01364b3617c82f5032d2436081819705ea0452485c90d12154b2e04c92c9813603524ffc19d13fd1d4639c8750a58f13d40c58128a58b0c141f552c391fa2054960c0df02514afe38f9274a57b04a491587f295f7191c57d52bb8932134a95cc309032d4ade45388fd110d218e4868862a56b0f3c15452b38c724a42958c62d255f083c30652ad8ba61c22940c739065e4a02955c7390c7a1d32954c73925014a7e1e283ea94c71ce4197871b0c861d32517c3d10d9527ee5178a550fa627ea503c327078e0f9242bca63253e281a3f1c7e310ad4a9e39d87630f714a9604d809901a14a8e24780d494b30b3c1ca831f0e4e0ba251eca590f9e27ea41ac8e31069281e50387d3147923d647b88f4a5431c8c3d142ed859e0bb294fc7c70f9227ca94ec637091a1b8a94dc7630f414a66142869103fd28e634681fe9407214c479419d833a28e43e789f2833b1f343e98a0283330664182819ca52f06b494ac7f5252723fc41052918e461a2c2f0928f8dfa1e7a946c7270f454a2e1e383ea9183238c46052898e721c7494382f70e99239639c8721064a1d323f2c7e511ca1baa943c5af0c19214e4828852a50b1dbc3de48bb921a22ea941c2170d6a183a940c71b0e9949fe39582eaa43b0b4490e527d85a21cec3b7870885cf0b3c17342eb859e0baa93dc75d06730b2419c521d8ede487252fc7d114bd0abe3b187ba855b0ab418182aea4f32ae426f8ab0a4ef070410d481191ba204293ac49909691e9e27f813885cb0b3c17247a58f4e1bbc3d2527385a21da41a54c1f8e7e041c24c84d0983b0b441a245eb8e7a084c2d9860a8bcb309460f84db18390fb62f286f10bd5046e08d82f902250fa61f682f507d149c66148c210f8e30926d7cd591b5e1f146d848c78e5217823f0c7e1118d49be18183e4a4db0cac3a94843908623dc42e440f87ea103a57fc73915f70cbc3a94a6394c628d43e589fe89731cfc3578447093e158c3b684d1060a1ef2258c4b10de612e257ac6ef0dfe12ba121c32d020e046211fc23f05ee090a3a8c32f0ea1136657a8afb15fe13645834afd86621d4a57acaf515fa136c57b4af589ba137c57a526b8e3a1d2a934c10b0ad20f4c26886ff0f79499e021826f24cb028c931c2bf24c31fd447f8846a4bf025c127525d91fa20e292dc7f924b3237445052578e461c2292ac03f044e01da41fc7e1107d494e3338446906322bc41852518a021c22927c6d5249b199c34a524b91fe20ea924c29d0171489e913883aa48f141422340a38122028a922c6d90d29490e111924180aa01da91fc661052e093a91ec71b0e9d02e604980b8a4770cbc11d523986520faa43bc8fd10ed48de32e867a90b30bc4428890d10b148d641c88fd0fe548ce02d80b8a4430f4c3b19220a463025c05c842d049d48be3f9922d91fa1ffa915c8fd102948a640b922791fe2002912c8d1115e1fea416c8ef1059488e2e1867aa4431cec2b087bca43f1cf4107830ea43b0f341a6521b879a1dbc1a4521988e6031a90bc1e303e200da046c32d020e134c905811708d2018c046840ea42b0ca408a521386520462908c2170c2136a66d4861718a1483e107860aa41b02b4146520b820e1342904c5ad0bed077e0ef81eb006d) (q (ReplayFast.packedGroup 6 0x26422490bf22de031c01484470cde44f41a5833718ee02b45b2516f851e0b0489e884724964c3a880c44f23b542763bf8781238d3e2e04d93649eab0f640d84ef5885e10ac06f933902593b9601380c69c330064013828b03f9117e029845f107346f43bf91c088bf20e406c83d927023f8c9a587fb115e2134160828f0fea23fc410845120c2026c0ab844900ba117a41cc0530efe4e0406a80d900ba3f9c1ec809b02ae112441c4885832205c2436c86d237e11648dc486d889e11348e8483b8d720a2c6424839a6961fec3fa88af11fe213441082c1051e117e99f80c680a7014c8bb845f22e24d7c216842b0cfa233c46e88a10b1e4dda22fd17900a645bc772904722ee3e2c7e1842d08be23f4465935f0cf91ffe06f80f088bf116c8b984f90b3e112421787ff102a117c29d85390e4a20e40bd883b016a01440678f3290770a5488d483989f24a6c2b8445f828205ac84e817d258110a60198446849f1edc2b8405382ae014a124c769068d02ce1fc870880a74d749a88ee522f20f64216824f26a619f446588cd119e23f447f88dd0fb62084423886f058a0de41bd83151072033c02980b30355014e1db82c9040a386481c8ef504920a5c029905d01fb160c0da4053885e10a42a0845f110a23dc42e82f100a606ac07e803d002d20e682d82952265093e41c83d9013210bc21682c1108e211442488ff11fa23bc466883b10da1ffc3f5867d06f20dec83091bd217a44ec19a82d708b6033c12791cf1eaa001c00781b70372141405a910102f6012c09d80ad03f20874039483987b210b441c93530cfa233446788ff11ba20844378379066e40e40be81aa907310b41608839269e211a9a2c8ff26894d460ab93811dca0f649a888ff108e0b04217842d26a619f446888af0ff602947bc82951f614d4e830829522754d46217842d119a1fd433e80a51fc5305e47f886c981f305c1a88c0ea69f23fc89d9345919a19f2999c32907c520e619b930f06f220e447e886aa65315ec290530f885e10b49b45307a4ba232a961c03d00e93e2e13b804126513d369c4812a9dcb45e4772938d02ae45e47728f8b1e9a05ec06583d9271610b48dc91bd0cfa233447f88210b0606c27a6c3d922f23b94065938b1e9a026c224842d237a19f446688cf26f223fc46e90b5108e21bc16082c506f60de4147821d04460b5c19a80c721f6009400c8027026e02b40fc4ee5a2f23b948bb8fc322de09dc9a980cd1e653b960ab917927024b0c1ec8ee502f603349839332a58710bc21691bd261e3f6a772d38101361124216934511fe211c16082c5051e031c00c802700ba4b0c10e9381085e233c46888dd115e21bc3fd80a51dca088c9a78f9ea58719f49a84f8ba2f23e2c9c681571f1645e4961938d819645ba961cf8b22f210b49c5938f02f606441ec92c3270e42f2961d179271610b49c6842f08564b0c465538fa2f23e2c9c583d9271d4e2e13a938aa71f45e4224842d271e4e3404d88cd119e23fc46e884710de0b041bc828f066a031c0658025216a141409f4f4d8192032c7a6538f885a4de49c6c67d2717032c8de5389866e44ea9bcc8cf11ba21bc1bc8337019644ca7c5cf8b02ae05547e14f8b885e10b47c591771f8609dc9874f8b885a4e041ec8f8b02f64de47f193878cfa4c1c4665379a7020f6421780a526ab1fd4983c8ff104206aa7c5d38107b2026c224842d268a4de447f884705820a3c0638025260e3e2c7f18505027e19f419a88cf06f2237443753078892026c9c0934511fe211c160828f018e0174217842d014a4d543fd93071ea94e0613a82731fc54de604d8449085e10b49a288ff108e0f64160828f018e01749bc8ee5261e3d529bcc42d26aa3f8c33e88cf11ba21bc9c08378a6ab4d4c9a851d990e61ff28bcc42d08a24d848bc91d920c2411c33e815707b2233447f8821267f05ec99f534b885e4d2a99cc337226d47668bc817b26c211348ec917322ee064484e842d0cfa232c47e881502864b06217842b258147668ec844d26720f6446688ff104245e40bd9378a3b345e40bd9361085a06448ec8147217a4d5485f51d987b210b48ec90bd217e19f42ce88cf03624df646e8824a3b30f64217842d0856476433e88cb119a23f447f8815104204ac0d883370b3a44f28ecc3d9085e10ac8ec859d03624df44105385908e0b029b8c28f26e20b049c1c83911fa21129c0c3371f614dfe47f889ea6fb23fc40b92c0a6f70f649bcc15703554d2623a80d8a67f16640d8517988a24d8499f906326c24cfc9a49178a6ef0564290537580ca134a9b9c73f09a54dc6217842d051e4da489d5349889a4d2499c936f919a23fc9b5c88926af16642405349a6c24cfc216842b26d64d2433e88cf11ba22849ab91caa693471c2c99348a6af164c9ab5349a692471a9b6c8cf24b214829b5c3d9089e4d8499f809b089210b427c91db23b20fa433e88cd11fe211c44482c1051e031c0128029088e19bc9b5913d1d721edc97583471a4204fc19b90bea6d715c42ba8480a6d30cdc128536789f215c29b2c0c726c7017406c5345885a233433e9344a6c34d748bb935f84be446a9aec27504b644ea9adc59109014d6639287a0a6af057c290533f885a4cfc9aac67d119a23fc444934ca6a700ec994533f88a241848bb83db08924cfc04d844d239e) (ReplayFast.packedGroup 6 0x112c835884d1bed0ff602980e310760f6427c8457089610b413a83fd20de1dfc33e88cd119e23fc46e882110de055c22f817b0aea06ba22fc15701323d6c1bc43fd82ae014c071883b07d20f6427c809908aa112c2248e1f102a05ec0c8855d08be25545bc8b73088e0ff43568b7688bf02642ba844b089214cc22f877f1ab628146a1844707fa1ab46aa445f88be431a40ac3d909f20fa404c80c9264e20544aa8b79088e4cd4358866f0ae6031c03284d30de612643d0853c902b09d41ec811b015a2ab222fd2c1102a117c0d7484d80aa06d441288dd0fda4b0a41dc0d50aea112c22483d9109a3fbc139815b10764d2a426c44b08aa15d442683d909f2112421682751eba05ec0c893610efe19f446688d111fe22bc41087fb26963d548f4c1471f193d761f48f8b02ae026c70f828b190a268c35884469c3f47c436f877f16f214cc6ad484d88ae114c22584491fd6479c833827702b60f649a7883b8ff61fd445788ff109a208416081b1051e05ec7c540e380a6115c225842d07d2038c41d906b20de09d41ec877f0cfa233c46e886f02ae114c225845720ce13e422a906d1c3a387c04c844906f20cd48f48f5d202d47a62258457066e40ea7adc33520760cdc80b816b027520ee07183e908a6112c224842d107647ac8f3877f07b609d433e88cb119a233c47e88ff11ba2054423886f1eb605ec0ab845308aa112c8f4844906f24c2c27f92c121854c2e19a8ec31d8202648a0833721863d760b58b7d12aa04f429c844701d21c948bb4f5b81320b0414780c7004a3d6c0a081470f4e430a7adc37906f60b5c7ad483b90763d728a2c25b22894316915886a9ebb112c8c94df781923d7241dc4f901c60fa4224842d04ea0f6441d867d119a23fc410884726be41842b88099018e00a499b933526a5210e9a88c849077112c3bf919681c7115c225842d1076038c7bd906b20de09dc3bf930b269520ee229844b085a3fac8f591e704ee1dfc985934e81c7112c22484f907b2038c151cfef04e64d2c3fd88af109a0b041478f8b02f6064442190c481c70f64225842d04ea20ec0bd819126c21dfc33e88cb119a233c46888fd11fe23744578815108e21bc3fd934b058a0b046fb8f8d028e081422a8457085e10ac1bc837b05920c541db8129066e038c15153619fe2210c863483b84ea0f6422a844b089210b47c58571051e20ec3bf867d119a23fc9c2483b87d220ec8f85355885e0292421c14707b209cc9aa934a85470bc442182a29eb70f6404c80c91eb60b04162828f043a088c0639107004a006401381f9015a1e9c8a0833721854d7e0bd937aa6bb0f640d5535397a232140d29351815a2de29a7c45308964d2c7f553418b7219ea99fc17b03554cee46e87eca67312b428e530f87c24aee247848b1a6d4a6e0a291db82fe475e2c181aca3a300f407951c787c2166c0da51bf8052111a8ded37f1111440646688ff1111418614782c080a7014c8af48398ffa21cc448934c901b1fa43f5c8ff1019044e42488ef0fd62212029d18700a6044c3c291808227014c41c811320c21dfc8805173a4260ca484ec30507c5044e84e80cb022501ee115803d00f60b14881c7eb11de2122880d06308b6474a830d06108b6473a84ed381107210bc8808fe3213a473a880d3811072014c217877f1fce474c84ec3d902b6427285ec11b156d427605285830ff24df40da48398226014c3bb859f09f214ec0a08839213a05ac8809061217a05f41ec9170a203167c3bb84f90a7605ac0a0877f07b2418c85f817d22e142e640a88fd101603ca84ec83900a61ddc089859f09f214ec0a0842f27023d347f180a50ff622bc42683d926a60b027a6c77f23153b9636b8490901f23bc40748398226032c41c4eb5841a0aaa70cc22b110b00f403d4839a702014c3bb81130b3e13e429b853b0282112421788391fc60f6405287fb115e2134160828f110a3ad404d84f90b3e15bc063849926e920e602987770226167c27c853b110a014c3bf93810136044c2cf877709f214ec0a08449085e10b41ec80cd1fce3d5c05287fb115e2344426867b05820b142dc828f043a088c0638e1922050d1e16883468227014c08988389053205422fc8fd103d044e0298113213a117c8e383d90b26057c88092f488bf1e148e5411388be4d8422680530eee3d348e7811302f645cc85c816b09fe14ec2ba882910db055c7aa4829a68220a2089c44d08a2417443680990892032477290b902d613fc09c802500660394063844702261ac40ab8a7e9dcb11342288ee520b946e62409101836a3d464488ef590e620a2772c147089203247a883d9013210bc216842b01be00f477a88ef101e03c416b835d05b204b487f8815009623f446588450cf60b0416285b9051e087477281fe9deb206477a4f4d88a2014c7a690610efe418a7a6c053085e10ac880817b032246e43bf90bd0b3a051c7aa882111fe205c7a651b9a2e642fa8bcc73f257545de337866d0e1145ce1ec814722e34b0489dc81511fa207c0d5510188be4d8402991010efe0f6c2ce913b02d64cea89dc05308be113c9b091010efe16748eb8eb307d20f6c27c8099089242f49b880c70052111c337913b06964cec19b916f815a31da880c4f922020fa41ec8157013211248b7816b027225545bc8025088e1ac4063516f9d72))) (q (ReplayFast.packedGroup 6 0x227428e539d80a249222eac1c30ba94e6e15188bca7330a8492f539788da01a414780c6a72b070401b491390d2244a9c9c67d086214829c8c16301494e3e277938d81be04b29c5c5f1080521ee46f887aa71300ec0505387898223f29c0c5ff0d954dee27a88eaa6f3014405b537784ee4cc29bac27725794dc6235840c8bab17542fd85b6a6db11b403480c6a5ef022420652c78fea4af602080a2a47f028c904c001017145c614a82509f5b1dbc1e68346922f0a74919491583162374482c00d016d240e32b829d0d5123fe2ff840e91fb016c20048f7a45a02e2477c0b9001e497a25cc6b7097123b60a19170811b126404648eb80824af2474c44b08f5238e13a8fac849f11bc12748dd812a4b1a46ac73525ed232639684b4849b025c1264253812e094a458c735241117e639a85f88beb1cd42fa45f78e6a17da12ac09704a9094604b825090eb025c91f433d85920cf2262c73709891d1e39887468f631ccc3d847af8e661eba097c095025d049e04a8126825b0254096412b812a04aa1ffc3f107fd100e1f8840290e718546c44129812a04a205dc09301750b7616382dc816b024c05a40bd812602f205bc093016d10061f884008143024405040a581220292053c091014d0926168824890d321d4434483790ea20da42dc8f710b521064398840906721cc419481390e6204a404c8731011125e47f8496886723fc219401791fe005a415c8ff105513de45884f68ccb238c33248b791c622da151c905054523164828902916b241445a4865920a2192457c8af122d21c64578870914f237448a489991ba22623efc8ef0fbd226e47788c4912f23bc44b487991de21e242ec8fd10b91f6e47e87da912723f446a488391fa229a375c8ed0dd5220647586ea90ff23a437546659192199227bc89b09ed125e449849688672204219485f910610ca42ec87f08650bc642f82f090b7217417847dd90b60bc200bc7dd002d1f7e3ef80168fb71f6c00b5323813a026c0cc523388ae024c91952d78e724b5a957c73d255d4ac639e92b0a5d3128497442af8e760aba955c32f25554a0e39e9282a513188c94452878e7a4a1a3d3c09d0f4d49a639d926895fb1ce457e526b8e7249aa936c73924d904ee04e813a826f027409b413d813a04f209fc09d027d104e1fa841288170fd4205521981364862063c09b018d1ee639d87b8869b0b441a6434b85a20d2a3ddc73b0f7504e604e8138894b0fdc25240af813202ba3a6c7390e991d2e39c874a8f7f1cec3df40eb85aa03aa174c2cf05d1183639e860ca4231cf490846118e7a1842304c73d0c11483e39e920e8c171cf4305460f8e7a183a208c3f5082110361fa840c8b6f0fe42db41c785a6071a905c73f2415133e39f84ce89af1cfc26b44d18e7e134226ac73f09a91bee37d9322915b237445652bd8122052c06f92bd014d4da63a2861ea6cb11ac223535189fa4d4246fc8af11bd4bce048865d04d64bca030c7ab0d51017e02f8060a6c317b4326406180c20c3a9afc6570d511fc643987f08ffb1ff4439889108f54d763c285208407163c0da41fb846a0c3a00fc203003e07ea9a9c18d061d4d4627d8708a69f003c039533ba2ee1b1a8f4c15b23d1207641f881c90c30bc443a8860902f23fc40b5293836a2096442933b1049227e949889ea697194c32885af0c214cde290909f913e23fc41081b49f8b012411b82029f0f427c7c381491f89427e0a2815d213d3eb613b8faca66b1fa43fac8ff0fe94c2e0f6823ea5a70fdc223521b80aa4b0a88fc27704ba447a8f8c05500e947be8b1877d22d93eb612f8faca3d70b4490d51e793ea28243e38a00a3c713e429c51e18eda1ef28a2c7850cf9418694286cc9fdf00ec11580a31f1f49841624c5798ae31143e38c5a9ebb12b40794f5b85ea0aaa70fd261058137de3d2828b19510d2616883cb0691350e0ad814702be3e3a5bbc97f13460adc4ce48a1885a10ac3c288a096e7165429048e785a20d22468cb79091a2dba467c56d079e4b4a269c73f07ee134a466d37d035522fe17b82aa909f0f64160442f91ee22fa1fec873109d038e00c842e80a7014c07183fc91434db433e486f895a2ac240ac22b24810ff622591608547239c37540e380a6114c225918f00a60ff407182a3089645141ec91e102be0fa43d291ef0f024cf45be43fd8546038c0298457089610b413a83d9102a05ec1fe90650f0a057c9c343fd902a112c0c883fd109b051c0af90c087fb20540bd8275089610b41fe867d119a23fc410935c90773c1c19b8f24902b09d422b844b085a10ac0ab881520ca1e1433e88cf11ba2284290859520dd20561ec827501321154225842d102a1414426883b0cfa233446788ff11ba211c4378379066a04fc0129061243121361ec8275089210b48f187850cfa233446788ff11ba211c43782c106f20a3c19a80c7004a04fa40ac3d904ea112c216842b102a20ee22583fc902b19f446788dd10de22841bc88150a4216548638337228d20568608337227d117e01381fc885f009c0fc42a381c6014c229844b085e10b415191dd1fd64c448f342a381c6014c22b844b085e10b41518f7b20ca4c4483542a380a6112c1ec84490546014c22580e304ea0f6414583e90f4a32241fec77f0f0a4792071c0e30b52014c071883b0aea0f641fe815708ae) (q (ReplayFast.packedGroup 6 0x1472a9cc88908f554de28e9259111a11f2a9ac4e9089a10caa44c097291154ce02d8402a77f097c14a82c1108e2114925922d277e520aa98c2c1108e21143fa922d0146000405a545f8286517aa97c14504ee0292a96c0a723b223829dec4ef27794ea625693a8aa571fec40380a3000202daa94c65d04a5549e13b80a2aa4b11e444487f529ab0104a6a440180aa1002a30c14301be03cc405922d24565182a91c019004a13fc0b5813d0f4e02bc29d83cb071a0922a90c2070c2e08b2a8fc1f903fa18d4472551d842e182aa8dc3090c195466282813a842300dc9868211061d545e3b28767088d54561988118877b0ef43d755138c2a22c2a88c019004e0802a87c29704a1543620c806311fd52a602185c32951542e3ab87aeaa130f4435c82aeaa0f1bbc379855b09a20c143de55058d661efaa81d2eb0f7536161d08a549aff1c9c52a4d7b9af630d46188615185d35ee6bf861b0c3235ea6bfcd850c2e35fa23bc44d08ee4adc2a7550188a211eca6280b8a9ff199c34b54fd8ec61ef2a7dc6d909214ca62749328a9f313e4a7bc46f088d53d6227847aa9e74e2ca78d4b511d152ce0ae94b3297d53be2c88476a9db1294a0054eb8caa1ddc34b52ed88724bb42b683d30f7553a60de820924bd539e3338692906b20d442a54e589f252baa71c4410d29538627f8538a9bf504c44454dda98a11e2a6dc599007a5346a688074a9b3476498054d7807653560ae80a0a9a700f4225859923e25346a5c8478a99f0cd4a66c4ff02794ee69dc87e6a997492c3fa80910cba09ac21980a5014604840038252a9931ce432554018d361a543b29400a98f4c7c07b40178372005aa62c8091121530e42e8886a767037c9d954c182fa02daa5fc59308f120ce41988d2a97b221c23b54bb807e505c47494b98fe222429f0c03b27c152de0dc81daa96b21e444554b3a5c60282a58d1bd0a4552be238856ea95b19ec88088e8a957223c23d54a98cf6489405154a789de10ca9efc03d27bd4b1e23d92c7111152960d182c0a9470afc05d94a1a45a2112a4fd3030589527614a922d24ba4924a4dc00f29055266282819ea92f199c3665495a69e076aa49c28f04a1511e1479446a92300fc9cf53f788aa4fdaa47c2231531217e32e825f0cf64bc442f548d80b6115c05b548b90125092a44c65d0865521e1568b4aa90b0a7405d54838cba097c92f54818cba497aa0cc13d283204e2a3fc01324bd492622e9248a8fb1df42ca8522a8f70c5c3a35479854248caa3bc309055551cea3980f2a8eb14ec29c87250eca1c22a39c00d00e951c606f9440879b1dbc1e687ba946b28d49bc546f89fe067c1e5813ca8db23143c3546b80b64e2c43e8809122d51a657a8670a867061c2be9432a8cf00f49cf5465a5b222aaa31c8df100d51860289428a8bf00f402880750fd21f9c40b922d285151760289434a76702541f8805b02fa005c9d9545b80e60b5c10e81f8a8b3084c2d981c6a8af042c26a48ab8cae19ea44ec4ef288215f4915889c9153051427a817f0aa222a4455881710f204a40068400a8ab204c452545387920d1aa28c2a5054e0c3a0c9c193032a0c3aa27c4a126e5513615b8beca73f47c402a845309824e7aa25c447027a1dc41a3544989f214daa23c17b018d505601d941523e151160f3803690d30cec43486eaa8870bd40cd544182fe13d409453e182aa4f82a1fc66124bd50f60328067061d4e2e22a938aa6a7063c9a9543b89de05f4094882903594b9e02892e6a76f13bc0be93b7025150e601381fea46b19741358253246a0292a1bd2270175502e1fa940aa86b061c2c19433a84a50c60d6942fa6fa2012a16c7e7245a5092a15c06d061d509622d9424a85305f496080b6a84f037c0795425830e02daa11c26f014d508605880d4a83f016c22b817d028a02dc91780a0a83b036c09f541b8cce491e04e9246a8330f2c1245417844e4902a0ac7e928271fd497c48ff88d623fa28dc57b0a35504614a81b92461503e2ff864ca81b0a0402580aea817199c9b2540990221fe2a03c26f01454fc639093f0a80b116c0c580baa80719aca00c6690e114ffe39582eca7fb100c14785ed0d954fee2608400a73319840dc9398a7f34d44384866b088d4fae04d84730da6199c2ed93eaa7ef198421953f58e0613429c0c66708d61b4c9c053f393fe01ca9eec45b27b94fc6192874ea7df00c40fe53ed864a0ba29f5c5d527c94fa63428446a7cf141c38453e58d264b4e3cb879126a24b4c38453e3879209229f0d2e701414cd699a80a0a7bf4b8403a53dd831602da9edd22d2739236635388d711b2492c43c8875001e100a477c7fb0fe620fc91688eea7b3003c05c53d7808606e4053923510e94f569e788010fea02929e9c22300f14ec69d880b8a55b176495653d18b5e182a9e7c29524654f3646082f0a7971264268539d88ba4e729e4c6670da61a529e3c72d14a94f16277812c821f133408753a989d24ea29e1d1d901414f0643b87e6a77f003c05a53bd81be4eee0a78128a77348b405b53b79036201405b53b581be04a29d9c801016d02f605e93b1a44e497a9d7c1b924bd4eb638185e8a75717fc20553a98aee1472923c46f248d4e9e0318036a74b1df433e53a3852a4e8440080b8a743492c049865d052a10cc00a925ea73f1f9c43b8400913b) (ReplayFast.packedGroup 6 0x58c2b23c5010ad959162ca964387c206d2b20c069006d588e42387f523723f5401d95d722594e3e16f823503f14de62cf8570a37346e482a805126f24e3ab0fc26d29154de69bc90af23724154b1190f5009659048d8939d053a201c402930326fa587c057814102d605a48ce916907b206d42ca91b2ac8346e482a86d7236646ac1f0822b2c4a044c1615623a3660f8401f82232372415402880730fde4c0cb1182c4a7e701449f9939ca71f464c228938f237241548c984512af348b4abc563da7be200a476c14d02fa0f644765637852a57b4b19d4a1057d58a60259636a6f346cc8dc905502fa0f840a188ed91da06aca179378ac430a5415f538fabda44b28dcd38f237242ba9c7d621028258a42ba816b02d246748b483d9036a4df444680cb2c6546e6b1081412c5215d406580ad23264e3c8b483d923714e3e0a0816f233a13bcb19803d01be2224448937f0fd6205c77a852101e24e3c0da877705ae0cd41ea83a6ac4358a42ba963d2c4209f4065916923260f6424088911dea56940da563f887e1b42b1ec0af00965882b1dc3d902be080ab1bc27d015d58a606591932c42012cb1b919d2c7602bc0a0816f22d20f64b1491b8ac77032c8c980ad04fa5694b1d859d236558ee8b483d92c7558de06591932c42164cb1b80ad04fa45a41ec815f2c770fa45ba563987b206d2b1bc0cb2c66222c97088911dea588402580af0282464c2c98071110a080c15c963582362ad2b19d2f5232557ee1ed95faaa1f1984a875631858a0b04115829723561b5c8d85621a1ea00fc11180cb23265884afe9186ac43032c8c9962121ea088c038846d00d2103cb188599185a2bb4107832d047558c68c985752b6558bea5c8480ac5b00fc8f855fd80aa57f2b15c30904755886b10848d2c5316648c955fdabfa23a2b13c09f01b1589614a912cac4343d424696212325588e12c912cac43088cad9561f84ae09f44279168ac3b033406491932c373f54b0cc59929bd585e0e38036908319840dc82630d4e210492f55e980d2223caf488df08621a8a354c6a90171585606f87eb01e1584e25684e0a37b46f42904a3580a228d2a6fd4df090130c62f88c308303015c0c080b6ac2315fc8d2560fa25a3f541339168ac1b1f2c69c445f8032117a354c80711be1aa2b05c0270bd6103aa0bc03f282d5826353884190822382b03c461082e5816031840eac0716bc3045335a66a01cab00c079101a03c2affc45100a211ecafed4b900ed4f069ef888aa483015492093c1271557ee3c08378abf33f54afbc25d22592d6e2608b5a816b05f40d88821103e205c91680bb016a10ac0068128abeb0c8417255f382be3d52af8c06911fd57be11781c103f157b614a80b8abd7177c2eb8708abd311b4447888711be220c2a9854f02f612ec0638413051e17b4355447f8af211faaf3c44f089a469aaf2c42708c2108aaf1c2c907722182af0c2072bbf16b42fc4c6b830e31aaaeec47300d2181420755db889e11f2214c09d0a120d0c21448fd88ae23f2aecc5df0bae4d42aebc25d0145575633394f923c2111aae9c9110f6157462ed828127914ff602d922d10ee4ff405c55cf83fa007c0e182e30e11522e1ec82c490fb4e1c02d948b10f94eee27793baa6bb057c2be84e926b957360ad80a6ab97097c32e95c988fa5506880867a91fb21dc916805b11fa02dc25d9540ab8f53a445855c588821a0429e55c380aa100aae0c76b2a0556fe24c95bd82161342addc6f1096d56e62ed869aab6f05749e1c52127862292adac5992b67568c240553baa760292a15c06b285556c602080a12b5f4b8c47454e182d65382977c08725dd56b60c8813eab570cdc63b55a984b644b2ad3c08902354d9697280a095a32b4453a4ae387ea4d92538c2d914e12b4656880ef15c556960ab9168ab4752e444255a180d211b420653ab88d64eaaacfc10726e5567618282f50231566e0ff8286885310a409e559980e2046aacbc05108a25342acac0192871564e20194b508f5564601881feab1f12ecac6c45711f9562e2288478ab1314bc392879eab0f15841e987bea773409482a85c320a531fe0b780ae966f134426c435f86d60dc41af8cf4966b2cdc6368b3506a22ce2636cb3706aa0d6c6364c6b80a24ee403b4bcd83160cdc5e64b37966e31ac1b38c7698eb561c6448c7506a231faac3d58718ee0d74636558786ae0da4635558584ea457a42fc09710bd041682f818b217504060828101006d560e22880b8ab03382c0288dbcaaff54046dc557d807e390aabdc225189155e6443847aaaef170c7e94915a45648b422d89149037206c446482d905a2062abac5d326a155ce02d9500aae3042401b556f8e7a1cec368556d8e5a0baaab5c051016955a63ab950b0f1223144874af195d62bb426e8af08dd71f8c375556788a202eaab2c5c3185d34a61ba835b1a51558e2bf847f889a11faab0c45108f551ee388947aaabf1f8c4844ba78c322e9aaaec8631201556e22084372ab31cf439d86c6aaaf014403b555580d6103aaa9c2c100a6554698194aaaa9f170c72152298582528491948dda4522372aa6c05f011d552e6198d7d0c363622a9ec4ad2a79552632b844f10b9551e44494beaa8b05ec25d8554a987530c23e554384ee19f2aa0c17b0add54fe4828128aa7b058ca6a953ba4b6)))) (q (q (ReplayFast.packedGroup 6 0xa9c0ca9218ae930f842c481b0ae8f025427794bf2a92221a0fdc23103f55d160b584ff0a7949de0ab81b48c03180493b50b9a8e2050c06f90b8ae8705fc27a8550ae834b64423573f87b2051c19b82c12ce62112b9ec3d9066e32fab9dc27d2df15ce60b5973789fe04eab9ac5dd0e115cce14b86a6ae630f141f1572f87c20b12aa0d5412ac55cb644988caae571e6c9a8572981360174024930cae4f01740348422a88b07dca2253ef803a4fbab92c2cf05a60802b91c1912e434864b8fc025027d5c762208696ae371cf439f80690825571634d95c50d315c6639e8412a87f06e4a1f57178d26110429b571589ea05fc0955713859e0b441d6571185aa0b4409e51f78b0e16748fb570f8ffa028ab86c48f0a754f9e28493e6ae17110434c52e3a5c6575ab84c88908fd5c1e3a284e4ae0b1e7429e5703a47a192ab80c72705d15bfe213840eadfb008401a81f8adf711c406356f985be007ab7bc4390d315bd621b8138ade71bbc37e85e6ade3104c21156ef8b5214eab76c17307495bae39f810b061d04c61d38131075d532639e94c8acef224c443406188b201826d6c5f10f5636b2a1dc7c32ced4ece22b93b2a853050ca1453b782924edaa1bc149287522a622988a8a743097c9d0541184b2504291fc451247d31b6150943690fb115c43e4c6b88b631aa1afc35f18d95ba622594bea95309e4a5453f7812e4fdab73c44f29dd22760a4889ca7af09749eb531181224c42046c73f0119280e18b8a02acfb49acb3e538788ae4e1aae6c03b2b99518601e9460821f01ac087449787e6125ab46c3172d1957be02495ee8f630ed43d8553388ae54caaf0c6172bc15456083951491ab185c46a56e588e206541e880c6ad170e54b45556d864655b26c2c7271b09175633685d4a5d31cfc97452ab8e3a4aaab71c5750a755b861fa8446adbf13fc57156dd87c20b02b6dc3c305615b6602482370bb61b64a7d808f0ca6167c90583310de61d3ab6bc79d2d995b562748550ada705ec09f52b7a56e154a517ca2f0d8d501ea0396bf8fea5afab68c047015d5b3e44394beab87112cae156cd89fe05b429e56cb801a20843f580f2ad93160c26084530aa15b1e2ed81fcad8b1bc438e86110c995b0e198874ead8352fc9719390ad7f2224ab056bd8b3206b2b5dc4610819551eab1881b28e1526e23484469223221c916888924960a54a4d95ec91ef1144aa385932496114412f829508fa5204443800f11ed0ef648883bcad73149c22356b780a25092b5ac4e90a415ace27896b18fca24043c456af888e02ce1fb80b29dcb1194772542d80a250b403a5471828651c2a39c2810d311fc698087f1102651cab56c599045656cab55c01100ed509e0a19426ad5300fc11195fcad4f1c7c3a553e3a6fe4b649f1851c80f31fb403c56a587e213a4229885cad471ea436356a180aa4fea9efd3df0fed5a7e01e9472a9b3162ca6a8163095a5362b4ec22304b2014401f941100ed5a6e14a845108f65404444800f2496520ab4cc451297d50463f3922d0fd2492ca085231852a48c2b4bc15528b958f6028963d24915a5624c84cea7c710c433d4913871a4f8a3d7c46908de1822367c3bb0ec20ce448987ae8d931b3c21c86c894075a34501947aa72b0fd40369394a7f7114c9fd46c58d821b142234f878eba1e226a1cd431f0d5a4e387861b25bb0c743a3443b888a10ec04d92dd05595a461e482a8ad1f190c57f568d8e220b72b45c31f05cf1c9c1735689865648f2b43c71b0e955a163ae833aad070f443df47b18f8a1d5c3d8568187920d32b3fc3c90d9959f6016801b2cf74fc457f81feacf3052405a56778eae0ed442887e3121624243d8857d0f1159d60c5896cace749749158251049a10c4009812cace31e2446288f2a86f1174a1b93988d531174354566f87a253f2b36c72d24e959ae190872b03de0baa02cc05700b2216a192c3250e420b9a9fec45727f959a60dc81d6accf440433e56618f3a1a5aa6ec26b014d4f5612e93d4a6ab0fd41fb959ea37346e47a394dd26aa033482a5355a9ba46e47a39355019e3f529aad12d052a46cc1f0825d0582211c42287f5245a05549aa9209014d597e16292610149592e107823cac3b0e5c1f454dda3265984b258fd529ba587482a847b1112221c3fa922d2c4a48fab25d61d20aa464cb30965f0dbe46e47a380992cce13fc0b5964b02f6061c3d391a500660394074846f25d61b8c2b9950d26e5592e8c996612c3a4154a6e964aaccf464cb30961d20aa5374857817d2c9744b414a964b2ccb02ecb31d4a1058158768dc961d1e8d59868dc8f4708a2587482a565fa33a464ca6e94bf11121fd49c88fd50dbe464ca5f91b91e8e032482a8887245a597cb28d3cf225957de0649054a9bb46e47a394dd20aa57dcb2854ddac4a5372b2fd1872a1a1b8aa6ed5f729ba3f52ad4c04905be08cc0fc54dda3723d1c02382572b5231fc8ce94dd0dc556a6ad49168a9bb464c22886df23723d1ca869187236648cc2c894dcacbb0afc18c82c0acb709b4427565982de58a2b2bc16b015d5956227805b053a02e4b29d22d110e23a2b28c0c91fa9593e0dc8874ac47010ca0351b9ac4646e4b26c07101b1592e1f091b2ac931e6c384537989f2118c9bc5623a3660f84b11912cac63088c13782c4ac47588c8dc8fd504ba) (q (ReplayFast.packedGroup 6 0x61c715988b1d212276256889ca75305649d4588f80824d929d3c2d305aa0fd49d3588582d66212c46c44b00aa4f04a5f588b8a0a04fac44cb7d06ba2d92042c16d310901fe03f80852619621e14180aea76f037c9db588589fe5c42b89c16f0f3a0a0cb8957f985a20b3cbfc98851a620d4468b588585a20b3c1ab836919f15fe616882cf19fe347c1ae8d4cac2f02b40bc460380d211b41fa809b2ff2103c97486032c2d620e2ec93f89e6f089c4424f359e6e3cd2ba9c06908da0fd404d84272ff2582cba9400b80160044aa45881903e06b2c3fc337224961f63bb9312b0f716c4305587987a64db2c3bc1591f9d61d69f78138b0e7046c53642e185c2177400f5871a5e2223ca5f5709a4b6148aabac5d92ae954d6a9a970886f31dfc1bc586f8322031aa57c505032252bac36d259111a52fa9bdc17f26f5507619a817b283961ae0dc97652a520a3c19a971fae3e031ac34d2e90f4d4f7e9ef95ccb0cf14140c88138a48300fc9204b7389de05245b95241844e49023c2c1650f0a148ac32c76b0ce1618e39382ecab93099432e85c32b916156c2a87f8b0b705ec9bd58598b8e16fcb585609919619eaa1fc6150c32076a5d0c6612c1250fa13cc27930b23e7213cc27930b52d7e5d08b2f03a22d7ac30c99f03a226b2c2fc6ff0f416176022815705b203c2c2dc2651f5d616613590d8b0af01040228f9ca2034404455581b84ca52da44dc61d1136222a40ec2693035049e40e8126b0ab49649d44de59bca378c1874fc7828e3f1a76ecedb1dba0c3ac29c52d0d31614633587bab09f12d459b584d8f3a5fbab24c55d09a11e563ca9648a3ef164c8fb584b96ea2e6c3e28b9cb09360ec8b04e4b82ba392ac23cd891b06186461958458e06179a095c1270256004c2188252b08714142b65707a93204f29ddc5972e0d24160be8905277561061c0813ead77018c20b96bab07f112c23c5079a0f2543482e583d81d212d2108c211042a0c3a638c2d918e15b862d38c8cabcb5794b70842291fb118c2cf88fcb07716748b64e1b9c2e386c3845839888214f2c1bc44f20f14d862dc9360a3c7167c8f154eda9c653b2c1ac419081960ce3ce8698b063061ca46582f86620452bdfc5ed2f7d60b69f8874f0e3a07fac15c3c70d9960a61e5819eb04f1cf439c8650ab630554ad85825859e0b4c0fc5823844e52dac10d23d0e9e1c7c29e581fa52a0282c0ec16d0f4d18060338600b0370cdca948013024d60663e08a02b02f142c22358158efe5e52c09d7db11be223ca7a4e3d8bfe4eacaaa86c7145e134437f87bc9c7738ec71e830eb02323940ff580f80c61042c06c6ff0f3d374e012840c9ba3374c6e8830eb01750ac2668412b0130b3c16883a4a81f1054a074f3789d23cda47ec4f911f9601e9f881feb00b1dfc9895803a496497ac00c7c11a715ffe20284d891df23bc05157fda7ce04fa9ecc0a30ff61fcc41f922d27b25202bfdc80310f24e1a08bc2f7022d5fe6034840cafef05745b957f5828a05fcba44b738efa2dcabf9caef091e2bb2bf8c7330e6a1a8abf7c4ff02da14eaa24c59f28911a96af087b10d495dae2c1976aa98f004c0db94c6afdb0574b5ac57d2d6959ce19b9672ae471414b9157eb89e22172bf4d35326d95f9e1fc81c3006d5f962c483e103655f8e0b8853e8cbf197c279885cafc3186c5d05441828a5102befc2df06655f769319526afb7113cbe844f781c2037c27b50e384de097487157d98eee5ea2bebc00f29015f560a780f2afa70a2c64957d18cae1a9abe7d3730ae552f622794bca7f7558ca5a93faaf9b19747de5321861e07ec990864aaf97083411e5767a20219fab8ac3c307c91ffe0a382d90ffd4c7e0db931e913f1e1444f535d828e5c544149766a13f15f49ae815f213d5f2643a93832f2144ee0bf913b28e15f1e0ab80f2af8b189420957c38cae115442e57c187b249da982d37d10951efe1e387be910305ac27f80af260a14f227bc4f711015efe14786c8af7b12c408d8ae8af771dc41a557b9882617fc21357b78c0e104abdac1472e2b0cdcb8a40ed81da075abd9c3d92f63213c9cb81b2a60b095c982534fa69e075abd7c2d903ad5eb613a948aaf57070c2db57a98cba097c33e57a787b25e42bd2c2972e7d5e8e10e81feaf435d7caf9579f866e051c5b2579d828e06d2bcdc3e10f561f52bccc5ff08255e5e13a87852f2b195c33e539384ea1e140af9392af271ecc3ba5791852e096c160578fad2623e646088f8af1b0a8c45e88d4af1722ec459578989d25b22bc3c7a90da15e161ce81fea8ef0c14a3b4f5b85ee3d6abc1c36914055e061f0859d03655dfe16782d303fd0b960f48321073a0b92bbec5f12e655dee23d9779a6560afabbbc2cf05a61bd438285e103fd5dd618482f702295dce181819aaee3096ca45576f883a023abb6c233045e0c3a3eec29105261f72bb5c4c12e855da615c82b517f5213e13a884eaecf05fcbae57658cba09949d7576387920aaab9fc25b2e7d5cce3309732aec3223c9ab575f85824e5e0bd9396806300c40fc575d828e3d52badc1952eb30a9c9b6571b88da5c6ababd2f1246d5d5613e9160aea74ba401b523784be48da9dac14327695d462779750913f06d444f8522a92b20c49709494aea3052428e574f804a05ac05f87a6ae9b040c07287a6ae97) (ReplayFast.packedGroup 6 0x1b8c36558c78fea4dd29ecc277052a4f62c62c4170921630e0008159001a3d72c60c1792a3162fe282809d29370fd4a4d5227a44e0952c5ec599016962ee1418c7e8fe3164c25687f0ad9f48b4b674905902e48b448258b9a45a4922c5bc2f730f562d614b825d2bfa0f8470f58b1a6060b029edd3db0fe562be42282c0b15b06442b858a98b2652fc444937f25b24e4abfbc27727221fec3fc92f124b24e9421897f6ae83097c14a93a52e825b72c53c58f2a79628e1f087f904074df410158958076029ac48c1692c515bee02e96fa8b67084c2d9860cb10b05f4a46578d8c6a1d32bc1c32b0e3a1d3a5b2c7cf2f0520d616e883504592cd639a85ad2f190d7e59a835f16ca2d541a98b5696cb0d941ac8b6486e32d741ac837116d15e8e33485b6822f0c2408b573da4925c4ea6284809feb05640aa8ff4a8730124a1c808e8abf157c2ac8446ae23128408480eaac831c7c3a755fd84ba4e42ad7c07f1d0555e6333912ea9e353c4ae1555780d211b4207543b844650eaa47c2ff05e648fca4785db048146fe04d8473237e4862a97d4f511125c3c92594a9800e21d2a47c2d3059e0a04a0680a9040150ee02894112aad4d8e11595fea47f0b4c167804b050207e27e2c14d16453aaea7a94c527393a6612e8e669ceb026c16982d507ea5902738c66729f1332614a8e6894d7037c00b483990ea0a5c091d383057d01fe03f8e991072048c6648e432e520fd473e95af107233240918e432e5210f45358277014a54bc0a097111c55048e091847501b229acb1187f5111239c472c865d29523a54a8688e91cf939c653588392c461fd444495631d2239c402e8471018e064471581451d3a4f5c72c4e7194d6588c3fd883f051e5d9472c4e659112221c3fa922d247d37766ed817d1bb9392e12f8de49c8f380c12e8e689c8311d406a4be58e2e50ec16e43e387c60a5c14e8e0c976f3b3414b8e62907311d409180d480ff2f9417e82f307d60b44167807f0f3a0ea40a08ea3176e29ac41c80a497cb2f943fa888910724bd47674e3ba6c648625f2ca6b00fe2edc5f24de7a6565b725f2c0a52c460504725827f31591ff63fe962287c7389414a8e6a80ff39c4091807f050a0bf417983e308ea33245f280d49993048c9a44be587b20b4c16882cf00925ca44ea89e306ba281434881ff011627b203fce7108ea048c5db82fd05e60f8c1ec92c91346036403f8c80977f2efc12e82731ca92efe17f82fd05e60c046f2825b1bcd2ede4be8a6b824637aa4bec25d1cb11f6e13f85db1f89048e0918ed10fb639744be80c91c1925f6225805b2af20b4416a9425016e3994c4a47db82460324768897d0fb65264b898e7d1c2638ac745844b00b64eda3edc97d05fe0bf409187db01920aa417983e3176e0a547058e0f0502096c1ec8a6a976f02645db8e4107b2270403f8cc4976f011c04c82d3059e0a040fc807d01162714986497d82461f6c0648ed1008e0bf41798bb712fa0f8c5df82ff05fa0aa41688eb31c2e39d4228829512225cf4a5f8e2f310a3aaa5dfc2d3059e112cc458e231c1e11ec444888f25b24c0c91b97ad0b725e8a5dbce471c9e62bc705497d808e1c1437a82d3059e09f410081f9046e17823edc12312fa1f6a535c0991902268c03f497d84b23b4417f82fd060239f40648e1305520a54c489233100e4c0c4be94990506065c5df497d85fa0bcc16783e31ce20f6415d8cb503a233223edc1231da23a6473e865d08961f6c4bdc0c91c251f6e12c81b9052a624402d80bc8247629c09180ad14d5048e23a80d7314e026416982d5314662c401b80c1017e390cc53809905a60b54c588037009e01a46e2957d05e60bfc11d822300ee1fa43f392e11056222cafe825917ca2edc04c82d305aa62a4c58803700d211d417982ff314e08ec5f5842112f60b445f3897d009e0bf418081b9296e0a5c3ed85b902464f2471d8eb72e9e5ba4a4758b185e60bfcc53823b31623712c59c26d04b23952c58d8b11c86096472c58b192fe088c72158a38152628ac56c2fd05e60b4416783eb0749628ec538a6b86020bcc08882ff0476390c6e2822331463a2c5359885028638aac54c2f305fe629c11d83011d32390c6e282710446044454c58a7813211d402598a7261a62a406b58ab87b25e7ac53d8a7005262b4c5558af88a2244447458ad887a0bf417983e3015a5c447158e71028e0f644aa58ab8132012c16982d5006e0bfc17982cf040207e412086390c7e2852c53c04b01320bfc17982d3059e0b5413e820103f2090431c863f314e285401b58a780960b3c169827d03f2080417f82f30482176c2dc9659314d62a60348e7d29a63712c53c47501ae01a473e8e991d16396422585932b9552660b49498b14b489cbb254ab88965d5ca5558a382b229aaa47c30105e60444a478dceb14311449db55fdabfa3972c4fc03d045657f2c4ec17d1515626e57281a514e962660568b48b12b57b405b817d1c51332616882cf18ba32fc6648cb5015a1a441ad9888b1170a54ab94ed181326252732c17b027e14147324e3985a20b5471c988b1da137e66fc9897910e5a62c4ac047274d624e402937d2d7b050cb5e4df9a45a48ac4824ddd82f60b4416a8ddb1bba061c09f85051bf1526617e830105a20b5409b94992e215afeb5f92f8b1230b4416a817b02fa))) (q (ReplayFast.packedGroup 6 0x65ec38285e105e61d34239809b05fe0904cc5848d1aca35ecad086ad0d6a111c90c85650e0d6636aa7828917dd662ecbd8e94b313234c8ec92bcb30f65ec7018edf330e375476a83e11fdd661e0668ec6b30b01fc6e586d51ba936f6c8c82ff05fa0bcc1808dd1044a36f2cc1c04b2efd660616882d509ce13bcad68e32b2ff0a5472c597d9c3a0a54730597b8dae56bac52c295314a4f3acbcc56907a6042c3de86ff09ad65de2b191e0b2eb36643e08d9ab2e705547ea597184be09dc7d744b787ee14ec25b495b972e256c5d5596fb2d64a2c36d86e308ca1b42cb6cc3b0a32314acb5c3c307d565a61e387bcb0ef0554c3b596582aa6592cb3c76d24a165967c4814f1f9d65560249954b2c748b44054b838cba5d0228ac51517056586829891122553e6e1388f9a9b5301046d4534fa69e0b12cafc469084144368868ff704e23e8a7cdc25f1f356576221843d006d656e329921f0c91306660c8245180d65663e09568b2af011c63f5955845e583a222c4450d31502621f86989ecf3d9c2cb8f589f1f5bdcb8585709b53058ca6a940901f52e7eaeb825d1f1d2cb614b926696572cac6d48ba296572e7c595861516592e7e30c861b173d58fe21a963e9afb24047c3422d863a08141164d698f9a1f0c5d94d658c2618346bd4b898b0e46325c2cb8917092e565cc8b950c362ca2439c8731af914566b285150a3235da6b2cd650a2e35a2ca9c1c30e116546ca8815f028e42a2ca8d1630292426abdbc2952e7d25961e2819a92b325644b24bb58f8e2ed2b83cb9917361f045ce4baf80da11acbdb4bad975a1f045d7495b8f9a2eb24acc95909be256ab07c1c103f947a68b181631f8142868f491609f8f42847e38f92a14305140ad90a0a3df583c8f79168ac1f1e043bf919c97072e045c58513170536969ca860a974f2eac5d38b2e9b0736940cb487390e6360a909c089242551b63e08c4697132c9c30d8b889b532ea430b8b3096672ccc30d8bb09b4b5c1c09b4c49989236a46d248e387820d1a367c8e32c1d0eee3ae83bb2a161b3c487825f28d958ae19692ef010e58aabeac03d095a5f52ca7c143310305f448a9880b29b48ac40f91d6a5cf00ec973594b888215cc3609576b29319bc2235947885654f2c86c6b526d9440688094f4ad97061ca1a96cb23ad61f6c3e944891332264c865945945e53f2ca1c74b24d61c6c349491188a2244423e5941998a64fe66987cb19bd625e9169896b27b492ca44829732770054a415939830e5212173c1e905cd64de3b587b8b26b1b542485253813611cc92954b18b2652c4a5f593386566082c98c71128f651b4479534f807e211c424882b25c24d3a0eec03f00e507660ee800703b1645e7b199171e313d8e11282231ec564be2e1919a9a9b44ac19b90ac9a2f345c1a88d4cb25b1c0c37e850ab04700fcc1158178dde1bf42f445b5806a071c38186fd0b6a605a6d1c3f53259313e0c3817d219d31266d18c490c2a313a6d1c61b0c32368ac96c461088d102697480370812043426a411980e20462c95c1d121e5606e18182f5047520cec0d8833246d37e62288df8b07f5234a62983ead5f1e4434087972d5d52f6aa494bcb25300ec9cf592780b650d2c92c4ad15ed648e88095dab24305643f8591f8ed66392c8ec18723ad63762cf8463092133f6392927499eb0a9c90c449d893a126c09e478fa5c2203cb4f433b8eba1e1caae833a8f17186c0e88b6485cf0c8417346e58f161b943c74bc9878a067a1b9cd0919fa15345e4436186e60d8467a58d988ce124267dc35306da0d9467d4dafb1b236bcc6e8d5cb2375094a629562b1bf637cc8cc223322f08ac87958df9e720894789511f84e6447ac6cc7a931bd18063e498d8846308c4300540f8dae503ab6fc09d2dbd42e601e90b8a7ef0fc49fb490388ba240ab27c2592c9d641e2eb9906af1b0cacbc642e1846a0b829e5c10b2795513e084944e9d8f01fc763555388ea554ac8ac6732aa55b6620d96d8a8970274a2552fba8564beaaf4c4592bd158560ab9614ac0300f4b0055cfaefe573aa3ac44128e94e8e12f93a2b2271dac22359118d6615b2a9dc58f2a754b9e97394d6a673162c99c5597807a162cacb590f88965b3c48b58cd88a26332c86c5772c25642e22d8093245a21740089424af870fc4be152318002001c9184905911224144435909807e4f4ac41c5d33105641e0e186052f45641605880d6a9a3164c01e94d0b207097c43a800723e1640611195b4b1ff0a74a8054d1889653423f8c03d0fe163f61408694b1f709c40ed52db91564b6c48b58f9945e0aa2c7bc5ff281663d63638a2f23c163ce1f0916caa87195caa155bb8e0656eac78c4151dc9521622e9484919b233440258ef80d60394206810b0f4d4f2e2ae93cab1db0c1415450e384ee438ac75d489226163a602180a2b1cf17c432b84550d4d5e16bc281fcb1cb1ae4abbc3d10f754736abb8f9c820b04148e658e38e464a3c2f4510d84de09dc88658e1895a3f3ac6fcdaf31be63763e498dcb1bf1f046ad58dd8f9e36cac6dc7c31a9563663e087c71a991c1e180870709a1635e1939714b1ab3f2c02d8f76b1a7115cb19d633017150ce0ac9432b0ab53540b198548d7f1afc10b987ab1a313a42bf953cb19f0f64b3258cd8afe11e4a5a9386b1970f740da58c988de) (q (ReplayFast.packedGroup 6 0x88c51c939d10021fd496c848f32823b7c72988ab181e398a51cc2c107aa0bf438080850f7628e47704be580a20bf438087bb05fe0bcc1808847108a4b64916939d2ad602e476e8ee102f610b422d93a51da64de47664b6585fa0bcc1f58e27010a56bc17e87010f760bfc15883e31473123cca0497bab5e581c4bd8a391c2656bcb038e7d010a0f8c17e87012b5e1eec36c82ff056248cc40393030582123c067828918d231843e58edf1ca662947364a39810a3b5c7108eb121e6399cb27883f100e245a4bdd5af2c0e01c40f5808500923774c12868d14725ddc0e482ff05fa0ac438086f505e60b44167863507ca1e844bd8b6517f232d465f8ccb199e0c5438b8c2496cb0b441678be506322d9465e8cc319e633bc1a8871118152d9618c82d1059e2d946768cc11976081c1ab871710692d9616882cf0f9e2d948b6835719652f965fb8c0316ca30124bdcbe5056e25ec73c829d1c1d2f9617e87010f760b441678be51ac234246b18d271aae30a418e870d184b0d74605c20710692f965f28c0b1aaa357c24786a10c023b82605c20505a20b3c47d8d051a460c5438b835d106923ee386822d0f8220dc47d92dc97cb0b441678c0b18223094613835d303128e60f58ddd0092609434685b904fa384c0428a391cd639a496d8e5c9473021451c8e071c061984a4e9608947366448dc49cf996e331466f8cdd19a60c4c5f2475f99ae317c66d868d0c2a33520f5c0852b5e08740f582f305fe09043af960714723a720f5c0850ebe0874ad787010dea0bfc17e82f3060218e432186d90f7638e411b81eb1dba3b846eb89cf07ca1e8473c83db0efe123c6b186011abd273e4e78e0726621fec98183e3057d273e025827d2e4907ae04295af0ebe18e432186450db238e416781eb08c2103ca88804f046e0bf438087bb043a0bcc4de8e231b72123c63383e5139d319e13e8ddb07c6498c9bb49cf9c4e388c38086f50f42383c1ed877f2ff2358c3e38d5e937b0a7422e963283d70874ad786d9010a1d7c30986390c8638e411b8e37091e195c17f82fd05620c0403787010f760f8c0e4821d05fa0bcc16782bf108e1fd496c867d03d60264025930d07d6272c4de8b65138107ae63381eb1cc639dc4e789d1261939de3e087c319cd398e70493311bb1319e16982cf0402319c63480390f82028c7044e39843a0bfc179823b2c0e28e417f82fd05e60c0476e8e511c4a3adcc528e6a9473384c51c8e7c9c6f388c51c8eb28ebf18b437d43b58116090202cc68f0f822812005c44f0cae232c44997f111a60ff4916829d1206492405d82c12cba0ed4005854b00b21d7cae94757889e195cbf8922d053a240c92480bb058259743ab83b50016152c02c95d29bbb0124bbf4d658b5a313645e88b50b9d30be02d98b8981f16e4cc14c098cba195c7354789a7060af219cc3392aba1e2251cc05b08ae0a74b19497b85a20b3c60782d1059e0d5c1b48c08810b65ec042897b147219cc36a807f330a523c7648ec51b7a39246178ea7282e1fbc625d3032e5d30be51c86d50ce601fc042897b291e3924cbd8dbd1d920bcc17f8241330a30bc01f8e6128763872617c2fd05e639d405583eb173f0f845f44a3992f60214cbd82ff05e62e7c76399851daa090451c822b1d6630bc7278ec7019639a401f943b1c4530be76f82ff05fa0bcc16982cf009607e473a8e6904fa0aa4711829507ca45a41ed8bf8973f65ec6258b9f00fe3b125cfcc4b12f665ec04282f305fe09045cf82f305fe09046de86f50e0a178c61780990842553c1fa8bef01564c3473a804f1c2631346e58e772afd3136abe95ff1d0530beaa78c2e98970bcc17f897b32f6090404287050dea1d34cc5848f091a35946de85e31af61accaa78c4d187a312c3e38ea29acb0bcc17f8241173f012cbbb4a3985fe0fec17986f50e9a090438282ff0c1a1bd424685e11af525ee0428ed132f625ec0588b9f1aca01fc7628ea732fa28e402d98d29acb02c4768804705a60b3c763807f1d4e65f402d845724663594b198807043a4c0c0fc884f2ea935960588ec532fa39241129632973f033c042497b92f60216ad786d51aca38e4042821d1bba38345cf8295057e211c42287f5249648b4cbf4b9f9c4e0f840208b9e9c1b39b41f082c52826211a6eec2ff05fa0bcc1808ddc810b359436a8e371c720bfc17e82f305a60c0416798e9009207e40ff85b9010a37767048ddb1bba0f849df8de4810b0bcc17e83eb1c1a02141454e29a4665284b6e4e0db31248da042c2fd05e60c047368e0d2fee0f847318085022a065cc4e8e28b1d365ec6b286d51c7263a48798e0b1bc2553ccc88e3eb1d365ec6b286d51c721bd438285e31d2a0894cc65531b1d2390a71cce031c463b7c66483e12a6205ec0be81871c7138de36a8d6532f638dc7018ed5330a388c6649264b32348dc46588d3245a49748ec997fa462549a73bc2951b7d38de7098dc500a265fc6fe93770ff61fcc9788e370cba399a71bd22b245a19f4cbf8ed9274a1dfc7658e77010a50a471b597f9bd665fc9324d659aca1b54ad7598f908e661e92593ae947301fc16982cf043a08947248049147207e26b2d5af330e65ec38286f505fe0bf4179874d0bc2359406682412eee36f41448bef17e6123caa78bed07d63b643e98be89acb033401080190dea) (ReplayFast.packedGroup 6 0x224c1fe888f12060b043e595da8203040408a4bfd8b0a0584c474bfb8cba09a48a24bf984ba52a4aeb4bb7884e568242cc7930e110ece16383b310b2273a5bbc32b0e992d961e391e0947339c4c28855e939f1c5c1b482dc92fb1c7cb61497b87424a3243dc32d2c56021c97781c90612280c30982408e431c849f6410d821a55c2420c46131891a7e2608431085a15fc42088ad0a9e1a7cab194b507fd210644695628ebf037ca1b47058542010c13188ee85ab0b4416a85052b591bd606f97d487c7122c26c42d3b30213a4760408587c6021437a807f05a6096473386d91cc10b4e37a807f05a60f8c87986d91c911bd616980850dea09c412f8e3e8deb0b4c04288411c9d0b4e042875f05a6523c03f86f50db237d412e8e608deb0f8c0428e991bf90b4e04282d3013e1bd2169c75f0e0a021412b82ff05fa0bcc1698301059e25ec31c887b040125ee042825705fe0bf417982d306020b3c0fc887b8096392c7014705810a095c17f82f304821c123afc08504ae0124c12823707c6021403f8e991d8a033c6fe43e3810a25f41f146f584ee391a1f1c61305fe0bf4179830107c61bd43af8de510f601fc730487b810a095c17f82f3019e09043828e3e8ebf1d7c12f80848ebf021412b82ff05e63b1c7278e030e0a033c12046f587c656bc37a8e3f1bc6033ca4746f58c260f8cad786d50df61d7c70386f52c0e03346f88ddb08aa17c402d938b10f65cca37ac61307c656bc36a875f1c0e0a5c6f08e0905e61bd43a682fd0e021eec042825705fe0aac16882cf048236dc00f822b0d16306460187c118091d7e30982f30dea1d3417e86d505fe0aac0678241291e39447298dbd052e1d1460143e3810a01fc3af83e304b239823afd8b301090f8e179875f05fa021412b82d1059e0fac1d3868b0c261d7c36a86fb05e60bfc0e4823d0dea1d341f1475f810a1d7c420c2591cd11d7e13880848e0b1c1437a82cf0bc2007a0f5c06908da5bfa088c48f1af10216ad781eb019a2104042875f2b5e044436c8ed71dc20bcc37a874d05fa1c043dd86fb05fe375c120822b12f612243a28bf318b2310c34787c318ad25ee4e78d7a90830214ad781110db21bec4bd81ea8ebf0bf404295af02221b6437d81eb05fe0bcc18080cb019a21043af8eb1282a37423afc2f305fe56bc08886d903d60334120848d05fa0fac37a874d010a1bec16882cf1af61a3434583a718ea0aac72a82970ebd273e3468bea8c4349c462b87c50f9e1f446cf41118222273c75986211c0656bc0f580cd282a37524e7c6210222380c0428edb03d639d401c8edf07c2028c3fd930305820a5c734497b891a555a420cdfd05fe0bcc066848d1b6e0904aab822b186237c2088c6212b5e021438082ff05fa0bcc18082ab1812123c0888e071bca0a5c3dd83eb1c120f84b6e8cd1198e211c3e19344822307acad780cd1b8a21040f595af091a0bf404282ff0556033460487010e0a19c4310846705e60c049bb87fb0fe61fe4978930326fa19ec2dc83eb12f63b841f0811115c125ee17982fd07d6024404d8301139e08744bd844709ce13e427f97c303364db47578eb92fea38ba4e7c2bf052e38324bdc02116ee5dfc1444841ab5e123424780851812210498897f70e021bd43cf82f305fa0fac3dd82ff05560b3c7708e6d052e05749eb89ce908307acad78085019a373c5db93770ff64c0cb6e8ece8c4356bc06581ea8bc71f0450443e3891a35ea0f5c2ff05fa021415895af0dea0bcc180862112f6184c1f181eb0bc62fe476e45e3ab5e18844bd88412c0e28e4a358e7c83d70214ad781eb0c4225ec420960714720f8c2f180cf0ce6184c38286f50bc239f46ee85f116c9178e17f82fd0562178c6ee85b9019e381ccc88e6a8bc719cc30987050dea178c72882250b862ff251cd5af0c422104b03897b03d60bfc17e80850562385c1f180851c4a17c45ff8c63044a382c6ee85b90d1a388cc73946511ad2106310897b0c2607ac17f82fd010a0ac4ad787010dea0bcc4208a391c4636e411587bb0e9a389c1f18c070ebe300c24487c717f528e6420862112f6184c17f82fd010a0ac4ad786f505e60c04605822b00a226f476e874d07c628e2605c8410c4225ec30982ff05fa021415895af0dea0bcc6eb8dd5053a2fe63a68a39891a1d7a420c62112f602144208e13147237125f2c6570cf6232c469922d23b2492400080a2947308ac02889bd1c0e0f8c93248418c4225ec30980850ce607ac17f82fd05621c1437a88410bc2660a420c613010a36f470988410b863944ac089bc9083021433986130dea1c142f18dbd07c62ff2310ce132b5e021417f87050c221bec36c86210bda07ac51c8ed11bba2d9476d8cc91c06393c22e88411cd12d960428e9d053a117432b86a711ae1fd4a988dea9473371404295af0df61b640f58a391d3925eead7848d12f528e6028829d137a2f941608223273a200440387f525b2237c9988a3907c2394a51cca390cae240c5b28e092682660a5b2c7c52f2928e676f8e0307b6012c8b4827d304925ee17e8701010a1eec4bd82ff056256bc179830114723b5c7108dd11db20a749ce880726060b04247993e94732d94ad786d905fa02140f582ff05620f8c51c8dd71bb237546df949d17ef2114b6e4a398db20bf438080850f762f9416082bf07aa))))) (q (q (q (ReplayFast.packedGroup 6 0xc6415b8d8719be1ad415c8c990d1e123c36f456b8f1636441a883651a56326448982b719bd12de15b8d2b1226337a243c71d2f190c6618c85ad040e074438c82dd10a2215445d88b711aa17e42e582b70cae115415c935f2e5a19f2201c4f90a750d6ec899502862f50f406341a5896e0c5c1e3923907d20e641cb837f1c2e1cec04283eb064e15ac04c828304fa121c36f86b90d5e06942ba835b02764bac57191bf0b5216ac3d9853d0166129c39488b508060004493895f123e047c80a805b2149249e87590851c1e409245ad04d237220d6892917f314a43b2201c4811112221c40b922d2372100c4af88350286405241ac451016e047c269c9112119100e842942920490d6e2ac8b64834b0fa42b58283078e385c1cb8317096e09f405584870dc61b7c35b86af0d721acc34e809907d60cac193831105f248e41a789270c6e134c494843d16ca53e441a80d7018e4db402788b5034a163c1ad41a5834a47942cd835a834b00f403a8a390fce4b8443b888b09024c740d2844b080624dc54a4a3994f62a02495c223165122d61ad8f670b1616347af48358c2601c41ad88b5106a06944958be0916b137453d81a515210d6e581835b160222d4551435b97be0d6c5dc493786b62a0a495cbbd06b62f8a494c6b7078e0fac19582f9247215bc975996907ee1bbcc2744d38d5e65dc9758ae309a5249e36f86af0d7202641e383eb064e48e4493997725d646fc014808f01ad249e1e383eb065648e4578448781320f1c1f5832b05f248e4246848f090e24ac49387bb0dfe1db43b589290add249e1e3923907d60be4193832b01321234247892b124e158c57849278dae1acc24692eb07da35ec87989271242074449b495f9292253c0e8895e92572d94cb487bf0dfe1dac57184d715e115ae1e383eb064e12dc91c856b091a24ac51c8b6532d21efc3b586b925d646fc0148021011e034251cc3c7247212dc1f582f9064e0cac2b5848d125628e42b1848f15e128e651c843f2b8128e624784870ade318c1fb89289257008c00d808f254924a66d193728ad70f1c1f582f7096e036406a856b0f7e0aacb7d456b8d7238ea25bc3e9072e0dfc1e383eb05f24b3c25b856b1b062f24019856725d515ae25b86b9078e0fac96782f924720fa41cc839706fe15ac3de85670ac25c8c975853b123a23e60ac8143215120d65d48b3117462c845b087558e32074441a475382aa050c7c4456b8d6e1abc3d98429033512de1e383eb065648e41f48399072e1efc3dd95870ad6159c2b486ef096e1362374cad909ba2b5a2b5c76b0eda0f1c1f592cf0f7e15ac223431787d20dfc1e39239062e2b743a98ad4862f0f1c91c83170f7663943de83e907320e5c1bf834f1c2e0fac18883270d661a74567892b14e62b7c4948abf15b62a7410286190eaa2b6471287cd0dd251ec47c85f68eab1abc2af431787d20dfc1e38e170eaa0c5c567475587d20dfc1e38755091e4a8c49585ab0b5228e43d986de8eab1dac3b687550dfa0fa41cc839706fe0d3c1e38e1712520fac17b832715a6388c7128e2716d538967128ada9c4f1d541f48399072e0dfc1a783c71c2e388c5398e25953a2b3c56f86190e221f3428b96710e8d388e1f4837f15b129ee53d84dd14f92c8610382091641388636f86db091a193a569c6b32a0a526c3084a89816617746ab48b5840e1cd446a88c32bc603fc56988d5117a22d42d6861703a21c642e7435b91aa22f44298a890e32074416e835b14d1385e18f839107c9384e24486370839383ec429963284d085e36382170d9938362d9860d07f200da482c451120a11f2705c6670da61b1a704d19d325e43ba703c3db04b65f22701c3d902b6597a6f8c277052a4f6432e800700024ec2373c46308c2460a2e8c26f04b23eba2e6c5cd0dce17426f2c2952255378e14a829d225d37860678caf995e438c7dd82591f4d32be8718f9a995b32b46574ddb8cce11ccaac80b326a2494a6ebcdb724a537569a196229ba3223c2404dcf9b2e36643e78d489b7b4b94b114db98da653fa008d22d0cae217400892489b430a54933440b8e7e1cf420545818e8a16042714d9f8db2118420a84909a9f549c91792489963367c6d087cf1a9d067e17c82f5033d32b66568c890f82321a656c7c90f8a32b2657ccb119161f3c6574db789f6110c21b98829aaf0c7c19381fe9aab048442e4cf3887e0a0c66e869699df50649394ced99ba09fca0444af8e4a12ba2f1c281064a3eb42f18a0099bb1e4c3cc80b299af1b5434b451b89d21df428d4cd587b2164c5ba4cd1b31e0afa5ffc25917fd333e111803f27e5332ea8b935899930c0c17a8240998b1594ade4cc38f56018435584310bda153c25d980e9983199c36a9942997f4dfc21994eb0a4132f62828138997711bc8b24be584ee2f9265bc553051e1ea43664cb580c61064047486590ca5a12659c4272bb931a624f85630a15319eb29948c98c7118c2234c05841a30141204c5f82da5332618c4c7082530962318501088d1216242853a98331b642ec88590d2d303e24f95ea9817131c2d24b7f97662dec5bf87c716e92ece6058bb30f962e62605c7c90fa62e72604c099008e1022603c45b053a1eac3554c0585ea0ac2036c06d0c0e103a601c6d50d992ffe14b8ba08247048cb2748cb853a232c46992f10016) (q (ReplayFast.packedGroup 6 0x4aa4c2387af250e111c2ab840c92531a2c0f88547116a176c342892915a52a460bc8b871503055c8f448b59522012c5408ad5116a3f3256ac04b1bd52a0654881f70aea045c01c877715aa22d47488a811d1522d634581f10a8e23cc2eb85db0d0a22d455f860915a52b568c68a81231d2b4eca19846957f119454ec217250e1b1a548c04b00924d222a3c54703ee045c02580210072006c2ed86850eee2a4454e8abf1bfa37fc7f68acf984a118ca8b95ea957f46442ba8463088e3fd427393c2953b045c2ed919a952307dc08b8049009600e42ed877723223d145488ecb23e622d4a3391c4916b006c00c86851b46118445a4a918aea3f4c8d18a8189d256da0fbc1170096176c34581f715023f4c8c898d909221184232919b235a414c8c294d5185e1fca540c1f70a8f045c02585db1fa653648cd444991e61a143458929089115162a285471add112623786c6880f15ec9e141f78bb61a143459943022e12c40fb81f10096176c34598470892101c03f8d67095a3f3c49491990afe113468580ef311d24a639e80210036175c2ed86850f5e111ca8b88c58a0257aa45ac8b508191e4628195ea880f12c48c684ad1acd045e34581f1118a24a420398470e7a175c39185db15021124ad7935100361a1401084470f5e2a7408b4449892211842329602822f1a2c0f888c51252101cc23873d1502012400d85d70bb61a1439195af26a2045c5718abe822f045c306440788922314024804b0d16101cc6e80d2880f1e4439e8a81118a008400d85d70d0a1c8c3458407088e1244ad79350880f2a443c889291502231402485db080e11ac55fd3d1022f045c5784a918f22112447980490096175c2ed86850d161834b01821708ca034a3c8c5db0f2201248d18f4528ce46123c8ca81089223143c88049009600642ed840f082211ac21b84610e7e56bcaf584990a7205047e990531e8a46b49ed93889507378c82b4a818bb61a1434599430d16176c2eb81f1118a008400d86852d722a045418a910a5e149c3c898470e7a00742eb85db153a1294ad795ea953b101ca8d84d495071ebc9359846950314cc462879d0096176c3458a83003a2a0254ac5270a665062548c5330042006c34296b9118a1e740f8804b003a176c345846108ca580c935984715022a0e7e38b86950314cc293879d28311126462802100361a14345844931b2119cb5c44498bb649ac462879d03e21a2c540847308e211b4b01984708912a062ed926b118a07c4010801b0bae1a14391868b088e56bc9a8873d308e3a5a53dc27322d911262ed804b1fa646bc22491a323222ff48b348c58d161c8c34886850bb6006c0258049118a00642eb95e5086e22d49a8873d2de128e66538cab0f8e327a4dec46708da1082494c5db0d0a1a2cca148c58f3a0b4417982fd125223145df83e51b8237646df8dbb07b656aa494c4ff2bc923ce2ed86910d1623cc0248909918a3712479c8f30ec61cec0fb80490042006c2eb85db0d0a1a4439195eb12124a9c494850716ca4d4494287a3074a012c0b949378092012c2ed8fd91fa623c47714929888e2b8c232842092131ceccb38c2532be111a479c8f30ec61cec2eb85db0d0a1c8c34587bd05fa2424af548f38ec6008400d85d70d0a1c8c2af892908de1edcc9a95af11e524a6342802100361d8c39d80490096006415782fd2dca57ac61280d2924f4aa417a82ae92134a9c024804b1212249c3b1801911e60f4c67a80d2924f008400d8465088e478448fc3030c1a28ba484c01b003211ac206849f281523cea7e802100361cec3dd996729ed23c6345822b03e21a14348966103ee30342588c3b01de2cbc1cd83e118452316038948f1bd60bfc03882f30482396474a825d04562fc245ac73f0ece303a328c0870ca1225622d84e9274521ee13b89bd053a0004bee48638ec61c6c3d04853864e4a2a3f1c395063e5c52372c3c32665002e00597948ad71c742f04517939a1f3c4e544b78a0a11c4c5644b38e5249d21b5c7e311290c6e085964885cf197466842e5891e1b8a121c0c30551023669e808d1a1e2bcc1b58c9904860d3c1738d9106de0d5c5c68d2b14aa0b943778c39056e514c66f42e79b0a0b9c5c68c3906aa12da121c36b193202346878af31b1e35e4121839f278e0c6a121c36b1932363c0468d0f048623cc4628d3d1af21f4c6c8870d22da0e141ce8d2b171a145c7c3436b95e6363c0468d0f048623cc46288f110c634f46bc87d306d612cc6c8870d22da15ac5c683871a560ec43ae927b04be1e1a2b5c5170dca0ae433b8c392cd63602259cd8510a50dae1b6836b1b2236145c6424395e634f46bc87d3048630e445a82b91931090e26e82431add02366c78d79011a0c6e26f8d6a8487021c121408d9b1e34f46bc8af30fa615ac26e8d6f020e51ec48f8711063602343f189090352163c5c684b325de364461c8f8722da0ae4695838b193102363098a1d05ba07241128c39065a592c046456b9a7a35e42b5885383522e322b5cd8f06361c4448f88f310a60b740e48af305ae1f4c43d8c390ad607346c68d8119321a340568288923f0d9c1b48b8d1b2212ce26f8d6b09ba14d439284b2916b137cb498d6b1b0207ccab642e7873e0b9a2fcc1e92be912ce25984991add15ae68781d11b1e186c3c58d910ad6280c3e98d791b1a) (ReplayFast.packedGroup 6 0x337417b830314960f943e489f694a30fd430983f90a26267c49c8c0514a2182436a86b31266107450e4a5192660fd45278a510c361f345208a111c2628aa602c939133e144c3098933180a293c5ef8a5113261f04193928b14a530161fc83f50c120fe41fa92af0d66265c4cc87c1133524e630983f907ea24e430682f725bd29364cc87c5133524e6289861315fa24e2514c43f07f210d41fa891e933f184c28983f907ea293430682f717c6267a0f6c1ed0479144e2898613087e650c289899f933e295a50fc32f17c5267e3a289328c331cec3b180b28a27267c28986130c3250249408c0f091a32fa50bca010c2a27da30cca170a26267c2f6861312661a3c13f86190e82185450f8c0f149212243e786e1148e27da30cc513133e184c5148619197e303a4e7c313139d291ec6b8a072c7d28a650b827f0d1e144c4cf89330daa33441ed8a292d1e303a514ca292d1e2982514c48912665a3c51b8a010f86281c5324a1f8c2a28a43e68a48942f184c289823f133e18640458c0e941f10fc21a89ad90a60c9ccb586d08c335a3c289c99f0c2600d401083f5135a1a3c50b86170c32291c50788e52d4e07fc20e8617143e283c524843d091228a429b82250a2643ba50bc61307ea2624246841c935b267c0428613006a0084a0481fd135a285c4c88615132e1ce447292a919ba260c19581d5130e0d948724a178c26185c30c8a4725520cac15c89f6935b26b430b897e933f1a344cf861318721a2c49983f5180a335c30c8a170842022449f4cd792661d144cb4c05891a123c50b8999132e1f344c74a178c32285a4cfc68b12664aac4cf86d519ae184c65f8c0499af184c4998a1d197f0fd40458420980b285c50d87cf10a627b250eca1714361f0450e499fa5561a2c346861312661b84679899f19ae097465f499f8c2624cc06780cb047e267c6028cbf0a2e0a5c54145178a2e2702679c9b9136e269c3e68489135533be5f0899899af0fd47e585f11fad33461fa915f0be245aa65fc3f5224617c48974c3987f200d4010951f185f1c742f34c0f941e185450b4c0394ae293430c899497fb46b489582a120a52f8e21f92a90e9a1c743494bdf97be29425f0c9870f9e265a5efca4f0f9e27e25dfc9ed142e1f3c50d4bbd8b2a16748c64ba994b6295c3e789fc942b28cc52d87cd14ad24d631d8a14926724d47ec893317523d2a499c3f51266462a5dcc4571be12db621f8cdd19ad2c0e12d8fbe903b205c925881c941b0cdc095493392662ee4ad89196926724cc245848f1429282e193996a9267282c2c789332341282e506848d146524ce21e8021005210d4499841b0922282cb47808f12fa4b5c29b4a0b9606285c26e8a0a92670fdc1fa8b6d177a285c49984dd2b3e282a5dec02100522bf457f808e96db12345b64bb9926a3f625d4c3f5282a462a5d3d4471ea92e8e107861096c3176c1424b31887a00cc4aa837519de28124cfc43f087a00d401083e92c5209f41c9838107365bf4100832707d60c1c17e83c719921dd42ee80b2926b2cc48cb80cf1662465c49a80cb20b124d67a583f52316115c21e8033007a517c8598a3502f604e40b591a1023612c4256893486a70d4c4d1835913a90d4e1a98351133d2cc65988b6122da0fa41ec8ba322da02b40ab89549747268c5b5c25b22612d861fa918b08960084c5d9887234205a42c994bf2166222c48292e120b2032490d8f4a96630fd48c5844b07de46cc598847b1112222c9708b6102de05a48d090b309de63aa5b0c3f516c2462a598c47516621b7c34e86e316d645b25c6c73d060e0c2c39d931896d70d3c1ec83e913da4a74322862b0c8227dc4c389f914025e3c46a4b3180fe2dac5988ea519e52db6044893c96d72cc41fa918b2366112c23d888b25c22dac5b0d62916c243e482c80c92c5a3d2a5b5c0ad136a097c8984b6187ea462cb1490f9314a44c2598d16d07d20f644fe4b218eb62cd2581d35512652c064aa89e306c6281256fc4710136140cca44adb85f24b1256cc06330692b5e43e8fdc95ab51e47da4ad3b1120d441b48b6c959f027427f940a937b1bccc2f493789de053c99c4929895a162c2704909ac9e3ee2479c4b1094923c633384651805151e229805b030e02dc241d42f1ea91126955951e880f32fc444437189a262fc9b941f786e22cf208bc5db1fa500e602585db080e3f4c20381170096176c7fa81f70bb6101c08b84491d2a0124010801b0d0a1ddc8cd8e97235e535401c87f9137a49642239517265257ac28091a28893101c02485db1e8900e62ed8e9500721ddc82980a10ff24f6c92c91ad265211248d144078a8e07dc241854700361a14010844709ce24a44798909022e012401c877702aa23c47a084071e8523c608b87230042006ca8b87a311e224a2484c117009207c402580210036176c34286910d16118c223850502aa24dc4848ace926f1cf439c8173174d23ce2a3804b15aa23cc6f78ace91e71a2c2ed89290a8e23cc0258fd1126e119423096031fae36b47e549378e46045c010801b2a2e24dc3d14929809624a47ec4acf8042006c3428ace9253151c010801b0d0a24a461284632a2e3a8c75295ea9253045c8d488b5b0aa46823d7cabf0c11151e0fb80490bb6109a0fbc1f10042006c00c85d70bb61a1434581f70a8e22d449482f305fe))) (q (ReplayFast.packedGroup 6 0x10f40198385073a255409e8145215908b60f9863903da0874289893313460acc4e089fd010a08b474b8cdd2812281461c8a010f9a1f044fa8989141108b64d189fd010a0acc4e086d3043a08f4156822d0446174412c82bd81923c82116ce4519ba24d4a0441f38c7207b410e81f3134608b411e82bd04da096c86c423d806a0084b63422d8c7207cc4d18513127107ce2f181f3050903fe1dc88b701fe0bc20f9c6390f12281411e85e303da144c3398933087e07240f989f70d26173445c8837141e27044ec8a010f9a08b44fa8071091e03624ecc43f0f1208f40f9869311ca18a44ec4a0f8a2607243398639047a07cc4fb85cd116622ec21f87890d2628140f68933120e27e446a869d13b2459c47286e10f02280402c919b0f9a5a0c2cf89f493b318e411e81f313ee07b428981c90ce617344fc88b9106e1e2421f8693043a0fd436c93f11402193c18e952100e2107a483c3f907ea1ad4908423d8bc607b410e803500424a640f6821d126610fc01a8021120e07fc11e868d32862ea2483c2850bc718e44fe863903da24cc48385e313a926fe8b0987f214d241e34689f70d1e0a040e8890721c9178e31c868f140a1a344fb8713050207b4289893307ea0c942f18a0100b2278c3e682c90eba27d44df83d30ac22484cbc95050d3a1b4c4f889f9166a461426191a2937f278c21e803312e604fc0568b0112aa26be08f909a933761840e681cf13b1266618f82ea932f27b44cb863b175124d649a89978c6e18d45df4935926a2ea24c9c9af14c21f4c51d498b887e0fe434b869304fe30ba4c4c6b9091e1b824c2c9b913be1a3413f992b149108f601a80210bb607fa0f6c639047a07b44c389fd130719144f6498194ca1f145304949818e1f8a02cca01141201644fe492387a60aba490c933140a28043e087cd1412561c4fa4907940a02b45808b310bc627523f1ca831bc60a5c81b47898d1e18f64fe863987c224ca15ed11904b2439211ec1ed126610fc21e83f7047a0c9c31e82bd07ca0c1c17e83c707821dd495686930c8a190c50e42bd83da08f431e863904ae0f5421e83ef00660fd413f839706fe04f43c490eb21b242145058097120e43dc14b866108aa0af44df894d1aaa21123c4c03303da08f431e863906fe10f41cb813d05061e247d787e32119241e21f84350da61b2c31386928fc70c9c014843507d665ac0a283c5128e031c0be90368f131f8c0f6823d0c7a18e41bf828304ae0c9c1ea843f087a0fdc014843507d665ac17e83c7078a1dd406392ad0d261b4c3c48fd71b42415a3c4d64f052e1e223f1c23d064e194618383ea8c7310fc34b8639281118f611e832703da00d401087e307ca0e6c1ca8399310e18f404286d30d1633741008ea11c8a37bc5968e5a8c7b18f421f86950bb618fc313890719ba0bfc72c8e43047609643288922920f391472d8259136918f621f86430c7a1a523f1c30705fa1a8211ec1ed07f200d401083f5047a1f8c4ca80850da61a3c345897f132207f4b45898303aa391466e83e5060618444c047e3847a1e3617d82f30d4333741f4423d9266266411e89970f82266c9458329124108f60f689951332144c339843f0c5218d419589930d3226442d687130b9222dc483823d13020f9211ec32b069e0e5c1bf8949130a1d743c685192c82262a0f6c1ed047a1f8c4c483d50d4126264998ba9143e26523f1c23d03da144c74a8e97126633748b383db0d43265419389fc847b144c74a8e97126608f43508cdd0d1e459c4c483db13451a8611e81ed0d420cb43f18940940f1f344fa49af8f9e1f4451b47e3926608f40f686a1065e0cb449f87cf125d1a860f6893319de0cc4490423d83da24cc1958327132e08f44cc87c1133606940f68327063e144c01a802112fe07e48798259225508f6347898912fd07b63f185131d2a3a5c49981ed19ba459c1ed823d0d1e26244bf89a3135e291cc6b8a07235a267435089ba9313144c74a8e9719ba24e68b3825b225508f649985131d2a3a5c66e916707b627f42899167087a00cc1f283c5078204fc6a689e883db1f8c499843f047a2f8c34b869317520fac18181ed130108f63f18939047a283c49c823d0daa24cc1f08cbf13d908f64c485131d2a3a5c499843f087a0fdc1f08a1107d20fac18183c1047a1dd4af58cec942324cc5048a050f824b7c50049898a2646b4499898910a60f844e082972255267e9ea912a93130f4475a4981932600a421a83c3078e0f144c0899b2c7e031c3508a8292731f8c2898933005210d41f0898707d64a2ccb583c52c7e26040638bfc8fc724cc1fc83f50bda1824957860d05ee0c0c3f189950d6629341f58a4a8fc717b42898e951d2e24cc66e8c0f22ce0f6c525451387f20fd43098513133e24e4528868f145629043f1861b14224abc4c44a2b87f20fd452789b70c124abc35a89970566272a3f1c99f14a21a2c34780850a26184c21f83f9006a0084017843507ea290430d87e30e761d8c9698cdd251a08045158a538d661822515c993011608fa3f1c68b0d1e02144998a530f921f1c5258c0f132628ac3f184892c7e1b823f1c327006a00843f182012f95303e1fc83f50e7a183466e8c0585ee49ba529c3f907ea294c957899a94970fe41fa89f9255e261a520c68b010a24cc1fc83f514821cf4304860d0d66) (q (ReplayFast.packedGroup 6 0xbc49983f907ea18f43048bbd0dae18443dd98171c4118264d5898f0566271a2e6cadb126610f41fb843507ea4a2c1f5863d078a123cbe785a68a272b6c1f48391126610f41fb843507ea0e640d2863d091e144c1f583c52f9e16a2289c399034a0ca44a1893f0f8225020f9c391126610f401983e903e658741bf8399027a1d4c4b489670f8206944b541f38a2665ac19382fb120e00bc02c839107d202144998035004207cc9c789b70b9a26e43e687c1135626ec35c98e50dbe1224c0b864e8b9b0fe41fb86288a2700bc02c839107d202141fc83f7005210d428980c7078a0fac17d85cd03e626dc30489b90c530e6c3ca98771295182649987cd0f8226ac4dd848f0ac216a22e6c2fb010a10fc21e803500420dfc1cc81a50eea2a241444513805e01641c883e91266144c1cc80d5034a123c31e451383e626743f186d701a90e46195996b00b218a43208029086a4a2c1f5963f078a031c2e6431d8ac24a1210dc3f907ea294a02cc3e9005e10fc1fc8029086a0fd402c821b072e0e6c1c9831d255e0c9c1f5996b32de182218ec02f063a5bf428983910dc6123450d86a112fe19dc4c846a19336436412f89a68a2746e487a822513290e464da8a450cee296a18ec3f9006a00841f685e105c607e210dc21b00b200a421a831d0722144c1f5996b0c130f1451485e392922722289c3f907ea0bdc193860d18050e4610d8021015e00bc8dc86e3091a65c44d3431d91ca0cac95483ad07820faa10dc02f12660e6418e896305ca086a18ec02f07320c741728a5b127a24cc57e923914ae0f1c3e08a5c863b00cc21e837f027a0e6429d88f88437258c4ae8969034a1f0c4b541f3b2e246e20f6c725096901661fa9185005e46ac02c81ed073207cc7e99629225643ccc529053019603243718f45047e64644ca41f3805e46ac499843d02aa5fdc4b1919b05ca14ea0f6c021015e3f4c0aa894b04d644aa02cc3d5126605041cb83810b3644ac01791ab126601648c881ed1fa609ac4d5848b134d07b632e802118fe032c8cd974120a50166895865d012e0fd48c2843d07de0084019844b08fa222444884331dea06c40bd813f215a532c2778fd318fe466a017c933087e144c0f6821d00b200bc74b8e9503e6086c1e183912322178c66e83eb0b3a0cac18f8609072e1a5cb7e86b921e644ac12c831d130918268c88021310e537c7e9439180b2086c1e1923903e6144c01781ed12660fa436a8e951d2e0874010802919ba2db44c58a1504fe122cc8c808f1e89086e10d802f00b207cc21f83f9086a0fd436a8a290d960fac17b860c843701641f48513005e3a5474b8cdd03e618e40f6821d126610fc1fc8035004200a421a83f52322167410d80c7078a0fac17b831f0c1a1b2c36881a503f21a84a0496f30ac265a210dc02120a603546f2988702d2050405a90ac83e700bc28991ad03e6086c829829d13921b8424689c4843707b410e83f5005e0fe43048029006a07cc10d89330a2646b474a8e9700b210d406383e915b60f1466e830f22560cac14b89c9139a272c37087cd091e271a0f9c5c900b1073617b83ea805f07343698391055a0e4401781f3039a1b4c02c89330fc627344e587c113a20f1c1f5832912490e462f1802f039a1b6402c81ed043a0084014839106fe0f041c09409015e18dc1f58329011e03621c8c1cd0da601641c885c9878622fccb54391806610f42f18059005e10fc0e680850da607cc1c8893303da1e242e48699072e04f414186d9043a144c0148435018e561c06c80710ea6257c4b48967129a23ec4b545c9887e10f41fb8029086a17241f582fb05ee4ab415587752b0e031a3c4c6d90da6087401080290c7a0f1c94582f706520aac0d294090d4218dc5de808f18fe0362350c9c7056626aa31ec63d0d4228fc3e08a3a8d431f1c3e68a668c7b298453287c3146d0e462f1802f039a021402c8391063e50242e483ea8bc70fa402c45cd8fc627122e4c43f087a0fdc18383c707821dd4956431d936e1f044dd423d80b65cf2017c1cd0db21b4c04280590c7207b410e8933087a00bc21a868f0d1608f4b45899b1c8a43b487b8cdd2d5e439487796e7111e4c0c116d79121b107ce0e6808500b21ce435081cd00b2121c36c8933087e10f4019869907d258741bf8283027a64cc2d58bbd32ca25720e6c43f039a1a4c2ec805907ee07cc2e4822d063a4ab2116c22d07d1172602c83b985fa0faa18ec43f086a0c1c1858e5b2ab23a841558297139108b621f869706fe10f4945877483e710fc34b8059086a0bec17980b307d20e5c14184290ea6258a0e6c05903da08740f9823d0f1a0164b4581ed136a276c15981cd1392390c7228cdd2e2907ce02c968900b20e6460281ed043a1a44a64843f07f200d4010802f086a0fd432581f30c22525c1e197151c2e0bcc6ab92d313b629141fb81d121de12b42578a2083e701641cc83c707ca03fe194893c80b318e44fe81ed0c720ee4500831d0e6224cc116805903e6144c339868f0d1a1b4c50289f712421f34386897313ea173448398e52d0627e43b7855b040e16b44f189f10b920b2407f45cd805210d44a489c0877307cc31c863d05e319044f641f383e608b413f863903da144c4998e971d2a43cc66e82f113aa07444fb868d13162ea2178c6390a2607cc11682831fa6) (ReplayFast.packedGroup 6 0xc84499805903aa18e42f189fc83db00a402c802f12660c740ea848909261da41c4958903da0d4a244c93300b20c740ea8029005e280450487c1140a1da41c49589064a27520eac1d523cd0c7602c893307f20fdc93e831d0912264c5008a07140912260148141005e10f401087250a721e941c680af30ed0c760148141063a4872190c02902820164499814b0c72280450287c10f9a28244fa831d243a00a40a080590c7224cc0a58a0514021f344fa87c114120c740178ba923721df43bf843d023e25cc49085610dae169c29e8029028201640a58639140a24cc50087c1141200bc5d491b90efe1df43e689f5063a047c4b983d30ac21ef437783f70969047e4f18141087a0fdc08f909b215212241d442eb86420baa18ec43d006604f418e8138892726043e787c914cd1226464853c829724cc0a5835507c21c9c014814100b2008424480af073e29544974489806600a40a0843d005e0e2409e875286ab01640f689d506aa12c44f784db125e4d544f843559266016401483ef06aa28243e389f50a5e0c921f7c08513f90d563b1873b01661c94192c0ef13dd07b649983f70f9207b40148141005e10f40108033064a1e94c3b80af071a04f447c43258052050421e8539064a050421e803303d2488409c91eb07de0d544e980ef13cd0d561aa89ae87df25bc0778976864b10f40a0853907f20fdc019879b03d21cec910927d0f2a04e40428e2b12f2047c4f441e9944e03bc4f0414b805201644998a0103d20fbc2978a23064a00a40a0802f087a00cc1c4813d127e1c9c167814107f20fdc1918a5505d61e54b148e2d029637ba1c4c7270ed20e243d043ef87ee12bc01787a50052050421f8021086a0fbc2148353073e02bccb243ef944600bc014879f0e4e0c920f4c1d5146e1cec3b181e9010a02cc392872706a7288c192c0ef13b90b96172899285e30fe438e86350bc107a63e98a5683ab075451f87c9146d07563e987cb14c9073e52e87cb146500a631c8059005e24cc1fc81d5005217a41f68723132d00a60e7802900b227dc35081e9140a14cc29a89f513de0bc44c38a630a250bc602c89f703d2281401786a1237202140ea81cf00520fe41fb832507460bc43ca899b1c890c9602c8029039e07a4502853513de14cc4fa851303aa01640f48a050052073c29989f5064a27540e890e5005e1c6c3d0876913c648341a9432580b200bc4998727064a1e8450087630f8e28220f4c02f0d4246e402c8677134607540e78029005e07a40ea8029005e48320f4c16f051107560148035004207540f483ef09be0e841d1820087df00a401a81d5004207a4bc2834f00b227dc01791b905e2275438c85cd14021e2457f42f187420e745028677134507a602c81d513ee072448c81cf005200bc49983ef07ea0bc4502871309be46e43bf87790cee19d48af8e6f1ce6268c2b58a010f9a27d429889ef0b9a07a44c3861b22ce12244fc862b13d912262f685ad0c9e173c24488b322c21f942258493298517364fb81c907f200d401083f513aa07fcb4692b110aa27e445b86150b5a173a2b5c05903aa15ac57e892e8ad700d401088b9300d137e02c81d512662ea426f93f10c79137e01a80212cf50bc60ea81cf00520164299853513ea27bc4fe8059006a008417884df14024a04c0842f180b20bc4289c4df140107560e7802900b200bc49983f903aa144c29987230f4227d42f0876314121f1c4fe86351401144e02c802f12660fe42b58ba90e3a144a2b5c059005e24cc4cb8a0523721dfc1fc91670bc21c743a28a0083ab073c0148059005e24cc21e83f903aa0e8c3508997118e1b8c29b848913d9075601481cf00b200bc0ea89a28a27265c2f041d582de07ca0e7c02900b200bc01a80210c72073c50287a507420e8c0ea81f904024acc4fe41d580b2073c502802f0f4a0e8c4d183a113aa638c4fb81d50a25073e02c802f126615ac0e783ed13ee38243be91b913f9073e499802f0ad618248f78059106e17344fb88b9130e07440e7878c9173191c4f64837926600bc2b5860923de1ddc02c8ba913060164499802f0eee2ea48dc8be1106e265c4fb48378cee07443c6c9a3073a27522b5c933005e47bc3bb8059006a00842b58ba90f1a260c4cb97848f1b24cc017877700b22ea450087cd13ea27b424486e28ad724cc01791ef07f21a843c4856b126600bc35091ef006a0084b4797848f1300d401086350c865e12350c05913f918f649980350042265c4f6864703fd182687a877d21dd178e01782e48a27144c87a45cd87f21c742f4451384be43621c8c71b0ec61e7a014c39112ce00a49f8894e80530b5c48e839112ce00a40178933006a008457e92d72d8625a438e89632372190c3be81ff12be43ba1c8c02900b2255449987d312ba18a44b1402980b22554499843d07f20fdc014843500660e4428989670fa61f244ae896b12c61ceca8492210ec602140638139128e1e5405991eb0e4e25444a78351213605f4822451380b225541c892d712390e46499843d07ee25a429e87cf12ce0aae38f84b483e765c4afc40ff878660aa02cc05903e603fc1f541f3887e00a421a83c3078e0f1436685e280b30164499803500420e440f983e90a2602bc63f839b0b9a0bdc17a8327271e182415586d70d7216ac31e46098c1218a624785aa8c13)))) (q (q (ReplayFast.packedGroup 6 0x64c24e5c9cb089652fc443922d11121fac02389d1310e03240b48535321e405402289d3895a509a4e8c44b297e224477a88892496164c4e6964f2f8244624e6d7c122d5272e87b990f13930324812499588962654a5f4997932e4d5a4e3c98101ad27162d583e91a6a27061ec98f29347466c4d18f449377164c23a83e1297e223c44893031dea06c40bd8e3b051e1744b6e49b994160fac1e28e3a936f11bcaac9251088d101e2c9844b07e2405404a84ef080e52fa421c3e91085072e02286d30506621c6dc91a102d20e841cd83e12152321468181cb2765120e2a3919912fe42a4c42817d090526d62c982831b721ddcc368520935f516401b49abb11a3c524d3cf4121de58b4970888b269a46824d1d6e9297258b24cec8892496266eb278fae8a6b14d482b49979112492c8cf90ef2c9e449a4cac99711164b84444924b1329265e44592e124363c52116d0e507b208b24cad62d1e922426b278f20920332ec9fe4787851e5b723acd24b121119969bf814909de264c29087590fca21fc48086650f0e0964b974993812a529a4c8c79d0d25263e32e92228043008456f498b80424fa21adc02106b526260108cca930f0084b5c49858042318a108c02104210436010810c820300840804983804230224c0c02124a51026010840892ff0084a0d455f8042157a4bec0211ce125e6010988292ef0084a22497380425ca24b7c02127f11b1601086c492d70084aea496980424c324b3c0212a2d258e01094f892bf0084a25495d8042491a4aac02125d512e601084b892a3008490b44478042111a0efc02103bd00de0108036929f5d94983922285cf09c4173494d8ace197a4a5c05b2c6d252603f8475032638ea4a3c505308232f24a1c27f2b71236612d82970cc223624a0c261273122ce01086d324a636dc45948dda7324c1cbca424d91ba4f72097c295025d062e47485c32ecd04be19b84f503165014400881724960934097493f87b6320a49ec05b08a211eca808887051e48b443b948d2a6605ec2f6813902761b24074927c92731954c644935895a54da499c88926fe24da497c00d249124964448887249648b443a800f249124863c08591237a562a48ecc93015a2e1a126c01304990ac61e792b905611ffe2e182250ffd2466c388bfa920f5224a9c48f98ee60d2a47ac4e90af21482464c4a32bd52136010866724a61b4c23980991ce221346db85fb0d26231eca28e0a917f015491688772b065efcae148bd83260c5a45cc5ad189a571a45bc77f2f5122ce14294e291370f6c162485587b6308a426c0210cce11cc04d8dd727c920de2d38c2c8fff19fc0ec836905891e36379850a8f134d6c1ed932c8ef31f3461b4123852e088c12c81228ed3229c42547559a0234643e48d1a85d71cb4175474787a21b0c1574731841e189c943471f8542559a26ecbd117760adc5e34435b136069c0d18a7c885f127c250940b1b490bbe69c8d3509ba34ca07dc8f5085e10d4177951281eb03ec00280f48e33205ca38470fa98a64e2350c4bb2d7519de01083cd1ce24a1210ccf8b01a9084e0108213043200da33ac02107a2084232fc02123c2644c3de463d8b86226c47446398896564a315d54b250e611a30cc19b062d18262b391e08bd3327464d861717d9178e1b484928bc3026c15645cf90fa43c22e6c7f526d515ae138827521c909ee0ad827b014914d63f192328a5f164c28bc911225d144eab98295229113de10686ca89bf0be484e44c387320fa2249c717139e557c3c34489909a4582229c169310d0ee617983b8887f0c543aa443d9222446a21ac70f0c2a1d1a214c6d90f490ec61d8833a87f30be4184824087ef01c421143f5807a5f1a1f7c44125d907a613d81e883ab0c040ea43e787ee30921c4c73b32cd0d861b6836086ab114cbb5435386524b42192c32b25150a96232993484630a9411843218e362dda18ec49f198901b6235806c85e30f1c15742e588ea6452166c26530d5086e2358e3c84130b3427b41ed89f65bba0f4c0413009075617c980a839f609c9a541cd82b23d720a5c03d01e1047e22c865e816700fc3ff4059828644ea01ac13d32c900ce18f83c106fa0f9a017c303039900a645d88d4804300a40a0811f0412052c01081d5005e12c40f4402f9266008401787c51282047c010814b13be00a44be81ec805f00a408f814b00b22754077892f12fa27ba010c14b0412047c39c8029028201640178933087a0fe401a802107ee00cc38d821b05ca0c7405987950ed204f415580af039e298c178959a839f073c4fe431d810a073c1f742e5843614bc08f92d7029600a402c893302820f8456842ab82aa3f040a68f888437047c38d8029028200bc21f84350f4a1e7c21488f88413052c02c82090c722754502811f00520504017893307f20fdc0ea91ef075249f438f83248413047c0148141005e10f438d87630c321e7c179982083db03bc51241d5887a0fdc155853c82974fc408fc059005e24cc190811f02960b945d4411f83aa00cc0148141087a07b409e832100b200bc49983f907ea28044f1873105920c745d48a05160246e410d870d0ef21df43e68bdf13ea047c4b9892107a665e42b0869d0d7227c43de85170dde08242f089f7142e16b44589185234622f426182a2863b016450081d507de1864393835483ab) (q (ReplayFast.packedGroup 6 0x5aa434e8f431b86371c26083ff13963c82104c0f708964094878859908f2221c43b96a11409049607b81250b9e166443e91a3234a08247a1804731764594be0881f245a268a104c6d310fa0264225803f23e228d43f3817b02fa22fc855816b0cee5cda092c0f700fe0494104905323465244513420980fe0824a488a3300fe0a6c3698ef3008e62ec822826d07b2055c42142099d26414442691a4824b43cc46190f481ef03dc0928209012602644b1866d0caa11bc27c844b07e25584444888f110e4b642199303245a21dcc42948d2b1a54cc0bd84bb097e15cc35798a50d3a395c846913104e205ac1f0893d0cf619f4162870b16410826b4d90d8824b03dc04c89630caa25f4092912d03a727c49e74125813225f487a412182f65af478140f793ce2804b54809912c619542a0850d08960fc42cc84791112223c44892d90fd6492c9818ef50242385481b826529125d94ae5867d052216fc2e387770eb641641f0877f058a411421f81d302de60e4253820901ed0486064924b08960fc479081b904ca5224bb29529051e0cd4b918f4b1e060f8409281210361279e4f3809912fa5aa4519d055145703247a349e7813225f44f3412b902e492c0954a29b14a44a2513c0c91e8928460ab974893c70a1cb2b49099df63da44c0956309fe222438c8f0c91874094722884c8537199c369884d08e655620ddc1cb13c606ecb2a81bb14020a6c2cc95db1112492c430d64f13ed17debe09044853719cc23a811b0dbe284214cc889249624220ddca2721ee288474d805b0126112c1f898a504e242640b584ff2ac25404447888711160a6c14c9303245a21dca4681812a6605ec39a813901b601143ef81bb0bee230c43083df04420b12510ca212ac1289e51396a91e92032482b4a27889640c42cc847911164b8490d80c91e39278e0e589e3144a595402d844b0b321204443922d2bda456a512c1cb13c6595451290f71e92166443e8047234e62ec27c916b04da0f6416c815724ee208440f87eb182e48b4c2e8377310a523406d83352da642c2512c07113a1288e23a80d694435314c4249e3942e2884b5489e32102166424088892496593c82149e393c6288a4cbc59907b2265c24049e38192278c7964a2381923dc2510ca1713cf166424089e711163c6c970921a942f285c5004a1188ea284250fc58726b928569258a14942f285c064905714374d5c444924b2c9e40da50bd6a914360a0c50b4a1bad5211d450f995702363c8420f8a1a943f5aa450b8a1d808e0324b2b87e3206e4114b9f9014942f3d247a58f21142e3cc250dc259155d285e0dc8e06942b4104b27907e9423107c5774a019402281a507c099141313e42388446940f4094502c0c91e29280602a90f9258652e49a649fdac5e64224f0d8972465276e3be9667297d0b260588e408397072c16489fd0b2627842258f9d1bda37a4c5489db1f5d27f60e582c91f9d27e62d58c8c93c7593c41f976093c3072c1648fd4934f164c48890968593278c4f089a70592016c2c9844b315211f4488991b1112221c3f5922d291a05ec43489f9225244640b48cbd01b601140e649f98b26016c48898a1211921a62c9891121b10b262c9844b315211f444489c913ee09c4925844b07e206e4a9482c910d2032470a49f7819240da4fac0c9202927c612c8295330e20024f7c88911224dfc3f58ef50a4603d41b481b493c727844f189ed80b6112c89698972bd927a640781cc93cf032481749e3abee269a4f0c9e113c6279cc52912693cf5a6c86f49e3b11645324f0c9a713bf032482749db88960fc423e88691111204e2c984ad2602204c07a49d188ea64124d3c9a7311a276c4e840f9857e001c009850f087e03e239bc7350e6e0ffa434d24b25b209c40dc865d246e5ea4bb294892a52264c2df85c70ef60a4c275886893bb046c53f49db8b26112c23c888925b2112c1f884751e425ea4a44850f083e5ef24e8c9a7311a3c6c2c9844b08f22224445889126fe1fac44b8ef513a12766164825293ab15c4b75856c9397112c1f8948909e2492c96c827108960fc4ae597a90cba5224ae385bf0b8e1d6c9cd49c787b25e724ddc2972905198e3318432936b23a4443922d15a926562378967136d101e02a93c0839726540e58407089652fc443888310ee164c3338f9d1fa61b4c2418f7708e626ec4da8fd0937713a4260854f07fe1ea42f68e0a936b199c22594bf110e1b4c2418f7708e62224925937f08ea26d47c481910ba23ebc10c987703720a3c99c843124bd26d6333844b297e221c36984831eee05244dd8fd8890721f49fe846f1fa1101e24184070192414c480c87d1bf2468c4bf90ac880f112ca5f88911dea221c2c9807f080e5f0448049a3a79e44a2203c44b297e22249bf86d3008e02643338283310e03249e48db9028205a42ec85d30eee1e4c20389b72d6a37e485549018da6199c064904510fa2402241c483134643ca241c475138e139c22594bf11164b84444937f135658b42418f3102be4ce2241c1591369072e4ca8fcf134e16640e580c920e621f48f9897f21965c4cc4241cb8b3243bc0e591630192413c241887d32a225fc8cc41cb808e03240e5904e932f224477a9276932b265c4ca85931fae3e744ce8480932b272c4ca49d182b212b499c80f529621394b2284ed05b2) (ReplayFast.packedGroup 6 0x596423a828101ae2874ae890529037206ca3842bd87f6027c07b8a3714660fec04f80f70c26050c23a82bd317605bc0238421047e2c9c1128f14857b0af41fd809f01ee03247988a351e2928de7798047206e28ccc5d9025208a28d61128a289293252480a4933a25a24cc82a4a2984b20114a4582d92c2a211a40dc81b0901252e225894a944f27dc85494d31e8223a4443922d310a277a501c04507e2016c0e984310fbd27de4fc88e9110e48b4c4f89f714063c0a49cc2711272488a502d0af210a170ca55908c9407032480a93cf2119280612c8f2093f3027c1fd80f893ef112c3324017808a005a499d69d21e91996499847a895312a433249f18cce17cc2378699088e0e843cc850132a608023efc14d01be02540dc83370fbe20649c6424d80b609324f6d3030b0e37424f3d3032915278602a89e124a91f6e3ed961e93c31fa4415982293974b6412f94892f52144459d49b58b26050447488911dea58e24cec99d21ca3c541ec822b134f0fa460d499da82e0894b0f8f3093274094a5d8ef293230894b0f4949ad36423233bc67711d124f62108f4712330fb4ab245f388de17ca480c46f0ae523de28184469183333c0919036917311c4c37440182ae0f6420047dba6564d5a3c2c4c9047b08f49ab450f890645a211ed659111e4c0c287878507b208f23c2c88b25c2222492591191e62640c8b5423d847a5e44a698f488a1f45a41ec850e8edf534c798450fa25a45a4bc891b0899323a4b2c89c1281a0504200c8911dea16640da42918566331a07cc87f0ede072c07c84011fa60b2422594bf11120a4496c81c908960fc47d794892f52143c3c242919faa045c14886d30b2611d426487db12860e842d38159172d13262c9847502f22a0425885a331c22e3a148cf77046e1b4ca6485d500fe08c4148827f0fb6250ca7193ef05c60b7c3c987091292514426488f28523224477a8593052122c64e08b7490ff072c07c840126911dbe0e580f908023f3a203c8911dea223c98184752dba5e040bd828f1c751006200840710fe164c3b7891100b6628422589a7312262a488e476f93a223dc02d98a10b26112cc54847d110e48b443b948d02f6016cc8d82370baa01fcac684bb211a396c894911908de141413e81690ae604ec09c876f01d25cd49f7487f8802112ca5f840710fe27dc44492d92f521df4064905890ff100422594bf080e08f448c85930d3a072423a825f10fe3cc413e841f13f121fe444865d25b248dcbd4825f0f06221c43b8889249622e4ae14401880e10043add69b224d120e2cc97c08803101c4ef869d08960fc47468e891e8223a489394f11112221c32e825f25b2492ca44887729d219f4a5684010e2616b445888c10eb6125443f4407927a46ac49e84071202120a49ec407090657444f64677910e48b4b284483890647e402d991b23e625fc86591fd02fa1674c1f45f38a0619bc2234483aba24672203c40720a6574482a4407890617cc064844b297e101c7a245f3aba203242a4d88d1e8d120e8ce95d1233508f6a698f2081f3072c07c823d09063ddcc878fd689073fe44da8f7c847b08f424187e313c2164c22583f1206e12043308889111e264c98190152f4e624482244838896415c3f196cf246508f62cc8483047a413a241d0750387622c8a740f9927a072c07c81c31fae3f442748593090222249fb8fae8387070c24181c9095a1e12241c1c3311a289c51585930905070e0e1919f2332558c444888f110e237c43b884308960fc42009127052e52242a4935e8387070ca69844b07e24674a0680c91e4e3d8404b866108f6161ca61888f09ea4c0c78497a702d23cd20e1d1f50192519c7b240f9927a070c0e586770b26112c1f88fd70cae5d1caed8f89111e62a40c888df30ee534c77196fb051e1a9c2f995db111e4c0c444924b0fd64b647d799712b9664f4bd480f9137524f60e586771f9d230e3f5924b1376001e00394c68387072c33b8fcf0b26112c1f8807f311a3f5c7ea8fd31bde3b8c08b8049046e3ebc24086611112223c4c993031f125e9c0c88fc12df609fc3ed81fd32aa4fbc17181c32ec65ff245fd7a71f5d22ce0648f308cef22fc33b47858b32112c23c888926fe1e14445889702b251f44598812917f0724225859908f22224445937f112e534c4218159095a204c3c2947d1167280c272484381923d0233bc8430cee289a421d4d30b32120c515467780aa53448cd448388960fc42ed80c91e423d247a0847d1112223c24193031e066244bd38f3089074dfca068141132613bc32a85210eee51ca0e5c0f71c82072c07b8125090619dc2cc844b08f2221c43b88890d3a3e746f68de91fa213041ff89cb1f5d19de2cc844b08f2224477a88891f3a5aa4771827109f211cc04d924b088e19547d793af051e5bec7ec817b2f01120e24190050cee3e0443e8ffd12fe28847c94677813626044be84ff1ffa551c7c9448380fe19dc2cc8fd51eee199c3698483110e120233bcfd50b9f11cc33386d313025564459957513210a46be08fc083772ffc7d7412581ee3e747eb899d26ad03de0e581bb01ee049410485cf10fa28a2104c12501ee0a44104443f8b525382148c69d0896166423c8889110e21dc148843309820ffc39a80c91c22272c81b443381924142148c599089611e444388771112))) (q (ReplayFast.packedGroup 6 0xb640b080f486f3245c3ac8800824b56c4092423d831a38ea104d5fd21b1072e12e90d8838702c405b8e40824b0fec0e540f7922244a205bc0b7038603dc0b583fb04120494a068a16824b070c07b816b047a032410480b709fe112c092965906f215d423d88911dea17da092c09f07f618e4092423d8412070c07b816b083e503411e43798a761ddc1bc9054883f082404f847507f60494309823f0dc211d41fd8613084230cc11299191e290f5e0b584ff309a14ec344802b283108260e1841f01ee03240b58209281a02dc2259055019211ec444889125b23bd40b5965909fe411481b83d92f521ddc1eb853a883f0fec07b81c302d6082423a96590ede055c20f811b14ed0de623d8889206e4b64bd44209816e070c07b816b0992011c06480af0412095c31c897f31760de482846398c264ee482a94ab206d132605b81c301ee13fc23a83fb0c72260410494d3099118e605b809f07f6264c0e5452faf8245a21bcc5870902224477a888b112e221c43b88891056112c9fd84c12f82003c00083ff09c650fc81140b7838603dc0b580b7281a19cc04f83fb06f22894a35988b225d0de605b80f712fe016cc8d988b225102de4e8852f016e070cb2c916907b203dc0b58047015e095c0e1965906f11526403829531610de61fd96252aa502de0e189d100b6646c07b816b0a5e596402380af04ae13fc225969b31fe11ec4448887182e48b443b80b72b1a05ec25d813b066a3eb4897890122ca055c1ec837922ad14be0e180f702d6274402380af04ae0fec04f81cb0a5e51ac8d88639044a252c896452f8386274407b816b09fe0fec04f81cb18ce05ec09c80db11d2223c98188890fd604ec02380af2d36095c14390d9071a011411296cd058a129c0d180f28a2714e429d8725307a50620e1c8430a92277c4fc85490a2651ac0e14513944e14bc2a4897f00b6646c289452f944e14bcc4886770a9245a41ec914d10d34f3c14a825b2cc5210e4fc8a270a9214bc025884308a63d048b18055258608ac3f7912726065dc2421c6770a92467233bc549013e0fec07c8677209e627c42146778eb615264fb887f0a9214bc22594bf110e48b433b80c9089652fc4488ef50b26012c82a845302b258e48224677889602c4c18805b0cee02e443487e290ff1524297809f07f603e44fb88e91112184c43f844b00e211d41f883fb315222cc13e8169019240dc20e89ca916722cc822487f889662a4b4d989122311526297887f13ee012c2a4940d08a662344da8f3090ff14bc04f844b08ea0fc41fd887f2dd2184c444842113ee6234c54876f1e4209f40b489ca92935a6c79048d989d215e48de847e8a5f2364297904f019203dc46c894913f2263c8ce8f41282e4904970919f111625fc4ced1f70901263e47485c32976223cbab8f26929314bc46c902b29a6032478c49399dea5f0246cc52f13f2236449c80470192112ca5f888f260603dc11285352c3e415422990449273236430980f7089611d41fd8421047e52fc447888b26064b844ce816902b2089459348d9939226aa29ac5c30b2623a4444827102b22362297c09f07f603e42978535127251ac8cf4939813e0fec07c852f0a6a24e249ec03d285924e602d80f7233a25fcc8d91988a6b112ca5f8887245a016ca7980b10a6a112ca5f8887245a016cc8d80f70cee21a64bf89a28c73016cc8d80f721ea25fc878452f813e0fec07c805b11d2646ca7988892a0218e496c828f0bda14bc877919f12724662297c59300b618e42f69501051e23a444492d929e6646c22588692b9244a429789398ce6184c23a8938921309c491148d9895a4f8a287d69d224d0f5e2ba9276867309c44c740f7a9a603da15ec22b2f5903de51380f708960af423d888f2606222460b924b25b20ce41eb80c912920af21ebca27057a112c23d888925b2492c60b888f2606221c91680f70672621448480c92cb2411219ccf032cb2050c3b7804b07b25eb413a821d1e4248dc19b85b92a524c7c1bb40f7a9a60fec04f80f7057a19cc5138a05089611ec44787e126062224415881725b2143406f81431442281c13880450b860894911818b2c3e52dc0ec861f058a10c432d87170f9e0f5c19c812c8993184c11f8f15044a24f215ec2bd11b21324513965900aa4b0c3f6937d0a1d13262648a2691b30af402a8a2711b24b0c970888b269a42ca46cc07108ea0fec04f80f70456184c11f842111b205bc0a18b2691b327044d34785869e0f644d345f19ea25f0215ec2bd138e1e148578a272cb2112c78180c913ea2874809901d0be223648084a1da8d655cc14a909893eb289c04c897d202a016cc8d9573052a42523c2c9c7057a42bc513965900960a043c280c913ea2874809901b203a08dc2ed901103fa407c0db8e06943b289c4fa96592caa428c1ec82812cb20ab484c83e9052a096c62e49f5813225f4ae8901b319a433a3c2cf0d2ba21e124e3c2bd1e0642bc1fd809f01ee289c04c89f500b651acc8d90ab12fa42c2484c59926ae3d444e342bd87f6289c51082bd1212287451595470c26596423a8281019210847908f311e860cdc12d8a0f2f7631e2519c66730a6260250ed055144e596404c9547206e4114828973f12fa1f8a484ca2714420af450e8a2b00fe03243c28099053625f44844a1d944e288415e9055144e) (q (ReplayFast.packedGroup 6 0x91447b80cb1295263e44b8822929723dc80280cd1dd608ac01e88150fde4c0cb97900a91ef02dc8c9473783fe16cc624444b991232049488967251a022c00f436f81163202101c2450406032c23980b707f6112c39b894b0192108447b9191047e026c79f991906de1a444b387a30e36552a4a5c66708e6026c140869529fe177c4b387a28e6f112c05b83fb0e6e032421088f70d1e23a41b7c23f186e08fc8b083e92c2e2c9c1b78c1a920300dc462c4a301d51cde14083e9019210844e08c808897199c05b83fb0506032421088f7009650344629473191e1e641d0801f0402112c3a885b30e6e3254648861523bd231614180c9291e199c239809b07f62314aac94ff153a1d643ff89670f7923de11f8beb11d3646479f48c5810a02dcc48844b0e6e3afc8f290c10ffe0f8402c91dc84070914101887e91676464597476f92fe1ef40c78cf5073f009409b428587d60ea2101c203073e03340bc8a810ede0a14927476f847e16e41428b1f32321dbc774439f8daa199c06688b3249e1a4c1cf83a3047e3e74c3b8b5e91673f4c2dc876f9f3a3ebc4f08ee284070fec3b7827f019a2a047e78fd31dc63f0401e881507b2080c3f6476f8daa493c2ef85d70ede05e45408b4090ff02dc7e6485d84b609b486e484384b6449240dc2f305fe0904c12481388e6026c35c865f07a608623ffc981004223123c3c0cf20d509161228787204a096481b47878f0e032c3f2c5d11f391e1e05b8511a1da096489242458a2201c412b80b707f609148268f7720aa1e0e04c84650daa493ca478667157e177c2eb8759088e0e248f04245848a032c7ea825701960fec92785df0bae1dbc7d7825b1f811dbe23986d5249e199c3ac809b088e2afca7f94fd07ce25fc1c4927d059e0ee4b76475986064a1c5174245816e3f348c984730136015405b940d0cce050422384e70e6e44fc8ef91e504b608ac96183e122c21fa43f79891102e4c0c860938d048a0b0a39bd40d0282015405b919725861fb4388d37d2c891a7e81d825b22c1144605b8511209a3ddc0678ef28a23112c06680cb1dc5112e05b8f3f080f03247e643ff84fe4f22123c47331ea2602108c211062d08a63fa924b17f1076612e952e83872ecc5ba412582c64f5208bc1f32d8102dead881c3016d03e6ad38b04816f03e40ec80b71fae3f4434f9357111e3ebc46f829700c23f6207cc0b71eee03e49ab88911dea223c981824681f308a430980f909f2076409280b71faa045c7eb85991f5e0a5c240888f11224c0c77a97a71f8209fc7ec83e12f020b0c0da817b043a0504c3a8752845308a41ff967711d10ffe0ec80b708963f5cbbe8fae83b3076405b83ff00b6646c7e843ff816e0764288844b08f6101c7e885871bd2221c43b873711223bd444492d901f214341f88faf0cc6241c91b97a909e21c4c26097c107fe19e62d696b0880f02dc7bb8511016e65c42034229816e3f4a0ecc2290cf2076405b86768cf3144405b844b08f6223c44893031dea3ddc123c0b732e2534c771824702f60644b5e8f888a2308a40ec424b8b0e5f02123d6fb0f0e3f62114c475045202c405b80d4845303e405b824708ea08a412580d48953220c1aa424b824a03e405b807f0496161c40d898109fe3e4c6ef93ea849737ec9f58ffc848f02dc07c8511089611ec4448817048e3edc12594711f09092e27f89811ee9091e225847b016e03e428883f1048e12a44c084ff2a8e092a272c27f3065092e225847b1116225c05b8f9909821602123c097111e4c0c4448817110e14347bf809b1302139c27f885d1f22050c272938d048e092cb6e451188ea08a627c818b9302035207cc0b71f9e0fec07c844b297e222c44b80b7095a062c9dd8fbe8317112ca5f888926fe164c1f88125039219e496c9393110e21dc39b888f2606492c04b818b29121974ae5825f2f5213ac1ef82cb0b7608a428887e510a20b744094679a97e224477a888b112e22243f5937f0b26056425697c1277606d407a93392962124e276849287bf1e0c2e0867885970b2c4ec422984520f7c1624663812e13cc3314677ad363eba31ec01d2b2117be33588f6824b56c405b81251f39084e1098e0c8b8b127c26744e5a00625f47fd44bf895a13920c5c4ed0cc50496092818b0896162c23c888f260656c405b84be8a6b223c98184bf844a076e0ed8fd88317062c25f85350b321204443922d310a016c9fd95b1016e4f3c7db897f1f0914d6ad88125016e51ac1128fbd04b2252a25fc18b097e14d405b95b10b32120444388830cce026c7e7896313023f4427f83551f1114d62cc84811112492c29a45bd84b23ef229ad5b1016e266c7eb44bfab6212a605b8f76892f593c7db41db8ba25cba0c5c18b092e56c405b81db1f06622c7dd41db824a02dcad888e9111220ac11284a91f7632bc0dc804503b512a605b95b1024a23a44479303044a112c44388830b1612fc804961f11124dfc7028e0108ea0fc42de85c5195e0afc1478e3b02f65e247ff81911f2a12a4ba844bf824a23a444487eb318653ca24bc18b0a6a04920c5c125031656c40ecc0b71fa9062e11288e90b8609c40c5863d1112223c39a85ef25b220ac98187e10ffe19ec0ec861f0862196c16387110e8a5ac425f84ab01c3038424b463997fe3eea2fbd8c7111113261e98cf4883f) (ReplayFast.packedGroup 6 0x15da3efc22526d1072e13781ca8d3f223c9818fb10aef0964b104547889a114482e44c1852a0cdc12d81532bf659cc4354373ade61d643de8a9c80bf017c073803685d309fcb7c424d92ce4a32076c7930a15025627f898080ef02dc333809501da0264a0695d10502012c0a080772cae31fc4b19161061a093471a90c3218e14f42c48547202d093604a80ed061a574403b804b050231fc1f480b71382199c04c89632cae0ba4126430d8096026491f948f00fa25a2174d1610e7e0c3417d83070dda1bdc39d8ec303360ba4473817f06e62f041ac8bca849b0254076940d2ba201dc025828118fe0fa405b89c122c2199c04c89632cae0934260853d9302576451944c1a0ce066434f817f178109360588199016e62140be880517824df412d88a9228103b612684c10cce03b49648962849b130405b8feb01da09347c684ff130221f47bd424d816e13047f5817f28e2050c915881f10b5025604a824c869715dc0c38bc283a717cc95693c8812b130405b81d3012a13fc4bf89812052205427f89811ef605ac4bf906720520fec023845322c20b641ec815706962d5c26f84d516b50d2e176872d0f2e14f204ac0b721da0fec05b887f0982074c04a87df0695205605b8ef72922419a3efc79d02de0a0c6dc823f11d210845938beb04b2050c848434b87f602dc43f84c103a6025406b834b0446458413687df1c6a38cc4268157047e108459380ad17d51f7e1fd80b710fe13040e9809501ae45841a580550446205401f898109ce0fc43ef4815a122037c0a682d92c010d2e4c084fd069645846e68dcb1e0e3c944268337047e23a42e7c4211825025605b83f11ef63e847738df51f1a015401f85cf012a3fb440a87e914d63eca43fc1d3098202dc333887f0132011c4b198bb22c2032480b90672076219e2c1935c8a234df48eb41d383a625fc05b89e086ab1ca4c2284b483a702c406b84c1016e21fc02398bb22c214440c3948d100a22b442e835510ce074c21896c88a2302dc260887f008e62ec8b086670132258c88390c304da14440be81471002450440b924b14190d561aa90909337036ca6748a99422451a433c867211121a6141966090cf04bc86e485bae923fc2260c09f01aa093442d898109fe02dc26085831152429a42dc6670136258c05b918e89274fac2e7441f8b1206d21bdc10d09a90cf631784d8849b02dc126918c8443088415b885b06ee0dec433875d06790b6e05b92431e7d093607694d50fee203c02080b7049a274c853424da9aa1fe492c937d0fee203c3fd883f0082058c33980b7023a093413784ad0b1e07344ef841f1b5259140da8523002610c416d83b104a64492126d4d50ff249649be81630ce6449412e84ad0b1e277c6d49645036a5f04249852281db01dc05b80ed10d23fa4ae89105049a3d64b4e913e849b02dc03b95d1220a026475e86d30cce011c4fa90c101be266c2e985d9136e47741268141029a621c8b049b78be626da4cdc0b70d2a266c89f49f5808e02dc4bf845323ba45840ab85830a8d21a607688693209266e1418a0322c121a6076887f016e21a402d8457133521a602380b712fe114c8b0816510d115261f085950361101e2bd8ff081db02dc8c6854901da101c05b83f113ea011479f90a700aa025406f822313ee1fa403949f7802e44924fac0b721d9147e064904c81db1524203897f016e03b477b946720cd03b64bf80770da6199c05b83f108e62604aac84e70a0e14244fa8f3f1d06463c02a8223255a1a4c34a91250eee095c0dc8097008a05642be80730fd24dfc415851f01da005a4fac0b71e2e519c8834407816e101c826454980ee02dcae88fcc8a23016c05b9425310a430a092c1872be501de05b918d016e464403b851110fe02dc09291248a2301dc05b89f521da0894288916104da15248cb49e190fa463a288c05b08ae02dc288804713c127d61fd841d00ee016c22b80b7009627848cb916107d21d143c083db1a725a1c69d4511816e23a41fd8421047e0a0c2888bea93c3114c4cdd3b7214d21a64cd83d910d1266e4cd91408b1b0f842ca8d4880ef02dc8c683fb083a01dc05b85ab232e16346b949d182ba4e443fd87f926064df428ac3e10582511c0d8407780ee02dc8c840778a2a19cc4e8807693bf0574a9d49d1816e274228ac6730a2a01da4ecc27f07d1145605b89d9231a027c05b83fb083a16ac258851513be465a28ac27f0d1e05e428a49df8b2a32324ecc0b704ba44924e8c9d121d906360c6818f32aa4d4cbb696f893a309bcb1182251397465c4e3cc4b0ff526d612e8cac8acf1ae42b396fa93570a5412c96328f075bcc3c149a7995a0ae46af98db1ac1268e1c983c32bde0aa24cdc57d0a8d1e1e05880d08f0764b428586f30bcd1da604484d88a930f6c3c0858d0e8a226c3b487d8848b1524af64203b1f21b2a03bc24504061e0c7c1907d0f0e3bf4115803d00aa01dc3f793032e5e420a3c3c0b70f0d264e3ac91e091ef1a4c3c6c9670f1a1e8a3c1c20320a60fec47b82450406264c067878313360a0c8128225208a0f6477982d9269d266e10188f71326033c1fd8783048a080c4c986d5047e40941128bf08f070a043c1444b81320a042258c8308de169a4c9c0b720d24194837898f8b1e05643a29645131e12fa4a5c68d2dc123de7bb82038406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c08e8099281611ac333955900fe07149f385af0132502c282846b0cce141c101830909a22eba1b3c005023a0264a05850908d6199caac807f0a0e0714956823f0a3a14d43918729323265b41b34535823a001404c940b0a1211ac333955900fe141c0e292ad19664f9a1b3c15722c5071608e807f0a3a11ac33395590132502c28280050d260d9c0e293e70e4a1c9cc7b823f323230ec0778c0c86cf199c08e86930132502c282846b000a153c39387150b4e0fa411f8535044e308c6208c0d06ce612229ac3e9044605648fe885522f5147623586672ab2047404c940b0a0e1424282807f000a147434a971d255a1c8c3bb93e7196614d228ec11d013201fc00285490a3a4c2c2dbc0ad116515262a4811d08d6199caac80992816141403f80050d2607149f3872731ee08fc0568b5e838b11ac30285b7038a080a2a4c11d0132502c282846b000a02b42a486910a9e1c9c2e68715a70217fc15391e11c15173611f8b5e8a9f14243d14549823a0264056866700fe0014349851d261622ca29ac6672ab201fc28393e7255a16bc365828f0a6a114402880b91002200c9bf92e124aa468c47a919a8a6b413c46c90508a3b11ac33386d32ab217642e98425a7ce502a1d8cc450f8a311a1a5c44d256e11e2104c5690825076ebbc8480836312ec2a741498b2227f2097c451245a220c65b9566823b001406c40b5884a20da002c0b5019204bc0d8811d016a0254a868005214e43b48c88145008609bc1128148836304bc08e8005231a43b4a869191044a09bc021815d0293272c053412f800a3f3208ec34b000b02d4064811d016a026c097809512fa3e7484290f1089a0514ab1858726ca22240028817288104be87785cd04123e72092c44d258d047605a80c911620494a8680b5013604744be8fd31f9e14d497a411d823a3e24aa38fd0824b01dc4588fca823b199c4ae80b5012a0494a86811d1fa6468c40a919a823b025408e8673044a04bc021962304de1fec3fc87f51c064c0c41f925911120b14b9795632332164c0ae96c1085610b489493c30a3a06e438a83b104a504be04a82251f9e3f4423f888f2606076a092c09500ee3f2cb1187f51112558c97a91c2816b02d40a48acf01aa02644be8125008e62ec8b0918f21da4134853826d025e44920a4c125016a543433380d501322b8c8c890ed209a463427382250362429c0be8149232e4ed4414854883631ff44bf9161231e057c13683d9030e15f40d88135a93e209a094c821103e205c916953e824b02d406a8099008e54340928129159e62ec4be9015208a4144829902504da161c0bf822529164c14bae4129aa1a414c827898f20b1049605a80d50132011ca868125159e62ec4be8129215a459c8d18c4f028e161c48a881f2eb904a6333809915c625f402398bb159e1144273813502fa4d5c4448887102e48b4a609567001a0a540948147223104d685589ed0269049606a80b52a1a04948cd8593111a2414856488d8b2654343fe897f2346459c0c3815f1eaa4df44469698824b02d406a866701322b8c2738047024a1ff4c43814126ae222440b8935215205f49da493588a2164c49a4125816a0354333809915c6139c092995108a24d5c444888f110e205c981922d026a05f4a9f4135a10a264484d412592fe26544488ef5026a43bc878812521c904d606a80b50cce0264571804708d6018c09a4995ad32558c8cc413592fe168c2cc8481111e221c981922d110604d44c89164826b114427380990cce061cab38553051e1ea436889c107d22f3c09a89ae902b010c22694b28d3f3eb4c6040b5816a0d2a241c15723ad0d2e03b917e816b01dc8258077016a436c14a9561110e48b4ab3817d030e421c4bf90fe816b0354023809900fe1a7c36980770cce02d414187fd18fe4f246dc85ab0bb2174c4ca8199224646048c18259069502d606a809900ee02d44be912322be460c14a81872ace20149be8482816b01dc891915f2302166414a83d902be02d4852897f102a460a092c5930249274e6f394ee938b16742c391d291cf163c3af485b9d5a37e47184815830e57cca1795668d3f01dc40a869f21f6416c89991bb052a216c85a88e71fb6011cc5d91c1236e0f842cd967891cf01dc8dd82251b41216e11280770ffa36847ed469f80ee216c34f9027210e271486d469f80ee1a7c82f90390b32089412c8481111e4c0cb9790628d3f216c40a807713a61a7c473804704b262ec2cc9135120a423a4e9d0bb227227160be82953126559a473c81500ee089434f8047050662ec2cc85ab17da022c646485b902a01dc3fe885b1f3e409c86d85990902097414a8e6490b701dc3fe886b10b63de4458c5991ba921ae13782591f61216e22887fd00ee216c7f080432e1d216e3fe80770d3d1ff602384528d3f0894228859909021ff434f481580ee22a440a90fb20b6458489991bb07b208940dc82950576211c422882b249648b491897ae902b01dc42d8815204e439c84397b721b5205603b886b00ee216c40a9175217644e41ec8147052a62f240ac599044a120444793032c3e2052454c8a921ce096c86d48a984da096488d487f852a061cb32485b90b60352435d04720be1f6e11287da90b7199c4ae885b02d601dc2cc884d02ae457a42dc41d0b322712426c3e90b5222c240ad11b044a) (q (ReplayFast.packedGroup 6 0x260447c851d044e14d48af842122460cdc6094535829202540a98077214914764c08149012a23e4002807702a608fc8ba913921760cdc11185ce82a7047404c814912fa502c2da811d0292199cb6f809912fa054c8789547210914665f380ad1f89054e002811d029208fc0a9851d0cce0a0c0b780992dbe25f429a82250a32551c78145359ed2551c786451d823a05240028153047e026433396df12fa14d404c897d0cce5b7c112940b11f21594136851d1e163ca47b6833707b60fa46084565a2ca551c78045359e723da47868a1f1e55054e002811d029208fc0a98667050660cc2dc816f2dbe02644be81d3044e146429a9547211914d6113803f04b252dc41887ef1e6d1466855912904b2050c58f41d3a346551c8564153823a0264a05866702925b7c47c8005047e25f40a9822703a6130613682592231074e0e9851d07d242ac8d4912907c20cdc60841d3a2da60ec1f0932e82a7047404c866702925b7c4be822302a609b412c911c82a7054c8b290cf145245420a9c5870ac9052603b814921d604740a9828300fe0264a0584c103a616d2260c149000a3c540a480050a32645c888859d2b650a9e3cc869882a7052403b815321d5071e3b9834682a701fc08e81c712fe054c153821482a7071c0a480050a6a054c78c8f131dde25fc77f8f1109823c7a0a9c14921e6054c29ac149023a071c4bf80992816001447c83e90a6a3c7c78c8f131dfe3c443c083db066e096c6928c770d1e348229ac149038e047433380990be6502c4bf8005047e23e430e85350a9118761f4861d323243a484590df066e0f64608461d84ae64642c9856593824cba153c099281601a4153854e8a33164c28c451d889a11ec4f3888e82a7409401e93628293001403b81491e7a052408e807f02a60a0c38a81d3000a01dc28e91cb1ec644d42ce85648a3b164c28e91d52272088c2b2c3e104b24cba28ec78525e9143e3cc8708829305240028f41000a035c002811d02a61c5403f81490506074c333809908de111c28085f32e3607ac2c985ed0c0a1c243cc970b0b72120444787e11e8a089430e414980fe054c38a811d050605240e9c667013211bc22385010da655640e941498292143c08e815305061c540a480051ec6466c333809908de111c28085f300fe5c6c0f585ed0c0a1c243cc970b0b7218743f0888f09022ef48d04149807e14740a482272bfe41643c2935a8293414c8d7805102911476002811d02a61c54333809908de111c28085f3050601fc034971b03d6181438487990d2e1ad49b685650a391c5600280770e2a3cf400287151e82001408e87150132502c2da8f4b1e863d1423f888f26060894500972e8e2b01dc38a873123011e1644592e11e6d1cc638a811d02a601dc3c287310a8f151c111904b00a226ac891473185064f24369866708e62604c7a85a70b261cc4312822318591e1638a8005084208fc11185a70b2630b238ac11d01320014a0585b5047e169c97e87151ec656ca38ac2230b2630b4ad38aa282a7054c30341c5838a44da1cfc05113550716b4e905c82a704744c0839f12fe23e403b81c5115200143c28f4f1e663c8c782833702a61c543698f5707b60fa46904715847e3d4c11287148f0b01dc0e29181044601dc08e81c500fe22a41cf915f1302140404c85f309ce11cc00286670f0a1b4caac92ad0d261ddc0af83d90b264cda3c2c23f08422fac056815f164d1c5659180ad17cd0e7e03b81c5073e457c8c19123143e42921cfc077038a001479e81c5023a2604283850900ee01fc45484e708e6199c38a86d32ab20dc495693c90d261ddc8af822307b20e7c8e18587265d0e7e1ec815f0b26148445188a526063bd415d8f55051e05ec90c80ad073d1c560e28077000a08fc210915f04461e120e2c005023a071c4bf8715042a0714798897f0132502c2738f4104da205411287891e95205677d8f0d1ede054c4904715800a04740e38099281625fc034854f0a0217cc33381eb28b2109cad08565099a4db435a854901561c5210ac099281611ac33393810da608523b7c099281616d623586670da617fcc7a41c7838e181a1b8cfad2cfe0d1a0e3c07f038e047404c940b00d2153cb8d846b000a1e0c213806d2b42555c2da849f063a1024285936d0dde02ac35a9400838f047404c940b00fe001433381c7054f0264a0585070a125c6c23593810da617fc95682a729c6382c1a380ad0edd071e2cc85a30a0e026411f842700da5774ad09557185a071c1b88409322e637c26f80a902be335238ac0eb32b9181e00280d68b9b08fc21385b7b23230ca1d8c3b11841071600281c501ad14762139370842b17fc2a7821504050d9ebad971b08d6181c35a88bc838b001408e809928160714034854f0a3a14d408e81c50132502c034854f000a08fc1b3453583d61ad49b68565176d1476002811d0132502c0e280690a9e199c28e80210a92654429a451d8132502c034851d0a9f11ac2ff8e0b08261db463445498d2a4a84b8e4535847e16da28ec099281611ac333878311ed1466240888b25c2646444241c5800a0714369823f023a0264a05850506cf169c1f4991923ee270461041c5823a01fc23586672ab20264a0585070a12001428e81c5255a08fc1b385350e461ca4c8c85190a1f143c8274519884e30dc28c8c2a8a6b) (ReplayFast.packedGroup 6 0x4584c1d835711223bd41b6c9c103690d9e23580630a6a01249d380371192502a1aec977118a502a084c0d502f22a0406c8109000a25cc23580630a6a1ffc2a7434588d6018c29a809d274e0802191c09b00d224044c0414d829a465a018c01d0061090e664832706d9080604e842483ef2d145a187c71679077e031846b0d6612e420941c58d1e093400f415389be4852054c06d015104260028109038a036404381530d1e35fc00f41538212071406c806301124dc457e85ab08d6581435986b500da0014043853502f22a0406a821902a60d141f48b850c3a45b486998ab22b1054e04297e9096e0c8c1988c1f02a5071608480d901122a42084c1790211052663d8c6f06a2320a084c6670292042434780050486036402482332e0208040168ae3011611acb028085038a1e341b380d4838b042423580050486036411980630116581435a8535045e0214bf480d48213090c0a4928101b20354031808b26e211acb02800504665c041178667013625cc23c921f2dd60fa45408249099a04242da92fd29fa077c0fb81c484870524235800504861a3c00f928d12ce006c01681fc84870524b438005029203640248063011e12c4235866704864a343b186c7080a16ac26c4243800a036402481491bba090c23586670c7a07fc01681c115c61e34235955907d2035419984790326043c187424388d60274126809d08d6199c31e9419272a259c1b88137075e253412186cc86af12048b0414982f205220f0cd35056a334a0a9c09d010a641c333872f27ce2b8a0a4d4e701b200141ae8721029207841f4815283c3018c02485f903c2022c222937102c35c4401b41539a8612c40b083570b2e16740a9827331c1054e0a98b708b3b0f6c59c45978e5646bc59f8b430c362c7a1abcd4322da165c1ab86b51656459a1abc59d16920acc59241619a86199c12b859702c20f6c53a41619a8646bc59586b50ede29d448d816111f22b8a0b0c35702c11dbe5998ba482c32c8c15b8b4682930fa41ae872129ce11ac06c81610bf2022cb0286b50d66052465687891a7660043b74789856a1dbc3e48cda8b3b0ad45a887cf16a505260a4916c82c30d7439094e701b2018c002804908d6023c0b085ab0b3a2a0410c86b90c3916763c48a810c390586235916d235e058459586b3080a16ac5ca984325f9165e8b0916d0b2e21542404363906e34a467b83631a190d7600280d929ce021423583e915020354452835d0466022cb0286b50d660d9c10c85a7068a20b48b0916d0b3a612a1aeca8107d2001400f8257130216ac47c882d22c245b42ce984b0ace0d72452ca8112fe16ac97e8a7c88f311ac1d7975886bb2e6c5ae8b6906ba11e2446cb79165e0adc5a7485d9f5a59fc60e4479a2c24594226847910ab22243fa80a51f8120ee80391fd29b247b230ec61d309520de5c58b6706ba2d62416cad316aa2d8c1ab8b56905333a473b8cea904b315ca368c428f13018c3c4481596522e6c5cc8b9d172a23ec5a6478988d61acc93484128f0b0f4c32f476f99be0ad469e473188d6131c28084130d6615ca395d16d14f62c0a38ad7070c3b35a45da8bb08c0f140cbc945cf88d61acccbb84128b6b043c2d0420988d61acc1044565831e33d22a7d2fd1099151e65886011b3a1f146a545358e7e5c620e2c1c522c11476235971b1719146668283591a4513de27b8d171a6113de27b836906ba347a27bccf906ae33fa244c21705521b32203cd590c2a354a1e7c43b0d990db61fc836d04810ebe1e983cf0d990db690f84f686c33fa42038fea844f366c6cb87c91a91085659797e1175507168b2916d0b0a070a0b2c427081905260a4816182c205947fd415386da2e4a08ec11d18ea0d8468383591a4905367ec91a931a246820a4cb8b16760db45b7411d87aa33ec63a40a9add650ac9b84005829201dc8bf811d0132199c23580a9000a1b4c2ff8e0b145e25aa002c11d01520264a0584fd0cce5b7c002828302de1e74c19812d825a0d3409682f5078249fc1d7412d875a0eac18f927e800b05248b08005025a3c5c08e80a904da199cb6f8f0711d208fc04c940b11f220ec28c412d82924584002811d015223a411f86672dbe0264a0588f9025a4374844885d066e1462096c14922c20014474823f025a21744e083e917d104b601f811d0132502c33380a92dbe052400288e909ce095c8b090a7224a26fc0dc82d901be05340eb882d025902a608e80a90132502c0a9854f00d208520a9c099281614143b740a9800a052479f8149000a23a40548149221244140ac88252c8902a600280d7023a0524ad78153044e0a0c00288e9047e0714b8d8069023a0a0c04c940b000a199c2f9975b0a0207ac1a6860528b21c243cc86992e3a1cac1b383ad05f202a40758036844f054c08e81490132502c2828283000a23a411f81c58b4e449412c8bed177a465a0a9c14902a60014474823f02ea12244e083e91649054e08e8099281605248b080050a0a23a48c7918d02be15f41ec92928293052403b815321d50526002815300ee3cf403b815302920474113803f013225f403f829b038a088c635904a844f054c03b90eb02a604740a4800500ee147411f84211e7a02644be8547050602644be809503a6089c5f58259224514760a9800500ee3cf4303800500ee05240a9823f012a))) (q (ReplayFast.packedGroup 6 0x40613f82e30f320e9c1e58f8e805b00142d5802d0466012413f972532aa11ac0318535320e0c3c26681d502021e643c987090a021092080d70b32221a6a016c005009209fcb92995508d6018c29a82e927de07f401680ed08d6018c29a80d52eb6064c187810f099a4bda076c27f2e4a27c4a0640a98cce001408480e701da042c12492fd0b4e01ac038846b32d6040405483c50431042ea06839b28e50406124827f0392199c00f93ef11ca29641be839328e65c2c09e928b32ca2052076c10901ce01ac076810100c611ac045960526e2042c24f8149a81626040f3410b800a012413f972508d6018c29a9907075e1ad41048005009209fcb92846b00c614d4333947301aa08640c6820103e1040608480ed01ce0bd418282df00d6042c25881008217001413f804903fa00b4182866709a2127c57140ed8212039c035810b01530014024827f2e4a11ac03185352eda08ccc838667011658149b880a909960ebc35a821901326244a3980ed2815042e002810904fe01ac073995508d6018c29a80492e4a0ba4187810b020e4bda085c00500d6039c084804904fe5c94258995508d6018c29a82e9061e0b7c2d384d901ce0014084827f003e0b7c97e85a700d60124b92846b00c614d4c8386670216132c1d795cf0f2651ccb8582190d7205243ba883b070e0d0ccb28b9485bf0014084827f01ce05320f7c6670f260d0430341df86b20d8412e91410af644fa073c06b01ce001423580630a6a199c0ef8323054e079c57140e7800a01ac235866701ce07bc11981e314160fac1e383c50da25d6406a822f0466018c4c183b5081907be00285df01ce2ddc035804908d6199c0f7830505ea0f1c1e186d100c612c408a808f080a04020fcc1f920a205f485541f9830e05fc80a41ef800a042413f806b009260942ef80e716ee169c23580630a6a2b6c1f595a9065200b4a0581ef2bd6127c24d84d883df1bfc57a8b3681cf0014084827f00d6039c0f781e303f20b7c965836685bf1e4c1a083a683f300140f1846b0cce07e43c9868b29fa0f3c1b341f9800a09fc0f181ef074e4b2c22441e7813203520efced112e60352073c005021209fc2d392fd01ce1a2c1dd40e7800a042413f806b320e177c024834524d6039c18282df25fa169c031844503be0d741d341df88d60014084827f281601aca7f81df060a49ac024982500c614d4c83866707920d0436895eb085e126c080c5a7022a1362073c005320e177c024834505be09fcc12846b00c614d433381010f261a2ca7e95eb042e1b3418780e7069a079c21d89772dd9079e33380c90911040600299070bbe01241a282df04fe4bf42d3806303f211140f3835d021a12c408084d885bf018c024827f08d60bd4ad482df005a0ccc0fc940b0f26142c24f92f68893502c3b98366888b26a44f982b9131907e613f81f9074e00b41a687732815109626680e711e50fe6cba8d968777352464f82b918810ebe33395590d3608263cc885880d716ac0358005021209fcc838667075e1a5434c80850f321e4c104851d0e11082623584c70a0215bc571856d004608221d7c06b01b2001418680d706475c6c3ff42a78a021e42124c32705d107c60b983aa829b239457f801e80d71684153806b000a042413f834f0cce1a7406c8099281a012c06b940b07020e6c56d8b6528e653fc191848703c64bf40a641d398ae1f0c3e68c58829b074c8cb814d188e30545f68c43188a1c341dd41d3904a05960a68f3f045646420a6c14d1e06551c7a1414d8456074a035c5a1054e0014084827f0cce053434a8699010a1e4c035866715c6260404c80d2829b042415381f1029a05943c982490a15059615381f1029a110c002810904fe035c03481650dfe128c4bb83af074d0596084800504fe0a9c0f8814d01ae01a4221846b0a161dcc1d389772e2205921d7c201069905363338ae301320532153c005021209fcc838667013a502c28e85070a1256bc9f395eb054d07c6002810904fe199c0f886950d3202143cc879306ca0ebca05806b8a161be424f842726e20064a88806b08be0b7c66492fa875f006c016885703fa3324a7e41f1800a042413f846b0cce07c43c980390d16206caac84252bd6502c124c49f176e035a0f8c005021209fca7f83af2816177c06b8249088a05240f881e307f20c8a222c8e50e9a0e9c17a877306991096b3e89fa875f006c016844903390dc65cb8bab0fa62de21b2c8e50ea2007a1acc5910b0a452412e8ff284030f2cbac4149995a151c31089a7057218043e68d628267366c6cc87c51a9104260028109281a04cc4bf8174826704240028133281a0264a05804b0502641c235866702ea0fa42d383450a12177c2a49473038a022cb0292fd0d6a05220f0c6b903c104ce00281330bbe0424a069907061a035cb8d820084931ae4c3c91e0840308040ba413382120264a05800505025034235866728e61a544b381c50f464a346648aff0e16544412485cf02650d463e3960c8293078464641338cce1a541f480050282072403b86730d3a035c0ba813312ba4db42d386b506e20d440a483af16d61d541b28d4486a30d4497f87d30f8e322c68483591a4d0d461a88b6b07b614621a8cc8718fa0d4463943af82920ebc21285ad0c2a172cbc585f4884b34b41ac8d10875f34bc1ac8d1486e3) (q (ReplayFast.packedGroup 6 0x321c3e38c8a820b17a40828bc283ef070cc24825b041107be002803900ee00b405a805f02121a3c00f8151281a1ddc04c83a10b4e4bf40e286bb0386112c5f682b718c1070ebb4829118410546002803900ee00b405a805f02121a3c00f88e508be4fbc33380d5013611cc4c0881301b20124bf381c3031a07148c5915f012a28cc4c392d303ee37cc0a88e308387007c4728727016a13941d0918b0b4e4bf40e199651cfe4f9a0f1c421191a32543e98c80821f53f41e983d11c75042ecb283708213042401c802d000a01dc926827f2316457c8c283db1aa2356430d8c22821301dc01680b52d0e017a01cc66700ee00b405a805f0d1600142eb85df007226dc04d810a807301dc01680b500be1a2c0028039033a07bc100928103c6035404c940d00fa022c04389510212043c2998af0840300b403b80b500be1a2c0ce80050d22080c10080d5281a14cc10c91c1138a0eea10cc3bb309208241ed825b1909080e34586910f3a08062d392fd077507be0168077016a017c34580d7033b199c239898113262a72084c5a725fa35ca05ac07f1d4d017e02f80050cce07bc002810900be02d40ce805d0ffe5d2c17d83ea83ff0174ba581f187d209241f541ef93b21a6202fc0b503fe026c4be8109000a07c402f802d00ee26042b385ab083a462c10081ee83ff0014333805f28e603520f8c66700be1a4a0f3cfe1238a05944e8405f805a107408480b5005a001403b819d00be1a343ff80c90e721cec75d8e5f136a37ca02fc0b5033a042402e974b013625f4002804908de00b403b86672ab22a743d9918b2bd6017c047977524d616ac31581651b9d067605a80d512fe00142ef85d708de00b403b8667013225f422385f30a020a9c70d885b1d51042e06a8667013226da084c0050cce042c00280b5021200b403b8e7f0ffd04260028667021251cc0694109800a02d4237866701a602642238b8d054d017e024823303c6017cbb640b5805a001403b80b5009204240ff96590502595c1018077005a042400281ff050259641f4819d3092079c1ed820904b607c2104c9c522650676084800503fe0a0433394732cb2177c2eb83e90b5253fc0f3819c840747048e9913d22da287c85f41ff80ee00b40ff918b0212199c00280d504321a4c13f83e90406204c1048575083a07ba10cc98109fa175c2ef868d1bb508260168109000a035405a898109f613f439c95eb0401080e03b802d231602544c088f922be0f6c2d48d4909ee204c47285468403239420e8aff15fa50e20ffc109005a001403b86670d32175c2ef80d5130239fc9a841f199121f34643419d833a151c39d935112a9079e333926b0d31042605a802d000a01dc33381090132503414094730192169ca7f92fd231607c424383e91346079c41481ff104a0acc6518ca50f8232820ffc08b034107c6084800525fa199ca3985a7005a49ac20e8d771a6a1f3c6ba4109800a07c413f83e903e202d406a92fd021201dc0168257000a09fc8c591850b4e457c1ed8d4903fe204c2a341ff91ca07fc94284f683ff0f6c3a081ff043a226c4259303114e223c3ec8781090246da0ffc8e5009207fc2d985a10762351c30b8d4483e304243338698831b07c47e1825d2235042600285d7005a199c0c681090d1a035404d8473123e197a084c18d250a00142ef85d7016a012401680770cce042406a847300ba169c97e918b1026247c6e783eb247208ccbb741f184b609cc7d8418d805a1074016807724d6169c97e81a12315043e250810e816b02d4016842101b200b400280772cb2503414083e901ae260429e85290e721cec0f78eba82cb46ec2c891c4816b0014333810b005a01dc210818d2316169c05a80d725fa26045b281a0816b001406c85a7050253fc04c8077005a462c0c684210bbe175c0f7873b0d6e255432f93e719924bf40b280b483df02340d086012c19079e5b28954834335e46bb87c11ae9063601680050842177c5bb92ab031a169c97e894b185a0ae469a418d800a199c0c682810d2d063601692890cce091c069410991ca2ddc08483a722bd043e08684d6821323945bb811c805b001401681092b5e11ac2ff8e0b0ec61b4c3338a2f2ab2176cc83810f03aa07ec32593f10e3656546188708821f1b4c23586670bfe231a084c02d0da6199c00280a98bb61a4a016c02d01524b2c4be40a9800a02a4024802d159e042418082fd05fe01fc4b993a71d8238cc70e997d03420aa4b3a4109821211ac05480630a6a001401699070cce043c1f44109a59604220c5c2f704050526b3685368213052423580a900c614d4002802d159e641c33392d315c613f427d93512bd651cc34c88f90b52042412b818b02e20aac416418bb0920d5c44487f51f820aac052414988d602a40318535000a00b4c838667021f1394b2c85df26a2062a080cadb19920c9c90f89ac81530014054948f01b102a60168005320e11ac33380a902024b2c9694101800a00b43338101021751cc06c41098e5a5f8a080c0050152641c2ef93510291039e07f848881530c1c235866706165c6c154956e80d713ec25a402d800a641c2358667021209fc035804900c614d40739725015216ac016824907d60f1c1e280ff03de3e3c398850e805b00142d5804904fe5c9423580630a6a641c01687b703de040438484c72c8d) (ReplayFast.packedGroup 6 0x4b6444988ab26c25f6a005c4511c9a002c23d888f0522221a1a0d69b22a90c4e8d3859906250c8e12b827532ae4592183c2ab231e02dc8e7905d016e5a6c89b42df8556035c8c782ab060e0b7a18cc29d2fb50b8e8fa859305c50c4e13895db1112223c44392d92606237c8288e8f0eae5e52183c4190b4616646b942e39222455216fc0b72386473c82e82b98b26244489b42ab8362463c15591a5057259648b283d9016e460c2cc9357111e22449818ef52f610ae60648f43320243c2155c1b1231e46948cc82ab21e20ae4af398a922ca09f48cc85930b46327c12f91288573012c05b918301923d0c034846d2332164c04c85ff0b46104c89495b525d2097c582821d006e327ca8a81e50c950aae06499011e8506c60d8918e8537002c148d30311be1d5a0d8c0d9016e460c7e8950d036109360219406840f09dc32b829d08ba2f9443d92491206245ca42965d0d4e081caf08057077e4f32089c113057d091eca38df084871f1c611832118a108d60aa81591ff1053e0aa8ff9029e3e5a119c29704ba08a49c2422f82d613fcb68802b01ae063e3d3818f018a257a113c7ab1ab90866c9b87b90eda111a0c6c88f110e237c441818c842716f47d4406188da01a43d5844d0b0a221c03095e911060a3c2f6936d2a8a104a0d8d5e7234e0764894406188da01a42c284590f56223c44395e911be220c2f68061082610c40d84209a18a0dda101c29522a908061568b4e83ff49e455a40398e3600e41b241fd994e1f2464241f78cd218420e3c227038e1f4c3e58db0838f089c6ae87c71ab102d669b8d890f923632054c44109fa13ecaf5869280ef2eb45d5405f9b1236343e08d8a805b34dc3e88d8a8043071c60e809d088d00160fb802100be00b403b80b50da6199c239955903ce001404d85d52ba207f41f489c10b5602a44ae81771a8607fc5ba8599238107fe33381771a860dc438d89b683fb00840ea800483ef008402f802d00ee02d4369866708e655640f380052ba24bf40ea817915022132054c0050042199c36980a883e35eec42e41ef886e63d20f3c29b0925078e2c784be802f025c00b41df84ca23720a6d26b029907562ed83fe838b3304010419d88d207520c6c4591985024e2e98c188023024c00841658c2e0c62087c0852d5d04362d787ae820b09cc701410186260eca076c4393295034ecb480e680bf008400295d101a900e69f8923d046a007a010c077005a02d402f8005004200e4a06839b07d100e603b802d016a017c01c879d07d2008201cc02100ee00b405a805f000a035404d80d3007207fc0028077005a02d402f80d50136034c01c802108e60c843338421021e03b4080810481a7001403b802d016a017c01080d508e6026c069810d020a0c9c4dc410d88e6199c07f81f0820b1a3c00f8395038903b6121954a81a71a2c0ce40398cce175c2ef868b136d00860028021009600e414080d3013225f403b802d016a017c23785ef281a25ec00f897f020a03240b280ec820b034c010866708de02644be8005009600e4a06897f171a03b607681748043034c03b802d016a017c010879d12fa063420e89a50d1e284a010c0d308de00e403b802d016a017c002866701b2012406a809b00ba04148c5974b03c6079c0868021130214041178233016a022c73f81df117a1c2494197aa821b08bc119805d2e96041404d804908de199caac976d032622f404588730b664abc361810d0de21bf42b987a304fe538a0f3c46f03ce1a3c0e2801f27de25fc1d0821332ca2caa0f3cc490e6e16cc0fe827f0499078e89c8fe104ba079a0f0c6f10dfa1e8a0efc68f0de21e64958818d191e325430a8c9082cb0bec1858240821f46ec7a991d522723f840b2848100764b8a082d2a925021c6c17480210f45034e00280d30072199cc7e804b0502503404c8077005a02d402f81052502043c3ce9657146614b429992730332035c4aa808b03be474c831913d22da2f3485f41df83ee6124104825b0401043e00280d3281a050403b802d016a017c08292810eee169c08781df08423324a7e92fd0211077e00280d325fa04140458077005a02d402f8777281a0504333803931fa043c2d38281250207dc0f08c8c821f47048e988d92395034e03b802d016a017c08292810072199c0ef879d01a6026c23980951302261c8c5852d03c61a3c1b8810f2142271411341e380ee00b405a805f0f3a063404d866708e6261c0f140d383be01dc01680b500be1e7408280d30d1e080a069c077005a077c05a805f0f3a04140f780d283c7199c34a800500ee00b405a805f0f3a457c49f820107b61cec35b86b313425eac96941df80ee00b405a805f020a4a0400281df04fe1a3c8c582030b4e078a101d18b22be034c1ed808b1a6d077e2d380d503be041403b802d016a017c8c592fd021e01dc01680b500be4a040fbc08b0211078e97e810f044d077e03b802d016a017c8c5810525023324a7e85a10842078c0ef810883df06348c5915f07b60dba0a8c08d06a204266ba8d350f920232082c005007201dc01680b500be0424347801f02a20264a0683a1020a11cc51981c4820b01dc002802d016a017c01c81090d1e007c472815100964fbc22f8099042650341d0866701ae07bcb2b852d0a6606644aa84470d7607dc0829849040227148e0420187b6)))) (q (q (ReplayFast.packedGroup 6 0xa34166808912750b3622686632d665222146d8ef15de5db4c17954a840b5c6c73f418986ce04be7bb89111f5d047e043800b01aa0174367844d0afe11f4444888f11221fd49818ef5016e04bc23692bd1f82213c0ab8ba68123024406480870006002c0c4834f04f211342868289136226cc2c395631112221c96c828d06c237b46f48f9d1fae1074c919795023e0812146c0b706c23f2c7d7950d239a572a0c4c44d0312615c2bf847d26ca09ee44889391f810626226857f08fa22243fa818902ae3f020c4c27b1b7a4392097cfcb04f6457a048c0d50006021c005818932ae095c048819903f204bc3f182ad178d04be14684370882139c2bf80b7089a11f422588872a1a04bc2024091b2ae095c27f8091051b0264226857f016e11f422588892a1a2b8c96c86550cf64ee448890d9244644aa0c4c56b031206640fc82871789062606a804713c6000a048d05906ee46d2043c2df209a0324048800b0006021c0c44221837e5ac2043cfcd224a09dc043937b214d021e13b816d02aa4af49798b410ff216e49be91d702f629fcb9b87a7010e0e1431e41899f9a09dc8b0815b030702943fc937d0875024616f904d019243b4138800b00060b7c8268e811d0a14347e680912c461fec3f992f111be08840c1834f0312543420c91952aae116432b88ab2a8617b42e385bf0d461eb4b5883f32fd508868768fcd0016000c16f904d2c461fe49be87f30ff620fc9788e811d0a14348bf8183069e12a485384ff02aa08848ca847323ae05ec166912484430fc404882712f86047c4559543040b13c4c2c4189a1da46441f685c306b2021c5864183a1da0a347e6916102b60f64b1187fb10e24c0c97882711d023a14b2d8105190a0a3c102831f1c762f148ca8189030605fc45597a703a2088218fd1612e620c7c63842df8006002c21283cf064659648b0845b05be4492212c18721da09c441a84772a1a10948ca4477a1da09c40c3845b23220894a518295224910ee2c197c086ef161c1bb41178b06045a217d6b70e322002183c5111009045e22d84f5028e045a094c2371969045e094975c80df0c0417f806f12d1000e0058003233a464c2bc8117060d0ec6b5691aa822f46748c9844d0762415406481171fa90ec605b9187233a15e422684e9030e0ddc8d8846b08fa221c217990a875f15dc89643778e1e120204bc0012491004661e808b1ae1000e00583af012e11340018e8d1d122e24ab18889111e222c96c930311be4b8489389112b965ea4827871301923d0470c919b002264f4b9997a709e613c433c4011889a2e24ae5956311124b64bd48713016e4604744919f0bfe168c6ca8a312b6a522433184f11669000e04b83af001610ec2748579089a11fc44484890022121c001837708fe221c44480b709d215e42269489224611b403483b1225e17fc2d18413145a12eca9a84770caa5a8a001c44d08fe2224c54888b25c213a4001827d0926097c4d9948889273c8470c912a800711fc44592e1111213a422691191e62459c32e94890456000cb55448988fe2224274844d00220324243d2d9206e097ca448bfb136609f4822444ba0962444891443b801613a404b8579089a0ebc21d847f1112168c51894891e421126c8090d8876313a42bc85a307611116c8090f6887710ec274844d016e11fc4448011019240dc825993d07fd10ee274844d00220324202401188fe221c05b84e90af211344888011224644bc0c3990b08d610be32a812e880b0fb481b93b91486217a1ffc0c92a1a415a16dc46b2f31025e1d7800b080a025c892825f231a15f42d1835722c209f4b1a4097885e101479f918d001643b41ff8223224a025c32e82db22fe10ec0919194887701a423985ff082612ec44288990fd90b6e79f803f2d4a1f9c16d442f880a3cfc8c6800b209a014444a912487ff08fc1f683fe880b0ebc005851f231a13a422d8187080a4492212cc6d224910169d08295100202ea1e4c0b71f9504f624f84a102790ebe1e4800b080a3f3c23f88890af211341d78fae883b26cc4d894bc875f13a41d744058792002cc68844d17120d821d9c3b300210f3e1e78fcc87ff46441ac90ec879f116c6f891248793002c7e6985523190efeb2c852e87770e6c09b43b5853a3362004d9192b69000e00180092a690ece481854b29090c1e2d18306876328b45189548875f52241bbc5a314610dbe11285c331f50d9e22683618bee11f2089c22b02250d7663282b719090d662e1957a86af0f6484f435182ae29c21a2d24b0372005c4cd9528868719245d18652868300ecadb419f833e4b42191c25704ea655c8b042ebaada0bac047430782362c12155cdf12251002e8d2800b0556468c8c796ad1e850aae155918f01920a4207bc0f720a10b7e1ec865d052a0914427800f3006211a15ed55105790aae8c796191fa10a6e13a916485234144b4d91288363223c14d8886801706c48c782ab05be0c1c005907708a20a447b5805129b63daa148d0772a1a480c14e8419008e166414891132cb208dc8b28cb507b233643728d36852341dc901829d05220c4c8b2429198fe095c1484313acb64c14be04291a0ee480c14e816f22a60ab4b278c6d169e49740d198ae8017463c18382df055606c406b83232a1a1064189907b06820a740059659046e45944278847108a) (q (ReplayFast.packedGroup 6 0x62a429ec15f11410ef6001828d0b324bd4444888f11224b649818ef5077a152488c43bd8cba2fec9d2916c81f71754263827d2e760b8431b853c807f16b42da8223007e000c138828700d20b6c26388ff2eb617fc34e846908920b9c419828f26da22e418d85690da21b2433786450c820d342cc8c43182a4cbc61f8c470ec21f2407d83bc8b6b648487745ad8c2602dc00185ad039216d422799210b321204444888f25b2492c46f81bd224d16d6c90919e8b5b1114c8090ef08920a5c001825f089e02dc97a91012ef6604c10fc889043e16b496c87132f510b9605b915f07b2000cac282e5052e448a2d9c44f037b48dcbd4871313765ccc0de85ac850f4d2405b85b30006448c14393572cb222248af92d91e9a5ea22d9c0b7324246022d6cd652bbd076605b8286800702dc00181d91e791686bd3930524ed07660ec80b70006461a0ecc0b7000611d400291892692076400180b70b4243ac02582812cb2595c8af90a52f4a448a2d0c0b70b41076605b800308ea00140ec99212391169e253969e83b302dc00191810b4e0764001940d0282113c05b94bf11223bd4b22918a8b4f000c05b85a121d5076623a8005016e000c0ec91c929b23f920ecc003016e0764c908fdc83b3113c05b81d929b244d22d0c1232245164628284468533096449294f4812f025c790400380060a647a344e38372096441c429980064d2423a80051e920a647a08f21052e138ca06965902d63cc4b9f8f0289c711d40028f491e420a5c78a964f04b23d2c92e8bf6853311d40028f49089e52fc444888f26fe4c0c14c8f1500963c84bd38f3108a624dc781429988ea00147a4844f053252fa1d8d44d19050db61158596868f64645f84061ab4653d2001ca2306da01848dc847500060f84b0885a9160a3524ace923880c30db41d893571116225c030836d068e46c48dc80692e3601fc2ea85ff05b656d425d84c7043a166427187410c96177429ec7090f6614f21a3c36d269244b4034846d00c2113c9ab888f11164c0c46f88972f4e5ccc8b485ed2cb2104c1a3919c873f0f848da436d80c24d24a06814126ae224477a839f0b320db21cfc5990fe2590c8d0406180c224cc1cf8475000a16421cfc8c1044611d40029057225e11441cf4061a6920184c8090f480c3168423a80050b4e43dc878857f0902018487c45a78b42088c23a80050892048c21d95b28b4311d40028449320243dc14b99210b324d5c877888f112213e49818ef521f20db4b6e978107c2095c0bd81b5005604e40a190848b3b595cb884597807a4fca2c8d0251d5643da2c2c5ff08d64eacaaa84d08aef4dc416d84268acf164c2c3907089af1dfc1ed867d05821f5432a84d68a9f4594bd3903e8a975d7c0d5454987b25e82095c7330e6a1aaa093c33702fa04ac40094c1001e00340938252881b11a4206453d88de131c2ff933a8a6b111c27d84b50de21ca49f2452f8e7619d228fc17b06950db60a0816f06d914761f489c115cd13d627a80028a3702dc79e440da4ea10321a2c3352925099613283448a331af4209450b88da01a404d8979098e5f14ad044f786125dca005c73f001513d6030934c89cb1bc494744dfa5d21344283813889af0a3cbc344cba68e24da25fc6610e09125e3b8849686bf0d7c344882c868f12ec4944021868e1dc401044a9895a146a250c44d0af25b5224bc773088d124ec4c8c5c89135e5c14e88d307fa213a243d001092e3e9223bc09126e9116611b93ee823f113408f443b8afe469a212c5ed2e663eba20ec2770122028a208c0bb052a0a747de440588d258121e7c6e3000a1b82048c7fb01221fca1c2c2731c3e02921b3d2612c450d86a7e81c686b3329c2ba87d30f9a28e464282f119510c8e14a829d229d0c7e33b8f7682c31034b058160831f1ddcbca40438086508a092d22d2909047e2289836812f0a7422e866104ba08a44778801012d021e93082ba80171cf420840038016000c0438125063e464cb2c90f5225a02dc8c3844d031e09640649055030e0a5463694a32362089408f431f8016000c043919322d20c7c8578a1f22590c7e8c9812502d645a41ec844d225a096c43f9055019256944ee418fb2023d1a092d1931faa07cc092411faa1a46aa043c003010e047c8cb818f2cb23d2cc8090f885bf64048424287b20243aa0c7c087232e002c06b818f016e161cab18889111e224440b93031dea0a1cbd9954721350a3613a825f22310a1e89190a52f6a457a0c7d197023e021c001800b01ae0a340b584ff016e02642c395631112223c44892d926063bd40c7804b015e095c143846d059a111cada8655043a550444085b9094e5ecc88c88c322d50a1ebe0915e831f05ac27f8287015e00740c742cd89fe11b40b5974f0aca257c97497b92b410a3605b8f311e7a161c103d563040b223c44893031dea5eca08fc08701b1024698188df245a081a043c11f0192021c001811f0122596400581bf889a15fc23e88911dea5f040c4d0451222446208fc091010e002c2268003023e15fc23e8889102e06240df820528e23e22102c44d08fa22243fa82770ea602920dfc44d0afe11f4444924b25b20d3c286816d06ce37b46f48faf2b965ea438982051fae26ec00a81bf0599081638985b9016e3f2c2368de91bda081402e807f0a1a54342b28fd30b76) (ReplayFast.packedGroup 6 0x324825429f852a0a7a13dc03f000602dc7e580630b321204444888f1122492c9818ef532e23ebc32e89111eee06ec13d82cd917205b40c883452e6d09ee00180b71f961664031846f0ea614547ec41bb8b3209ec240403f837600fc166429f909e0a7c42242cd8006032482b85990a2d077e427949d108900fe0ef96590006032401f90450b32120444781eda6061f8c427403f83be00fc234829d059a5964146403f816e077cb2c9585007d077e00181ed32ae05bc12b80c9016e1f8c0ef8469059a286c81242cd889e000c15185ed2c0a1064880969b2ef6185c89541dfa1d6112c891904b0aea077c3bb8402840b05ac29d41ed800607b4102846901921064b0285ed0ad60a8c15ec99720890a8e227829d0632238446f83fd1012223c1609485034e11f2102c0b7040a00fe8af80b71cf6000c064859920961204465803e83db000c064856b03da4ee488041ed853a113ca7a91012ef6604c44786172606213c8b341bb837607241e483fb03da184c2cc8fd70902113c444888f077a3eba0f6c1ed1fad06ee1e482a303763f5a151c5991fae473413c992283db16647e981ed1f5d06ee227846900061064b0285ed03763e7214fd22d24ba5f5cac14287a312016c82b42318976584a10fd7a907be16ec3bd8159095a4ce40f180f509d61bacb4640b9853e02e2103c01303990816138827521cd07ee064800283db120444788df089e0a5cb99825f2b96185c0ed4121925e0732029d4bf1112221c00ac7eb245a630c9244009844a138a001c0090a36002400a8ef31292000a00ad3490012000c0f68f1504e2002400181211e86558c44492d903da3c544438883111e22bc9818587089a014c00a847503f63d1419c8f2083f73d0c034846b0bfe0b6c7a585a90976135cba18f311e063c84bec97ee83db00240908f4300a6005423a96591e423cc450f82cd1e0504862cc84810006002400a8f2104be01a450786551112224496c924b1dea19f40f68f15275e0a3c9b688b9024107b6004801500065964798877f1e9507ae10e863c80a7166400483fb00a63d2207dcf152cb23cc200ac0091e82162c0048f410012000c00a8ef312223c8200ac00907f6370c6e3806901f63d0c23f8889110e07b44418f4903d612ec16d8f45002a3c820f5d24b000611342748009094205ec790936d29120a3cc9d40fb88ea036400483fb03da3d240348dc51b92000c23a857703d610b40fd8f151e42097c29e8f3104fa03ea0fdc00304e20024240888925b24e947a541eb88ea01a400483fb03da3d242bb8dc51b92000cc548f31040a3c5413e8f2104be03ee07d81eb084e3234649855d321903ee266975b2be208c40fd80fb061d0816004800304e23c8432e89db1e9507b60048053889e576c444888f25b2492c98188df00a63c82030d22d0765014e001825f052e572cb279733057e185c0de403fb02a06c200ac00308fe222492592d909d215e4226825f0cba48dcbd48907274a0f7c2dd877b002a0fcca4182a3051e0a4c487936d2a16147a004d349007e02dc001867308ea00248c2842104560184c9091812cb2457c02982bc80c3461433990eb047e2462004ca232d5a00fc0049167040a000a004c03f00c2466cb2c800883b309d42a4406180d2018423a857709764bd410f888a80c3076401f80b7230a4624115806083b3288c0ec81ed2cb2012c0e48475000619cc01f86dd084e5d4caab8a0f0b6215a4907930883db11d40018673007e1b742e641d9ab6a00fc0ec9921039202dc001822b23f6113ca7a8889111e4b6492588df037a452a0ecc009007f00fc9a4419d8762318201fca23007e02dc001819d2306462cab1888925b207b40ec9659224622dc8af41ed800602dc8c1956311124dfc8c584a92301067601f819d00d20b6c10382872cb2000c14683e908ea16a400186730b3227045728c83241602b44de81ec850f11d42d484bb26ae1664ada88871116088c441889721e2138422684a72e86538416f4207807e067403482db25d202644ce88891122492c77a8207009600dc0db8003324246848939781272e520a103c03f033a2674445889723ee01a416d84bb2b6a088c27084ad21dd067605b85ad033a46240ec965905c9067601f95e70b5a06740e49659040e00fc30980b7000611ec444888f11224b64925930311be3bd40de9129223215fcbd942078006469c21d820722d5087e44b8928807f4d2401f8a22833b184c224821f088900fe01f82870c2601fc17381c92cb215a4b8d8069013213e423484470bfe5d6c2ea82310be60b6c0ce830f098e45dc2ee82e126421ac49b680ad063651d22b4c0030b324d5c444888f11224b64925930311be3bd42b497b3223115a600180b72f6616cc8b542e780060a1c01f84f908d2184c2de84450892097c03482db098e12ecaf88099088e19b42ff807f2e3616d411182e7051e4db418d856928ea1b2408d80ad0c8a2a622dac09909f211a422380030b324d5c444888f1116224496c9303112e3bd4bd484e10b6a1ddc253816f307116f610f84488b6b000cbd990e4843f02dc001825f02460a5c9ab95b53026087c880403f807e000c2da875b2b2e16d6c90904e877b4b6492588df037900fe143800300d25c6c03f85ad0bfe23fcbad82db033a00fc11881fb061e03ec1de9163040b166410284808a93))) (q (ReplayFast.packedGroup 6 0x114c981916b0fc6596a029c053001611d40038005049a43da029c00b0162001c23a800500063f5c87b87e30b32011cc5d831322d500fecb582f72db5002e029800b007d014e005806100a61664228847d01ee0ddc894405380160184070812f0006018c23484510b32062420c840f0bda2ffc02991268313000c0238007031a37e414c8189211a114c260418da33600248934189853a0a640ed8225225504be05b84512302448ca5f80f784b22492070c2991f5d0186228800700063e7487780471bf252fc842888f08a64c0c116400bad7e02c423a8007000a000c07080f700c2002c08f80473176166415687e307d227042d48cc68017000c03184190016001c22880b100fe11d400284f908d20ab43f18ad9081e133426385ed0bfa51640088099008e62ec223896f006e1e5c2ce80eb2e8a095c341816b05d62e8465c8cf1169e0dd488c40118fca0042030c0610b3202c423a8007000a000c08f804731761204444888f24964c0c097825727321f8cb2d9118825f001c0018047317602c423a822f03f204960928886823f4d5c3878fd080c302c423a8007000a0ab43f1811f00c24d5a08fc007000611d402398bb079e0fa44e08ccc81ef02dc00380031f96011cc5d8599053a0c4c8af40e19f3a4d5c0038003008e62ec20090e480c3221c916888924963ebc33082a10372250438f82551f8205ec0be83351f1205b4a8c403f88a200fc25f80612a4a449a01fd0ef007e5492030c451007e12fc2c59126807f162c877401188ea001c0028f9d1f5e2e847eb4007800e586c00380032bee1664228847d000e224477a80111bf242bc28680070b3246e425897c122d205a4256815917210046003859900220efc8ce4011800e000cafb8451000e000c87a80b7230e018c00891ab083254348d88377234a11a420785ed17fe44b2008c00726ae08944479303075d001eb0c8003007e0044030812f000e0384a8684190192047c82890370cba097c2b395632a82222496c97a90e260ffc12f865d1112492c16592d92f52223c46f9303052e64f44dd97a72fe2063427484f309e20882003c12f01ee00fc00180610022596407083fb2a1a0324003907903764122003c003008e0324a86811f07f6596411b81c90c26001c2c395631112223c44892d92496237c77a81bd2f8240d2003c6572cb2459481f854f04ea5e94423901925b21fac925867b110226ec2dc84a7000d0386030803f01c104be00880f7007e018405880b7031204bc0df8587030e558c443922d0362559a0dfc003037e5434171412fad360ddc8a4812f1bf24594c489094837f02dc15c91c2831303dc01f800300c20044b2c8189037e161c0c395631222224477a81d92a1a21b489041d98b0e061c05b886d087906feb2c80b70006459413a829f226e54348aa418980c203dcb2c8451007e0a741bb916504ea0f64427829f2cca211c981817d25b2223cbca847d0eee15d40c4909481ef03dc0308011037e02dc00183ff05b506fe01f806101ee000c0df95631112492c43089c9000506fe219800281ef03dc00881872ac6221c9169567016e161c05881b180061f8ca86844a831313fc10240f7807e0184008818908a202c400190f11d1e09c405b91832a1a10648d388cb053a0a8cbca85ed0eee581421b80f72332274c0d894be81ef05bcb7180f6831300fc8b2856b03110186008803f00063f442269563016e223c4438fcb11be543420c8fd700c23ddc212955683130a7c89440e1800602dc8c18587016e03242254011807e000c00880c901c20a442cc818908fa22249bf93a905c1038600180c901c259640df82908377558c4488ef50495038600180c901c215fcab18889105665842bf844d05be646c488800f00020dbc86c40e1a1e2468c9ab888925b20ce4894401188ea00fc7e98ded1bd23f442cc9357089a2224445937f25b21fac44b80e11f9e168c097801103923ebc32e821f2b9500460018fd307da3e748e682250021038605b8fcb1fa64d5c4488ef51116225c4438883111e22bc981888924961fac96c803f1fa211342cc8de91bda1434070831f03760d3c0ec869d32e23ebcae597a90b76170413c83e12fca1d142c0854d0fad09e622695cb0b721974001804904f20afca408251043a001c3ae84ab2d6109e6226828f05264db4ab4817b0aaa0d2c25e84f32d61078e0b695471f11076623a80b71f9600fc7e886dd09ea3f5a070cfd326ae223c3f0930311124b646f48ded1f3a09e48e687df044a2424b0f867f0c3e10c432c865b0e865ac425584bd01c10626226845120a104be2c981d8807f00fc097800301920b94001858b0902222496c888b112e223c98187eb00ba132c7c488b9051e65c47d798e130ee0b0415f93e32f5203d43c581e2825f00fc172812f0006062418c84b102d2056425682e68633162c18c84cb20290c662c58df909a506262c5848111124dfc96c9393031104be2c5812e85cf2e040448a7885cb000c7e780c905c31d6c82742dfa04a572481b427b9f9e162cc70987703c6584c07a95372d1a12541b584c4807f00fc13d80b70132258c32a800305be655cb2c825701920b84825950d27724dbc33d42e1816e000c170950d0b32244489584512d3611ec86c888925b22422170c59908950b7e00182df01920af216fd69b223216642f8956085b7) (q (ReplayFast.packedGroup 6 0x3c0c798827b1e8d047e06781bb05260804a06828102d605040319659043e0f6414e804b01321a7414c818702fa047c23482ad025e058412d95a715510a66466948484031a7436e829d2cb2087c34e8157053205ac100429983b60f6414e845d04ea59940be8188852751ac0ec427b84ea05f4c6742558b066202004c69d00120a4c12a90f31df6088c13d888484ab0a4c06b823f0532089412a42998526035c11f8eef3232095608d82548527033c0d8427b942a1fa2004c00904f643cc6678f4484f708fc34e827b053a089408d82ad15350a46245848f15dd09ee78a99190b2d00260678009037503deb2780f680130384004810884ab2a9c2468aa08467061c183993881ab517c842400b80163f3a02bcad71fe5002e06a805700160342117c583052504a61bd84d88017002c7bb403fad76018cb6c400b84aa106c005869d055a1b641da400b84aa00fcb0385fd009204a4b5d846108361a7414e800b24161bfc27d82ad0ce2111c04e93230521002e2fe85ed08c2167c13d829d08ba1a7400586550d4e2384404948502f661949b3403f84aa106c01f8fcb04663f4201fc27b053a1a7427c84630b3e111c32a822f007e3f9a12acf7700921a7412a96bb2c0e17ac156827908120274991829d052325b4118c187046109e620b84610816581c34e827b04f10956148825485270f843a287ab0fad0a4634e84630b3e0ab4148849101120a74564429185263f9c14e829085270a74a3590070523166c2468cd284f71a742f0829d138509e627c86fb130a61ec17b8303041e5dd4aa642559f9651ac1198ffc80af015c068423182fa3e42093c147024d015e06a8f7700ae106c22e82310db2637412a96070bda09e413d99391002201c92588df2c9e301c7df427b97fe3eda13ccfab05263e9212ac0570462106c36c98dd04aa0a7422e82791fbe3f9c0c383e110d6599213cc29d0d3a48cc4008803249621e49c38486846308c414e845d2c0e17b413c827b05210a4ec9c9463180d0a4622e863884f7195c13886a711c20ff4b6e8fd884f30a7422e8fa71f56195c35388e107fa3784b6e4231853a015c20d869d04f613e4231859f046209e4805803f87c2166c69a803f19a508c67cf82311f4d09ee12a82791fc608cc7ff42799f9609c414e922907c23f6212acf9f04663e9202bcf7704aa117402b90f31fc2581c2f68bff1f71015e02b8f9c84ab51ac1bc90f2849b167c201424b93fe47c2122c59f23c626242014007a3c6100c3929275000e15ba119d7fb122d08c632b829d045f016c48b86a910061ea443c958f0ad9000e0018842845b000c4df422180060b4a10fc00322c108160018f3e83f7000c74041e380063a120edc00323250766001917e8387000c8c641bf8006463a0dec003232d06ee00191908363000c826419d80063a1a0c6c0032329062600190a6825f000c84841258006422208fc00321850426001912481ef000c8a140e1800643b205bc0031f990236001906c80230bbc04687cb0211002e23484f9088d001e491856c8007586405b801101c2002c23a8007000a000c7eb83ff231100462cc84811112504c008407f87c208ca008c003023e03240928003023e032403f85990006047c22780e1000e3f4405b8fcb083211b456c9557097617b47d782972e66004446d88e1009204a445683fd183e5d0c07b96d71f1101fe0038003023e026c22780e100fe11c406485ef1bde3ebc14b80b71f96106456c850b2aae131c2f680112e66012411b88e107fa03dc13f95ce823f113c0058f77025e413ca5f8889111e205c981818d023e06220c6c44f0016000ca5f888f11be038405b904b0832018c234840f0bda5ccc81b412f8016000c0038599008e62ec82283d90b4240da070d61901c2002c23a8007000a000c82b80c91fad047e001800700161ff480a81f927790386b0c844f0016001c00180e1025e07ec8279357111e4c0c08f81fb0016062682297a7206d04be0708125816e1664001844f00163f3c7bb93571f960174447888b08da237c44b8faf2e6617b41188412823f1ff4332901481c3002c003800301c2012408f98bb03f60af208fc0e1016e001c001844f00163ddc6f7859926ae3f2c02e888f110e11b498188df110603dc7d797330bda555c20984bb023e3f4497481e32e863e2427f96d7309a4f2c09c411f800e09fc236809b0006012403f85ef098e57ac04595ce81ef22fc7e040e18006001c0708047317603240059053204a1f6c82240e19f3a3f4c02bc0091f5d002eb5f800a80a7070c0ce400b81c2001c0058053000601242288475000a015c9ab8599110e22449168ef5017605f485884531399038623a8053000e00147eb406187c2091202bc0b108ea001c00287e280a7001c058847500ae114400287e32ac20554029405780c24d5c02b80b108ea001c00287e30b3211440018889110e1fac916958301760004006817d01c21ff40e690a881c3224477a88890fd60734be0916280af02dc00581c908a2047c2cc93571f9e61dc2a098e11112222cc7f89ef0fd6225c02b827a80c30184164800300160124cab96570b32120444881251dea05f4be0909a80c3002c003825705024d5c4928fae80a7222444387f5245a4824050400bad7e014c0058451016211d400380050006467c7eb90f71bf252fc02390b1111e) (ReplayFast.packedGroup 6 0x11c8d283751fa9016e0ed8047808e033c02380b1037607640f9820103e6115c02d88fd0fe64dd47d780611fb108067e5912326ea0a543fd93032dba462a0ecc59f2c0e105c131884112c625743598931121a4de20ddc047016206ec0ec887d1fa22ee489441d99f960dd48c141bb882e5aecb0381bb033207e44ba8a8d17b2482c35684fb1b4506ee20b960708ca027427f825b15c605b435681f32fa5011e023950d0212097c0ec8109037a0a547144047a842026402389630caa06ec084825f052a08940709659043e0f644278847249645c4116815702d60804358891d011229fa112c25f129d011e02381bf0376160c112994f0311089622d81872cae095c084829510fe528c1ec8225043e5964070429989162a32146c3d9113d09e62cf812684c7581c356884084b7105cb5d98ef25d251bc26f40d792c605ac08d846f09f2035c2cf91e3049a548c392874b24ea2bc42b685190845094e0c389c107d22a2a09ec465082a16149d598ef027a60a426f423390fa3f920efc59b1b9d07362cd8fd8833f061c2d1858f096212b457b819f17b906b6a18948c8243098c0dc883f101e0484129941d039906069738f0a82574334a2f8f64824f106c7724121a52e0292080d5bb28d102e60aa80410b1e12b4a6a953d1b521fcc3fb87f9085648b4407937d24b206040e681ad036a148c00680b90201035692d93908123033c08d4081891e1c5201fc58f06ed002eb2c8080801358f405880090016027c048803f0a1a0354a069659019e05ac150409180160024067963d0012002c01f850d013e02c406a965901323cc40ab81df04663c0c7a1808182d6091201fc00b001258f406784b102363d041b584ad06dd00567a083b31e85002e004869d0162005414e812101a200fc231859f055a047c04083b1001200540588091001604840aa80d1007e118c2cf811f28d6267a040c4630b3e047c34e80b1055a105c13c8081158500fe0588009002a0244005812102aa08cc068804108ba00fc8d1946b2306581c2f6912904ba54b4b99403f82aa44a49eb93d521e2460c373803e824302c4048800b002a0024b1e845d30ee3d04119919902420ae4b0385ed2342449c1f0859b2e6606d477a88e08243118c020811f0aea46841f081b510421fd4893825d014d047e20d94fa812f1f8c05d409180121a74058850d0b1e12c414e84ad055a33842478ce2802b0024b1e80b1002a1434005829902aa08cc04891b9234a637420d8417056102460aa8041053a117413b93751a9e0ebc3fb800d0256203c07882c708ed00560589877002a002c7468e8908ee467200ac0092c7a025c2568091002a3f52048c04129aa1fcc3fb922d101e048200ac29d08ba02c4048811f31aa492400a8800823f581c2f697d111ae00569bf947d1fb10026b1e845d0162081400481db2842027c023801503860354c5d940d0212087c0b5866104b6049a00ad4210012076cb1e82050b1e1d7c0c487fd043e5f044108015103d00260f181fb016211dc05b83bd038600241de81c303f6078c23b80b70cae0a74b1e820508ba1a74058811f2cb20ab4146821f07b2080409343bd83f6078c23b80b7053a1a74058850d0b1e0564256875f091212c40c4821f02d2521a1dac58f06710ece25681592866000600096ca876346148c583e10b361d14663926d19cd0ebe46b88e111be1fd41fe952b294a0292048c2770121025e04b8ee281230a7422e93910ff61fcc46f922d02565f4448b80910bda581c73d437b88c616421bcc2ad15890dde1b78af686eb055497c81870a221fe21b7c48b15d10db62c7834486d7163c258811b32490d2e28385092bd6538a175c4bb05d50d1608d833986322bbc18fc48b16090c6624697f2862729dc2458a7c81ef03dc879429980820a62183c4ad0dea515429142ed84be0422122c46304890bae2c7961285cb1624bcd41ef888207ba171c0cf00090b860d1949685bf23c400242dba49e0012152c2a500090b4e36a8004859702740aa809902863e4404d81871ee5024e04992448593195cbe642bd88e222f215cd19b28d64602158d1ab28d6461a151c9670f3d0a7e95692448533370c6e3841d1e8d0a4e875946721e1068e232800482c329fc2468a7681ab002c0b080d5053e333c08d829f0d3a0a4c156829d02d63c8412c8299155229bc0bd81a32e720dfc5604293823605ac14983511e610a660b58c6d0532095c19a9657003a533214fd63d1e2903560b0829f01aa333c08d829d02de1a74781817d028629a41588a6e81ab035478a429f853e333c150cf3103be3c0a14fd0e503be421214cc45d0cc20a840dc922701750a4e17687270e5a5d12093c189024e04220b0c0cf0012011c08f8160840305ac0ab8a6f09265d3490a416181c2076c08498bb0372087c70381bc823f1174070810904e22ffcc5285ed18da07640c38419080a06fa004c009023e414c08f81b12cb2033c0b0940d02d6080213dcac9091a2b0a0b0d65902c245a48218efd07b20a5c1158e1922060b0a0b0c69d02c1080682290372f4a40520b0c7e31de60a34089411f823e0584b2c8f4522ce4e741ec880726065e4489541df87b205f40a3829882c3047cb2c816102d6503434e87e306da3cc47a381df1e410586b2c8161281a05041b68f031e6205f41ec829882c3596422e829d06da))))) (q (q (q (ReplayFast.packedGroup 6 0x25fc2588159076612b406b4057801600043338005013a119422384ff12fe00c402b8f6122ca62448a4969d2215015e018800b023600043338005013a119422384ff0162160c8b18667000a0274232844709fe141c28482d32ab225fc141949931220a7c11f99170b4a2a8a018c787001700043338005013a119422384ff09ce25fc067800b0766163ca9e8fd080174664258800105a60014005815531c2015c20b8d668017116c0c38583323a06b440f88830aa21a848c04001801600248d88001001600c4004819f233d0006018813d0002002c004917d02560db2018c00b000204ac0f6811707b200240a3803111da4352018c13d000200c404c80fb001604ac0f6811707b2046c1228275015a0fa4556414780123dc4787817d028e06ac410881d1e5d045e0048f3b28be428a07dc14f001600040f68117001208040588199025600c408d80fb02ae29a20f6c13d00620264000816b048a04ac01880010236053c1ec815702d60fa453a414f801204ac00580011e7624f48b2412b840600c208bc00922d2435408b920281234a54be040318012002c8d880090002002c7eb911f016205548b580a503da1fea000c0310002053c09e800b0012024406783b50255024609e8031000202440a7423382b2050c8664203819e04f20a7c00b01cb002405880e4820312c409d8a7881cb053c0b980d1096204ec1734001806204f4005809d000203940b4837b0202033c08d8009027602c41568a79158a056419140e5801600c4072813d001202c4258813b06f20ddc2c7832281cb0024005813d0062000407284b10406002409d824b07c20024900900d240e091c8ae42038b1e467a072c353242a03944a34001806204f4005800102d26244067811b01620ab4004823302b20ecc1018a6e84673d948a7969d221d00060058031001208d40048233027609340009434849b0024901900123ea091c8aa424b9a7e123c6a042338b06163c8fa413b895a467a018c13d006205bc005813b000f118c27c8006827704ec09e803102de033c08d8009001602c4112c199040229a40ec859b05322a4a0ecc14321ad04ee09e800b027600c40b780b103b22b6c5e497390f4e0dfc00e8c7e83b3002c018813d019e046c05882ad0012378c1cf8ac08367002411990008063002c00491b10012002c01881bb03660f5411293750ff24df40d591c702fa0a32018c1b3027a002c00484ff02da2b6cc999215006204ee0b684ff03b100c656d816d09fe14341a780b10f7e2f2409d87a7067e0dfc1c1837d07d60c9c0188caf15722a1455d8abd0e1a0614cac41b3801600248d881b304960f8409e800b049a098c13b92f900821fdc407828d02fa23aca138431094e61f2146c00921ad098e005825580123f5a126c00900160934129c375234d093600481bb1f2e0954800424b8366002c00481bb044a4be43fc937d035605f48584225801206ec7cb817d0356208440f8817245a4b04208420182fa061c86841bb82aa050c7cb41b3827a002c00484ff02da06cc1f0900d06ea076490241b382da13fc09e800b016206ec0aa80d10366076623180078b3e001a0d9c13d0016002405890010b06061c0d9881f245a52347f2846104b506ee0b68a7501a202245b7419f82be163c256828c827b0024005818c822f05f408b40bd86fe238a00ac59b0671002e05e813d0016163c067834480170054005919c827b0054005919d02b23f54a6a87f926fa59148d940bd802a076a023d295238d005600a800b0962011c067811b00b6163c256837680b70ce42cd91a0808f002cc3b804700b63ebcbfb913080b7163c5c182471fb1011e7e793750ff24df48e391a0802b005400580b10962070c2c78159095a1d7c1468189043e011c0b4810914f20a54bba8b4b256a5a44a8c4047838602dca9e842b1be2042200ac00b002a46741d991a4802b002c02d811b016212c40238015017a06640fc8a8f095a466421790a8817b02f48cc858f02b212b414680d794f205a48b240bd807a01441d996b728ba200c0ab92e122c601ccc48822321dd016e005805b00c3033c05881bf033e070a02dc00b008f011c8cc8fd10b1e54f421582aa808f0ecc1ba8fce8017011c02d80bd00c2035c04c8f47225a517cb4e90af001643d206bcf47127a469205ec05b008e046c03080bd01ae06ec058809912c6080412f8295027a0762100c59f09f2119436088cf26f107662cf84f908ca044c2b7856d259a1edc36283eb158e29bc0d48ac083774234a2f8f20827b02b45544113a3c633f412640d78132167c08d80b101ae002c36b8b050b3644c47a5969d21f102f605880bd033207e407d8a6902ae050c78190ab2136014401e96b72cb2200c84292e127a503ee0b780ad04a60a6c54240bd81321194058816b09fe111c32a80fb027a02f48948f2128ce448a05ec25f052a044c0ab81bb017a460c8b298a503b102f6028818708b6519c05e915f03720766b2c829283773cf479898a52cb23c52089c113007a51748c1824b279d044e7a199271e7903ee04c846509fe111c0b580fb2252160c19c40fb8caa097c14a81bb02ae03ec7a291a322ce01440c3845b2cb202f40dc90f281f7097c112811301f506ee53786b114fd0186023878680b76414023c05b019e016c02380610b3e46e47ea9973225a21049ea918680c3) (q (ReplayFast.packedGroup 6 0x53fc00280cf05b6199c2328099088e55640e280510d8e020c025881b054d01f60008667000a119400d8099088e01bc27c84b107ce17cc16995590162033c08d808900fa022c91e871b05e61e8c141829e81170014067940d0cce02641f385f308ca111c27c82d30162014417082170d8e02ec2ff82a9060a606c9b983e30ca5022600280cf0236503433384650132111c27c84b10be60b4c0e2807d00a21b1c04182db0506039c4e0928d15a1020e39185af0bcd01462ac805080fb0014067940d0236199c16994ff0d260a0c9ff83e913822b4203ac667000a119404c844705a6020a037c01b000200142328075019e046c3338099088e0b4c058806f096216940f780d7054a18bc2e284d880df199c00284650132111c16984fb03de035c267806f130e14ac19e82a480df0014067809905a6199ca7f8693015601ba03ac0010cce0014232801b0132111c169800b00fa12c4044817505060b6c06794ff0b4a07140f780fb023601d2044c07d00160004333800508ca006c04c844705a650343c182db0d260a0c3c6407d8002199c00284650036026422382d300fa020e29680ad29fd01f6000801b05c6046c333800508ca026400581c500fa261c05c8423054901f633382d310d200144e080b108ca026422384fd01a60b8ca06823f03de51640e281f129fe1a4c2d785e727fe1ca429f848b015610242f2836331bd01462b184d8804710d4534401b81620004028800b02e6659408b808901a2001416986670836543403e80830d264b5c91e871b05e608e432685fb136e008c00d808e8107001423282d30cce1764944818b0e9d01f600284650836049c33382d32ab2255c2f983e70abe1b1c2fd808b01760b6c32984c3010601f411b962b14ea25a428789c08177199c002846505a655649508691255a039cc04408b800a119433382d32ab21a4c956830105e60bf405d811507ca270453a40898f0e0434000800b022e0714028996502e60b4c04482db023a0a94261808b06e2085486988e723f904760008051001605cccb2800505a6122c5c3410d800202c40058117038a0144cb2817305a6199c34980d1011312c4002846505a6199c08682a51082022454e84d90ac62564223410d88ca122c4ab84470abe155c36396bb0219045e0288001000a119405885a5022e047408f80d0823b000402885a5054a02c4005819932ca05cc002846505a6199c0e281211082022404580fb14d208546274117800201442d2800508ca045c08f812a822f0004333800505a61a4ca7f80510b4a0a9405884b1038a045c06881f503ca2104044811d025104ae08d800b00a265940b980b1001606640fc8a68824302c4005819932ca05cc08d8a6902fa061c118818121910476005996502e6258208bc0b100160664028996502e6000400284650cce1e0c22381f9128903ee54e875929f90146028878680df199c002846505a65564223806f2ae9035e20a821a8173001423282d30cce111c4c381ef0a5601d6bff82a480a3000400282d300a209e44be859f25aa01d41f489c1125901d600282d30cce1e74b3094490d2609fc1aa40518002199c002846505a6002c058819900a205c405c83e9138201d422380d7024e261ca7f8b610d25035e27d84cf09fa001423282d30cce071402b86930a4e14ac3b482a480af015c54e40b982e202c40cc8667000a119416995592d76581c42087070c0a0fa44e08075088e261c29a93e509f602a49ff920b15a101d64a982cb12e10146058800b03320004002846505a6199c339834f0f3a59840288075024e106c05c852907160e5c1ce8447143225d44f289eb13ae1c5c0be818507c20cea05cc001000a02c402880750836119433382d30f3a1a4c00581992ab202ecaba80b9088d02ee16782d105e60bf414240b992ae0b2c4ba40758cce0b4cb30827f000a1e74349846506e5015e3de81ef06064a1a028c66705a6598413f80050f3a1a4ca8696bb082e581c03688410c0a179c379950709a263b4170400b8016002405880b90236014425882ad0fc604ec56240518016000402b809d006201441bd859f07ad014600580b900ae00040b5940d00123d2401e8051001250b403a91152822455205cc05700160186067803080af002c004805700c2467c7eb92e71e910186004800b00ae0004018809d00c20dec2cf984d04aa3d24abc916b00a2099c9ef4061801209548d396971e91015e000800b00ae00c404e800900c214141bd8655233e3f5c74f98772af2163ca6a804101721fec09087f680c300248cf83b3234d015e005805700c200c423084630366056c04bc0090162469c143943480c3015c27f8001001602740188061012e00240ab8fd7225e4f548c440978b3e4c9408f8447069e5aecb03884130f6043c34183e906060524010811c80c300248d3845b030e02c4241881f245a025a02bc00b00ae0024018846108c6094c0d9405780160004004803100ae167cc26916a80af002c0048253001600c400480b11f9206cc0b6825a806300240c6400b8062002c0008667000a0274232844709fe139c169955912fe12c402b815f00c2046c1d98e91095a29e4056834b156209b48784057800246642c1818700ae207c241405788b60b4c91688830176154c14787a905c1002e01880570016046c0008667000a0274232844709fe) (ReplayFast.packedGroup 6 0x164070822305b200340eb800f002601cc406985c801b20bc41888110fde617400681dc80b3061405b821f000601fc10281bf07b201640c48157007a012c08481350ce6001414080a5031a595c33081c30afa06d441088230fd6492c970925f001e004c0db810c826b01fc0c280b7040a06fc10f83d900b20624001815703b60d5c0e194e12e8a15d43bb8a95036a036c410882725b21fac981867f02960b142dc82d703d5045601582290b4608a40e18159005606fc2be8185016e04d40c4816900fe04541028b3d14fa09f4b15892b01c108a60c280b7005606fc09a843f031104d602c812f87c206f208ac1bf022a012cb2c81c3025e0624229807d84620422015c233030a02dc114802b045a025c0c280b7046608a4015807d026a05bc031402b827606442828003043e05a401581388463097c0ed4229846a087c0ab8233030a02dc118813514da05ac1144235846e08d404b8233045908de1198185016e04ec0c8850502d204e400e82312cae29b40ac81c2846b01fc1198185016e06240a1806302de61ca119c185016e08cc056807c846701fc102803d04ae04ec2388185016e026c0c88505015a546409c8335004a036c22388b90caa0a3c489810904a25d1441e89e9038508c603f811a845b0bb40c280b700fa04d40b7822980fe070c08d886e826b01f40c280b700db087c1ec821f000608b409d8471013601b41f4916e80fb062409d8471013601f410f83d90212087c1f480fb80da5e7a03ec189037a061405b807f040a01f404b81db031a503407d407d828604d40e1877d16e6228c978807c826b061405b807f040a05f4b2c81db01c2088c13881bd07c204d48e3418580fe589a052c097031a0a5c084407f829e01fc00280b703b609dc0c280a50ff24df48e381bc800300049dc422580024152110c0012025086e0009014842f0004808421580023bb2108c001201d08260009036840f000481e420380023be2100c001204907d6000902083e3000481141ed80023dda046c00101190796000904483b3000482c41bb8002415a0d9c0011de506c60009050835b0004825419f80023bc20cbc00120a5062e0009032830f00048164185829e060e0aa80b6830309cc0c1417d89f25c120a9c209278901fe084818d037a01fc0a9415f81c24f5c0c64153829e02da031c00100c5053e064813a828f2acc55884db157104f6ca69470827700040d8412f81be2272095c001000a018a094c205037e42e40c4410784ee041a093c001209d048e0918446824b1f446bc412387de15b4090c5030ed6111a08fc7ab0af6047662a848f188d045eb22900a822b038412c8108821b516c0a54107814a4894aa141019926122c64f406380c606c207bc34f066e01b4539406380c6070a06bc2732b99018e06b80c900c6076c0c680b7008209dc9ba87fb0fee20fc4078109040e21d206bc063023612c425686df15f102e616087b126bd018e03180b901a7032405b40b9895a12c42c7811b0b562bda031c18d0b1e629c2749627037e13b4277805d0ce602e406981c9031222e41478109095a0974c5a82291b52018c42385e30581034ec5384ef02ba010408080a111721fec147883f01ee4c5c07040b981a6629c2749627037e11c411084e7033a026c06b827f009202e411b85db2c1e0ba40c985ab2df615c4a3b852e81af057406b4101825e4f5c09240d381a6032410f83d902be05e425684b114f2054c5b840d38b1e087c1ec815f036a2084102818d0212000c01e84ad0cc20a5c06940fb81c2039e091810881cb026c10840d781c24f5c08440d38fd6492ca3f80f28177050c0bf8a688173176c22c40abadea02aa058c275058902ae09c81370882418204ec2d32371025e00281da811f0a9c16d408babd663f2044c5fb27cd01f6bd48108806305e454083e916f1006e36b801b082a6374018406f800a11941698667328a1b1a036d7bb11f2111a031c163095a5c249c840618de66032028d4cf2a5100c62c286f32759006e20a806d0bfe1b5ca07923b0c91002e04e834b1315002604e84ff088d001e002846505a6199c07d837304fe53fa000c00b003600c40008007001204ec47394611ec9001e00490b08003006c0008031000e05bc08d80b1055a0fa44e087e3158100c6000801b00c100063c380010016001c0b981710f3a006c058803100a25124031800904aa0104858941f2311018e231859f023e5aecb038063082e103426686ef0de2182c18187bb032e4de2028c01b0002002c00380310012080405881990282025cb5d9607055a01443f18a8680a35dd490581070e06485408a860b065a1b6426e40078036002c00480510062033c08d800704660402003c009003601440058031019e046c05880070449014600d800b0062014400380e480a3002c00d80310002002405881990402014403786d900fa1e74b4383e913822c645e981d90e8a3f1a03ec06f006201f421b848480fb00c403786d901165a9c044800900fa110c29291b50376086438a408b80de00c4247853e811301bc01884410d025c3203ec0090402111c0dd894480df002410081bb16390146cb284b102762c6a00dc0010cce0014232801b0132111c1699559001602c403784f907ce12c403e817505060b6c06794ff0e46046c044809305e60bf417f874f00a20aa4170408985a6))) (q (ReplayFast.packedGroup 6 0x5ac53f4055807a06c409d81553252032405081ad04361fe4230841509fe4df48eb80fd03b205ec1ee81e502da04e403f8dd2800301540f686130ce6005c0d8858300f202dc08d80af02ae0794b2c800107da08fcc8c8aa4815f00f409d80ad02d60c4a056c1b1043606640fc80df28e229a45498819245605bc299880f103e079454b80f106d206ba02ac04102aa0154050407b84120154a6e4017802e01ec12e820880f7005c0208155014e01563fc937d238e076200bc13b03da02bc09d81ed001a033c05b82250412097c00b86d703b2065c1f0807a802f07b409d800d019e02dc2cf82250412097c08d8017035a63c40cb822b015a2a9c0f29659047d005e09d800d019e02dc01e8209044a0fc402a91f10fd2052c0f2965902de080400b826501be086a0a5c13b001a033c112820904be02b209ecdaf147a197a09ac5392e5614fa097c2b7186502e645d890b0cae02e416082bf08aa1a92058c22b1c32440c058412d87aa0a3c15b8053091e2fc2095c13f004a5b92094c2f9060a0c241ad89d4822b058cc5194d48223125c1a6410f891a044206ac78104e60352086c1910d3e12da084c48b15dd03562ca815d01aa148207dc96724ad03de04d8467088d03d633381f681e705dc5b740ed89f2118c99291e3093251d2073c71b0f3d00861e083810041038630686c881bb033c0f640d381a61f443e58c5a81b7119c04d844101da04842b940d98b363522068c047008503260bf813c8177119c04d810f0a6d02de1028f4b02360052059c4a7284d0266c6c800d01a102360b68020811325fc3cc808900dd01d6233809b0431011600382da803b003400e804500ea032c10f4075801a032c3c9866b05061a5c1698062809311c42f74045803a1bf437787010dfe1bdc04c896f001a119c009401d801a026403a8045043e0a0c63f965902de1e7400e8019009202340be98670165012621b84392dee0124096408d80ea011410f828318fe0064006816f2cb202342d4984c811b087c3ce808d2b8a02ce05283ad07561cb44cc40a5ad020d341e580c6811b087c3ce812c8117315462887c118a501d6022812a8093111c0628138808b032c006c0c903ca02dc0d180990cce111c03a85070a12022c100808d008a0b640d98223001a012410440758192079404680b70346032403a80990cce258c0ba940d0176055c16c80a5042a067c10180df07b209b419b8152814b023405b81a3019201d404c866712c605d4a0680bb05b20114059821704460292059c157011a02dc0d180c900ea0264333896302ea111ca0680bb09ce02cc405880f2456208c9c683372c76081a05dc099042207c40fa814307b203dc8b980fa80eb032405b82d3011a01d405d940d27fe036c06c8157023629c206cc199044245940a1817f163902ee03a8199019202dc1698667011a0b6cc7e80d90236036c1a882210176459203ac0c9016e01d40ba40db83ea08440c3886703e1032606480b705a60a0ca7f879905b6068c04c8667088e55644ae949927ce16bc03740c9816e0b4c3338869024e02dc0ac80c905a60a0ca7f877703b2086c2ca8306819306cc046c0c9019e023206cc2d30cce0a0c140986327fe1a4a045c1a30cce0b4caac830d01150236002808c81a730a43e18c2681931a7405bc13b015f01e408d82ad0fc609ea052c00d0091025e04b807906d9025e09380a5012e01e408d83390b36062a056c11b156e055c0568160814b59640f283d900f207641f4859b02362b94247851c812f01e446081b280ff05ecc3481f880f3033c09d406d8e4a0a8a02cc2d329cd014629c839b0a6d012e3be85950b1a2e5c1cd8d9880930984b34402b81362822009c0490007018c02c80e1030a02dc024818d0056129c09d9659043e000c025828103b601fc0848297043e0f64bc888470fd6492ca40801307e9012e0c280b700b20384b2c813b009600ac25380af2cae03240368128809304ec002805100ba053c05b81f302aa01e4024821f07b2025c71d828f0709025e09d805100ba053c05b8097000a07cc03c8049043e0f649ba87f926fa055499f407982761594ba58cf50312616c0df40498056129c02c809700a2053c05b8155008200149ba87f7101e04241a781f3009203cc09d8051000a053c05b809726ea1fec41f81f30026037ca408189051e08f2024c65d02764dd43fb880f0ff620fc020815501c2012402e809b03c607ec0ce95af01e6036c00980df01ba00dc91a948103820edc18783110fba21949894051812e0164070802b094e08140848079014a596405b826b0076028c3fd87f7107e203c0698051284e0622028c4a702da474406d801300a1034eb2c8182814b12c4015407981b2087c1ec8109012e09a409d8473000a00ac04d81bd07d21dfc4c4933d02ae2df202cc1c9027604240dc8259008a016405b815502be029c04b87fb0ff220fc9be9483051e38ec0bd812f0355016601584b100b204240228079029e08141118259037200ac25380970cba04ec23988850fd21fb43f5924b26fa509ca418189051e5d3c16680c7037e05ecbf281bc80f304ec03c807f8192081203cc0e70319016601584a7043e016410282d902ae011407a88110ff204ec13680a701a5016616c8157008a09b4111800d01ea075c408800f00f100ae03f8205005600f408a821f0006) (q (ReplayFast.packedGroup 6 0x60402b8058840708340ee42018302556c0c941ff83fe2f542a18bd683ff15342a28d6c839307ec078818503920c0c306408f811e06020fdc1b105e60c0408c82fd07d6021475183e115cd026604c83c5033107e617d865083e7566428e41af8276039a03ec1f300aa01f2052c1af014907de071863f2a21069e0d382b5178d07d6361864883e32b8454681a715d900b60168d7283db18c40f6412f99b204bc69b41ed841e0cbc0ee41e598461f446294169891a122c0e341398272004c0d884b131c256641bb413f809a05a209cc58f0b063fca089c1e70226141408480212c9a04e4038813f26f20094090814f0f7504e6b268139007d0706327848d0c9504e6089964d02123eb49bc4113802600fc0f3964d0b3e079407e959902e2100c089813b038204e41a486e915b9070627c859f0382218c01584f90b3e07043b5818107dd06a655a8aad035229b20f5c02b0b3e05c408983ee83cf06c400941e59f823e2419b8fae83c70ca408c407182126302026c07100990776038824083b701c411d40b780e208fa02ec05d016d015e21b8056825b046c1b9400b8d22002a094d6c5039d033615a812c811302240c040ab81fa04a2040c1ad015501de040807681330c0c066402380460262050c0a1254d03fe08d80fe83b303c4a7d41d782361b2a0e4c11b0da1070e08d86c6838303f42b6412181fa04820dfc0fd264906f608d955883770424a8c41b980aa004a0dbc055195d06d62d281c683674f9c06441b1804602da0a1c415028503b616994fe808700ec137804280eb271c9bb404381da010a00dc01b0f09000603a8000835f006c24b41118036044206dc0db000104a600d812881ef03dc00040a5814a0002086c10d000100ae015800081f7006c07d40498036012400040bb81760002090c01b024106b6c3380008357006c15140e581ca00020d1c8b90001067e2a58000833b006c10c4199aeb200020cbc4c90001065623c80008327079c0004095812a00020c8c01b136d063600d865e83170af40004189896e00020c3c01b1315061618b80008307006c1f34181930200020bfd8d9000105f667a800082f7006c2af4175aaae00020b5c01b12f905a6301800082c7064c0004161ab4200020afd71b000105769a9800082b35c9c0004157ae4600020a9d36d0001053eb7280008297006c3624143abe2000209dc01b12cd04e6a7280008257006c4aa4127803612e2091d2190001031e063800081830304000406780ce0002032c0650001046e2398000822f006c223405d80ba000201bc01b006d04260c88000820f065400040bf817e0002061c0c300010316062800081fb11c400040f188ce0002034c069000103b63fd94950fed01b600d806c80b7006c098805a819b0f0c1e380cd01fd038616d82d30cce0e6434940df97da2fd43e68bf281bb151c06e87cd0f8e1f4c6b140dd81ba1f2c3e88db481bb357c3e18d60817309dc4558107052e543c05c97a70e265b746be40d18b36632a067c0010036119c2cf84f90245033633680e0819743c42c490f88193186400040af85f2510a056c4e906810286000850503220f3409582ae813b1bfc37987a114be317a04dd7210001025e2cd85a5160902361c183ba80e70a246578b1e80b704441d3403f80b6015401f405b813e016c0398173004602dc0ae858f00e2046c18940738002016c06680b729ae1fdc44b802105d6012a02dc001019a046c02d404b8002141407b819108e215cc06d83cd2e3d00fe00098e10962033408d803f1f9d008600d800100260334010850501ee046c36284b70d620422010c001032211c4063802530ce004c065808d02f2000423897230322031c01298670042050400980cb009e009c00c808d019a02dc4bf8505264e0b5419f838b02360c5c02594af0aea025c657938f029a5f7c10e809d007a01cc3f6937d013606d412f83e11f7d027605b803b2669025e0008013295e123c2458c92809700040c882d508e214149939723067e0c5c00980c7004a619c1c580f70cda032c033802700324db44bf804b096e122c24786c90c1a4e3c6578c928097006c000819108e2031c032936d26e61bcc8bc82d50a0a4c9cb91833f062e0094c33838f070e0e2c00980210282032c027802700320234066897f0ab62554025938f195e42f2025c11b016e1d2c199821d012e012c44287e90fda1fd49be809b29ae077c8ff409b822e3fda025d3e104be3ed40258fbe811b006c000850505aa0644238859f26f2258ca57824f0d8a19b4b91808d01d9025e08d81fe80ff006c00080690a0a22e42478985323e12da03dc79d0db2250a03cc001003611c427c859f264a1e54263812280ab032c0004023819a000200dc09b0001005e0118435152606a45454001802e00040934017803602dc09d80cf03da005ca6a87f90e22076200dc07106da04ea00bc13b02c60372006c143019100060008017044a00340f68155036204ec00d819700aa01e423286670012032410d4079801a07b40aa81810192079410d816d055a1f8c5a74055813a06ec0ec91c7045e22bc413401b82761b6400681ed02aa06040f2879d1286076406882008003000403c81ed02aa010403d4001802e06c42c18001032e19cc09d80b7023600f402a81ed012e06ec36b807f02ae0794b2c8201003652440d6407f815a) (ReplayFast.packedGroup 6 0x4aec6c587c51b1901e600a805506560c9403c929f32d60f040be82df0032009c054844101360252054c19906561ce407f86d716ee1bc40e44095800201e41e0832b07d24fc4c16828902e60eb203fc6670286650a00ac00101520054247848b00fe0bd418181b10b4a4b7c083809502a665ac98740a980fe005498782f501e217241e280c70032009cc16401580fe02a40d8830503c60052054c0f1015200ac055c06b033902a624683e10b3634d203fc0f100f201ec03f802b013b123400640858c6a1c743a6400d810a34ec0068d3c810b02146bb87cb1b2102163e2812480ff123c2458079010a1d3c96f871d0c9a4c5403c807e810b3d6c03fc48f091604ba03dc18d02421eea03cc32b07d501ae000803e80b70b4c3338191038616bc16d40518ba2436412e8f9c8083074c412403d80021bb437b879e806b00040a08034805700ac09987d10f9636ca01bcc5518821f2c121402b826635743e18d5a801b1f0c69a4009991a32643e387cb0f8632546408321192d0006004802b002600040b7816d1f1200347e884f90b3e3f640f3803d005656640a0859b07c2471c572882100a21fac059400183ce00240158141002600040dc8fd51382044c7e08fd91fa202c4068877f1fa6209c40f88af10ee0b94b508fd702863f2a004c1e700560504000809f001200dc36798950ff24df48e391b2806f004c0008009005605b4857800d234a13e42cf91b303ce00acacc81410b360f848e38ae510460144253878e8013079c009802b001205b49bb87f926fa1fdc970803b028207ec8f891c71c3246bc8c58041082a00dc0a1804d094e01e4a24405784ee3fba004c02b013e05c40f393770fee4b8401d805700b6004c07880090caa07a40f393770fee4b8401d91f12315016e8f8915e80af00ac0f393770ff24df40a08057238e45b202bc1e726ee1fe49be87fb260609dc015814107b2067a026c5fd02e901260a2981f2fe90106859929b235100ae020802b0026079cacc8290805700ac0f3959909fe000403e97ef0a721e6c25a80e9093a02741c181a88083079cacc802b09fe000403e801300aa0a2c557848b0a2500ae0f39599002601543a9802b1f1200347e8859f039a29f2015c01300aa1d4c0f3800100fa62543fb92e1101e00ac00980550ea6079c000807d312a1fe49be804123b6471c859404183ce000403e98950fee4b843fd883f11be4c0c978803b0026143489491a523e2386405c91832346050c8d340378f1e079a015c01300aa1d4c0f385a723c500460dc964c800f1234b26400180020b4c0428013000e123c00884f9019e02ac0df9179017500460098001091e001c008873f2d2a171405d40118002004c36c802b25be0b4c078819d091e079c00383f7002200dc57881030231004696f91a915e2046456d8010806f123c0ff810f0a8a2f6a015c1e72b320004169801303ce1b6400383f701e2067417c84d506322bcc57585430b3646a2003c001002612340b081750002004c36c800701e206e41698037005613e4024807f0d061a0435f987b029207ac0a98303005e016a01bc16102ea000400986d9000e057c169803702a60c74adf80ba806f5474a3b93f48047013401b400f8db25932003c48f0003003c0f9834f003a3f64009859b000203e40bf4001800e0004009859f00ae122c01140078002004c003926d091602a2000c01303ce166c0008adb03c60c7c0034001802607cc3ce81df1b5e167c02b8000801f003c00980f103e61e7402098dd000e015c0ce8daf004704f4065806b02c207cc3ce8007002663740788057033a36bc39c93f103ce07ec1a7801d00f6008cb20874f012a5b34379830309ee03ac02680e48047058439c8013004607ec07881f30f3a0bd43a48f5b01a6031c012981d02220ea42988529094a500c07b40d385ea004cc6e80f103e61e740cd813100121a1c07a4095812a1d3a065c06b02c207cc3ce8007002663740788057033a36bc0f382f906124b7c3a7807b012b076c094406b80266374003805701e201ac26a945700ca51dc063406b8026079c0f9879d000e63740788057033a36bc1a7801d02ea01ac03d85fd027d01aeca198b725bd015e00981fb03e61e7410081c500ad001e00998dd03f607cc56d806b012a0604100800709f6029e2688160812b004c035978331ba03c40f9879d033a017a035c01331ba07cc3ce86930d36016422099372c3a64cc02f4041801e004c0f9879d091601040b59449019e4afc25980cb03bd01060f9879d0026122c00781e701e201040ce809500f6029c05480cb0bb201ac0e58a3880d7032c00981f30f3a1a1cb0e80f700d614fa065c1f30f3a1a4c34d84412c3a14ea054c1f30f3a18ec19596412e2d029e6d781330c8e034c11180ca812b004c078848b008206740f9984d0f3a05640218daf24d65a9cb8b404395b617244b280c68083004c0fd81f30f3a199c0c080ed00b208040e281bd03de02a409681df0c0a58749a887290269003e89880130362003c00981fb03e61e74020822b1d4a46d40c0809500b202a485985b921f205140214041801e004c0fd8ea5236a064c8d7400f84ba004c0208155014e1fec3fb883f25c221d400792c3036107ce00981f3036103d617b832f01ea193209ed2df15fe3d6c097405781e204f46d783d307a200043da81530cce)))) (q (q (ReplayFast.packedGroup 6 0x1240b48415005e1842024c001001a003c00c804d000e638c02480f103561c6c0e0804f004e18440178150809f01a40a8801181e20042026c001000e638c07881ab0e360704013806105f20bdc05386108097000402a817332ca2dfa024c00101e2001c245848f035e194a020c48b186500d60fd84150082367a013c00109ca001a008d29f32d6031a007c001001a001c39d92a70ec60abc49180a105e2053cabb82fd060601a4013801100aa003c38186f10f3e19a40bd802d0126014c49399190c1e5e8c3458359034e308a016c00107461a3ccb2888c801f1cec00392a7055e0bf400880550ec6003c14487990d12060c384400f800e0abc18192a7029e01a4308873b05fa0bd400887632aee03f4178800d001e1e6438483890306061c340802d323230045f882b5184500b6b818006801f000400398e3072201f41f08be903826462006c007001a4a9c157814f06060bd40ed805c801b079c008800f065e079c05b800d006a00b2020c001009a05846058708806b1b64019c169016900b60008055043a00b41478033221a00d415f884725b246740c78006806b00048cf403380aa079c019803500aa5fdc7eb403583ce402488b83e129ae09bc043403380aa00cc1f082c3108e1fd4a6b8fd48067001c3bb83e10586211c96c81b72f2900b6000800700c20034007832f02d203c419682f705f2079c05b802d0c5a071c0d586f10c22058418d8152805b000400398e300c205a40ba8649091e4dcc578400f83ce02dc006800703b60c2418582ff0606082c107820d002203c402a800f005a000403e800700c2079c0ed80f1041e0c2409d806d01ce05a40ba962b26e6051a016c0070f321b640168685247a05a4cad402d81e2024c08b87030a0206ca007c2890d121a443c98799022e5e8c9f387090a020322006c327005e076c0f34007800e0034193802f07d20fac1a781e70056076c016801d001e250a016c02d001a001c19383d5253e079c505821d037201f4b2682c501e2211c42480c70fea4b64970804f00664c6c7ea403380024ddc16493a51f9d00b60068007064e079c1f5802b1416214c0dc964d0dae1b24318863300bd003600680128037006c0914015833a053c03d400d800e0f84006803315f60f84006930f0059003600a81b103f603c4003848f091a003469a8d3b0e761f3469c832f0c86080c36d802b030a18240954015836203c40038015091e123436c82d3001a00ac03d401583620054003803325561a6c13f80b70c8e34da019d2bb03bd00ae18182f503b9006e147807d05750056009801b0002005402a8d4302ee001c1f08b7516fa1f345bd968f16f1006e1f080010916005402a8d4301e50056000801b0b4a0052014c30305ea076a00dc001002a001c00981b100aa122c0388021079a012c01481ed02ea513c0bc81ac802b000400a801300aa043200ac013002a001c07881b10036077c0c6819d06060bd436b81dc8037006c323864302fd006e197875103ba1bbc18187bc802b001c06e968f0055001e0f38011000e0054014801b01e202ac0ef848d0052049c1f082ee8037000400d85ab0b4a122c247855b02f6036c097402981ba36bc2478010800f001c00cc06b0025001e009805503ce005402b87bf000e010402b87bf03ce00540248029002603c402b83e90032172406380250f7e015400a827f2e3a038c0198393006a01da020c0290026006402b87bf005e005436c85c902a6073c245804080af006400a818105a62d940f7805700b20b4c312805e80af00640c08b65002a03b41f4827f05a6079c024d91901150066000801300aa04e4000808507d200a403c807d03ce004c8ce800100764ddc3fd87f726064b84b6e828f02a600648f891c2803300049bb87fb26065b741478123004a0f5402b803b0092162400c914b21261b5c04083970201006601d804926ee1fec98196dd051e4bc403a8223246e16e49cf80010246009c00c802502a6471487e90b70dae5e14040409580aa04e2042c0010026015408a813880f31efc009805503ce005403c8007891e001c2cd81a080f300043df80150b4a01062cd83f88053079c00080290c5200a400d80150082017a00dc0c50ac2006a020c48b002100a694f8329002a00a4061804116122b1c58382b30f822ad458581a516090106061804116262b343e38b11162e06941598aba80831f0c3e68b0f15962c540d282b3157100a601481b900020f1400a80410c120314b26848d01ee01ec333807d01be58744ad818d024202f40dd99648053005461a8779185900560098079261e00a400a8079012a0214935863b005900a603c8015012a0214014930f01b202740a582b719ca1f44678402980020254220802902f61692014c01500b201f403c8095010a1a7402a80f1013a4fc40548d5b190a340c6a8828905161c5c0e883152b2a0d3c04d82dd0d8621440148d528153016403e869d00aa03c405487d1193e364c689828903a2273caca8851013622ec36188d51b2902a6000805900fa32a46fb8289069e369c3d48d1d2b2a059404d86c31b5502760f28c40810b015407882d30d721b5c357807d01ee239404d809d01520214aca8289173d02a619883e1153d027605f81b111ca123424799192b2a021419881f08137065c30480c6812b01e404a8079091e027204ac02b0916) (q (ReplayFast.packedGroup 6 0x8ac1f4813b25421e8c38d83e1001a12340b48d511846101c90792af0e8e0604034809a801b000c0d883e90456306c69b80010006001c07887a5027606c430980b70f461c6c1f482d30d1e123c0048150800b000c009805502260012005c0011501001600080950025000e00280070006004c1d1800b07c22342002c001000606e40aa8007071a0e8ccb281bb0271000e0008005000e003c3938003023606aa001c001000a000c003800f0e4e1e7c03e87630eca1d9c00680390016001400c80f70dbd003e001800d2a22001c00b800f00224a9a007c001002a001403e801301e2002c003813b01ce003a00bc001000a01f400980f10016001c00b813b01ce006424781890095005e0008015000a004c02a81b103f603c4001800d2a22002c003803d0ec60e440a787bb2a22053c00f801d00360cb400b92210ab2052c063401b8316077435c81f4802b00040098055036207ec0788003001a007c10e95110016001c002803d091604ec0738169002a065ca7e801d002e0cb444281630fde4c0c1f0801a802f00841d2801702124872010c001009205cc282814a803b007ca88820d0346012405283a48023065ca7e400f8032123c0a8400d8026000400280070e461e7c3b2876701ed002e0008005004e001c01e806100060e541cc801301e207ec00580fb2a22007c50580c68017000400981fb01e2001c1cc8395000a009c01e806100064a7c19380fb003d00160008005077207e400383830736000c13f87932d1200342ed868b2bd6002c08d8181011e026424d849f0b4a48e426c400b8002001c3458685077207e403180f10306002c2d2859b008600bc5cb400d8002001c0028395000609fc16d82492a22004403140058002000c13f80070f321e4c1a7801d000a07542ed800d01e21b649228669001e00e41a1848b02d2028400a81f70742042a007c15f006900360008003000a07540314005800200140318005000609fc00380f103f60034007868b00421ce495588e52552002c15380e31eb602bc0634021800e1a2c0048032801f000c13f80050012001c3cc8365001a110434a848f091a0542006c00304fe001400480f1000e1e640c380f706ca1a040194009836207ec07880070e764a9c15780150056117c1538186800b0004001827f000e001416981810cce0b6c0fd955b054e01140a685a5032a0d82001c0070006079c00981fb00aa0024006800f05a6060433387930f320b7c0e180c100420e8c01185fb016e22ca011c1c328b2556c0f387090946008a010c00100420034001800f05a6199c0e18013000e1e640fd82db00b6020c31181b480430004001800d001e0b4c33381c30026001c3cc81fb0732038402d80830c4a1694152400f801a000c009800900aa001c00786d7051201f4010839b16810086000807d000e046c0d78018801f004c003800900aa079c05b99190082003c1d183e11649003e003801300aa00240f380b73232010403e8b9e801b0004009800d000e00fcb37400d80021cec004801300aa07ec00181e70236001c01082d30302026c012806500ce00a4a7e82f5001a0e8c007817280530004169866703ae1e640c0873b03f625fc28083890ac612bc2d785fb29da038405b802c80430004004801300aa000c0f3800731c60e4401b86d70042214c01494fd00920dc4245817b0d7a1922024c001071e055c0b940218006004c01b86d7000e00240f3802107360e64acc807d14d900de004801300aa079c00380b7323200dc0108041873601ca01bc00103ce646405b8013000e638c02a848f051201f45f68bef0b2a3822010c88d074601f41ae8bf0801b1cec18781db078e2232004c001001a000c01081812ab60024003838d002601540fd81e7005e0124cb28089016e64640208036809300040c0811b000e026cb37897f32c900be000814100aa009405f813732c90086004801300aa0a22006c0090026015400182d305110026009805500a2004c001800d001200840178049009a0b6c333807f2512070a026c0010006046c0d580068093000408d800705a606aa017c0010236001c0b480190356123c152402180020024006801303f6000c003873b0ec61e7c169818105b60084007806f0f0659bc313862503b215d464280cd18c9008616d818105a6001c3b1873b03ce140495680b7068d002600681410026015400180070e4e1c6c1d2875300120084942400982d2006424786d7001100660fe8caa801b0004009805532ca00040038003002607ec0fc8383028206ec007811b001a06aa007c2db0112020c037400d8026001c01781f9072a07ec392800f02ba0ca4006400f800e0e54001808d004a05f491c800d955603bc5584003801a06c4001400d8002018c024804d000e003400783e1009d003e024800d001e015400c805300ae017412c8fb70b12016202ec00100aa3e8c08f8fa480af09bc12e805721c201663d5811c80af00042c485952215014e00c80070eee015c13780530b12445202bc0550425014e000826f222a02b4887404f98360e645f5404980020124c8c8019009a16940ec404d80020064245848d0b360f846a48adb2426025a01bc037000d0126000805501e2003c00380490db6013424581ab0e3605a41cc8caf14710136024800d0db616da024c001004e001cc7180f1001e00340d5871b0382) (ReplayFast.packedGroup 3 0xec16d825701461fe49be8003000a027c005841e801b00040018013000a06c4006917b0b12024406b40118002001400480070006004c07887a502761e8c38d92a107d21b640a18415254e194c113821d020a45f2007c00529ae06c2004c005002606c400483672c6100260008009000e000c00987a5001a001404f90f30db200c2004c0010006001c3d283e9000a027c005800905a625fc0bb8b78801300040018005013e05e400080030026001404f800701e21e9409d800b0f461c6c1f48b7908521a3c247800916fd00360008005013e000c309800d043e0f3c1ed8030801b0004309800700061e940f080f10362))) (q (ReplayFast.packedGroup 2 0x348b2816704e657ec19a80d509ce03dc0bc835e801b004c005800f0ff2496400280070eee5fb2005c0090006004c0d88005001645940ad804701ad002e0008009000e000c00980f10f4a04ec3d1871b25420fa40f0800d0db2004400592a702d20d0a005c0010026001c00187a501e204ec95080050362) (q (ReplayFast.packedGroup 1 0xc00080551fb100060008003000a00fc8d44005800222d4001c00313820004002809f000e000c3d2801301e20fa409d928d0012002c00787fb10e2) (ReplayFast.packedGroup 0 0x26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40440 : (runProg 6 (evenMask 217) (s40440,get4 s40440 0) p40440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h24 h34 h36 h38 h44 h56 h72 h74 h80 h85 h98 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u44 (R u16 (R u10 Z578 10) 16) 44)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,Z7029,(R u1 Z3 1)⟩,⟨Z934,Z4544,(R Z7842 u128 128),Z934⟩,⟨(R Z1787 u36 36),(R Z5336 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2627,Z6089,Z2627,Z2627⟩⟩,⟨⟨(R u72 Z178 72),Z3663,Z7170,(R u72 Z178 72)⟩,⟨Z1140,(R Z4918 u12 12),Z1140,Z1140⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5454 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2781,(R (R Z6537 u34 34) u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u91 Z541 91),Z3873,Z7536,(R u91 Z541 91)⟩,⟨(R u91 Z1385 91),(R Z5036 u12 12),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),Z5602,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2941 121),Z6768,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4260,(R (R Z7735 u34 34) u98 98),(R u16 Z729 16)⟩,⟨Z1529,(R Z5148 u36 36),Z1529,Z1529⟩,⟨(R u44 Z2441 44),(R Z5778 u36 36),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3174,Z6897,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3470,(R Z7082 u85 85),(R u65 Z23 65)⟩,⟨(R u24 Z1000 24),(R Z4608 u56 56),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1867 u98 98),Z5366,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2674,Z6154,Z2674,Z2674⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3746,Z7349,(R (R Z269 u8 8) u38 38)⟩,⟨Z1164,(R (R Z4942 u12 12) u36 36),Z1164,Z1164⟩,⟨(R u121 Z2106 121),Z5491,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2824,(R (R Z6564 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z628,(R Z4060 u12 12),(R Z7586 u85 85),Z628⟩,⟨(R u91 Z1422 91),Z5074,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2353 u38 38),(R Z5659 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2976 121),(R (R (R Z6808 u34 34) u85 85) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z776,Z4326,(R (R (R Z7758 u34 34) u98 98) u128 128),Z776⟩,⟨Z1545,(R Z5179 u56 56),Z1545,Z1545⟩,⟨(R (R Z2482 u108 108) u128 128),Z5852,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3206 u128 128),Z6951,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3525,(R Z7103 u85 85),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1040 u88 88),Z4676,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1901 101),(R Z5399 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2690,Z6358,Z2690,Z2690⟩⟩,⟨⟨(R u72 Z332 72),Z3789,Z7371,(R u72 Z332 72)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z4968 u12 12),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u44 Z2175 44),Z5529,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2847,Z6610,Z2847,Z2847⟩⟩,⟨⟨Z671,(R Z4116 u12 12),(R Z7607 u85 85),Z671⟩,⟨Z1477,(R Z5098 u56 56),Z1477,Z1477⟩,⟨Z2382,(R Z5721 u56 56),Z2382,Z2382⟩,⟨Z3052,(R (R Z6842 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z859 65),Z4380,(R Z7775 u128 128),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),Z5211,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2552,Z5986,Z2552,Z2552⟩,⟨Z3265,(R (R Z6982 u34 34) u98 98),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,Z7142,(R u65 Z117 65)⟩,⟨Z1100,Z4724,Z1100,Z1100⟩,⟨(R u101 Z1985 101),Z5424,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u37 Z2716 37),(R Z6418 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3825,(R Z7496 u85 85),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1348,(R (R Z5002 u12 12) u36 36),Z1348,Z1348⟩,⟨(R u44 (R (R Z2245 u12 12) u36 36) 44),Z5552,(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u44 (R (R Z2245 u12 12) u36 36) 44)⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6710 u128 128),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4174 u56 56),(R (R Z7689 u34 34) u98 98),(R u10 Z688 10)⟩,⟨Z1509,Z5124,Z1509,Z1509⟩,⟨Z2418,Z5751,Z2418,Z2418⟩,⟨(R u57 Z3118 57),Z6869,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z911,Z4468,Z7805,Z911⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5300,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R Z2588 u98 98),Z6046,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3326,Z7005,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3390,Z7034,(R u1 Z7 1)⟩,⟨(R u27 Z954 27),Z4552,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1811,Z5340,Z1811,Z1811⟩,⟨Z2641,(R Z6098 u128 128),Z2641,Z2641⟩⟩,⟨⟨(R u72 Z185 72),Z3690,Z7312,(R u72 Z185 72)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z4924 u12 12),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2054,Z5462,Z2054,Z2054⟩,⟨Z2788,(R (R Z6545 u34 34) u98 98),Z2788,Z2788⟩⟩,⟨⟨(R u91 Z554 91),Z3879,(R Z7545 u128 128),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),(R Z5040 u12 12),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),Z5607,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2945 121),Z6773,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z734 16),(R Z4276 u36 36),(R (R Z7739 u34 34) u98 98),(R u16 Z734 16)⟩,⟨Z1533,(R Z5154 u36 36),Z1533,Z1533⟩,⟨(R u16 Z2445 16),(R (R Z5783 u36 36) u56 56),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3181,(R (R Z6922 u34 34) u98 98),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3475,Z7087,(R u65 Z27 65)⟩,⟨(R u24 Z1007 24),Z4652,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u37 Z1878 37),Z5372,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2678,(R Z6242 u85 85),Z2678,Z2678⟩⟩,⟨⟨(R u72 Z284 72),Z3752,(R (R Z7356 u34 34) u98 98),(R u72 Z284 72)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4952 u12 12),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2118 44),(R Z5504 u56 56),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R Z2830 u56 56),Z6572,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z640,(R Z4074 u12 12),(R (R (R Z7592 u34 34) u85 85) u98 98),Z640⟩,⟨(R u91 Z1426 91),Z5081,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2359,(R Z5670 u36 36),Z2359,Z2359⟩,⟨(R u121 Z2980 121),(R Z6813 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z793 16),Z4342,(R (R (R Z7762 u34 34) u98 98) u128 128),(R u16 Z793 16)⟩,⟨Z1549,Z5184,Z1549,Z1549⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z5863 u56 56),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3211,Z6957,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z7126,(R u65 Z64 65)⟩,⟨Z1053,Z4688,Z1053,Z1053⟩,⟨Z1958,(R Z5404 u56 56),Z1958,Z1958⟩,⟨Z2694,Z6370,Z2694,Z2694⟩⟩,⟨⟨(R u72 Z380 72),Z3806,Z7383,(R u72 Z380 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4975 u12 12) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2209,Z5536,Z2209,Z2209⟩,⟨Z2854,(R Z6626 u128 128),Z2854,Z2854⟩⟩,⟨⟨(R u16 Z675 16),Z4128,(R Z7618 u85 85),(R u16 Z675 16)⟩,⟨Z1496,Z5104,Z1496,Z1496⟩,⟨Z2394,(R Z5734 u56 56),Z2394,Z2394⟩,⟨Z3093,(R (R Z6846 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨Z883,(R Z4408 u56 56),Z7785,Z883⟩,⟨(R u91 Z1590 91),Z5236,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2562 u34 34),(R (R Z5992 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3271,Z6990,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,Z7148,(R u65 Z127 65)⟩,⟨Z1104,(R Z4904 u12 12),Z1104,Z1104⟩,⟨(R u101 Z1995 101),Z5430,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2732 101),(R Z6438 u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3839,Z7516,(R u65 Z450 65)⟩,⟨(R Z1356 u74 74),(R (R Z5012 u12 12) u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2278 37),Z5570,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2923 57),Z6727,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z705,Z4184,(R (R Z7694 u34 34) u98 98),Z705⟩,⟨Z1513,Z5131,Z1513,Z1513⟩,⟨Z2427,(R Z5759 u36 36),Z2427,Z2427⟩,⟨(R u121 Z3138 121),Z6874,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z920,(R Z4500 u56 56),Z7810,Z920⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5316,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R Z2592 u98 98),(R (R Z6061 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3352,Z7010,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,(R Z7055 u85 85),(R u1 Z11 1)⟩,⟨(R u91 Z973 91),(R Z4572 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1815,Z5352,Z1815,Z1815⟩,⟨Z2646,(R (R Z6129 u34 34) u98 98),Z2646,Z2646⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3696,(R Z7324 u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u24 Z1149 24),(R Z4929 u12 12),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z2058 u102 102),(R Z5468 u36 36),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2797,(R (R Z6550 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z3883,(R Z7556 u128 128),(R (R Z612 u74 74) u80 80)⟩,⟨Z1394,(R (R Z5052 u12 12) u56 56),Z1394,Z1394⟩,⟨Z2339,Z5633,Z2339,Z2339⟩,⟨(R u57 Z2950 57),(R Z6793 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z765,Z4292,(R (R Z7744 u34 34) u98 98),Z765⟩,⟨Z1537,(R Z5161 u56 56),Z1537,Z1537⟩,⟨Z2449,(R Z5788 u36 36),Z2449,Z2449⟩,⟨Z3192,Z6927,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,Z7093,(R u65 Z31 65)⟩,⟨Z1019,(R Z4659 u56 56),Z1019,Z1019⟩,⟨(R u37 Z1885 37),(R Z5377 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2682,Z6260,Z2682,Z2682⟩⟩,⟨⟨Z300,Z3763,(R (R Z7360 u34 34) u98 98),Z300⟩,⟨(R Z1199 u88 88),(R Z4957 u12 12),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z5508,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2836,Z6586,Z2836,Z2836⟩⟩,⟨⟨Z647,(R (R Z4082 u12 12) u36 36),(R (R (R (R Z7596 u34 34) u85 85) u98 98) u128 128),Z647⟩,⟨(R u91 Z1430 91),Z5085,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2368,Z5691,Z2368,Z2368⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6829 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4353 u56 56),(R (R Z7766 u34 34) u98 98),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1554 27),Z5190,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2525 121),(R Z5870 u56 56),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3234,(R Z6962 u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3563,(R (R Z7132 u34 34) u98 98),(R u1 Z89 1)⟩,⟨Z1066,Z4704,Z1066,Z1066⟩,⟨(R u37 Z1962 37),(R Z5412 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2698,Z6394,Z2698,Z2698⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3816,Z7390,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4980 u12 12),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2219 u108 108),Z5541,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2858,Z6678,Z2858,Z2858⟩⟩,⟨⟨Z679,Z4144,(R Z7623 u85 85),Z679⟩,⟨Z1501,Z5112,Z1501,Z1501⟩,⟨Z2404,(R Z5739 u56 56),Z2404,Z2404⟩,⟨(R Z3102 u108 108),Z6851,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z898,Z4420,Z7789,Z898⟩,⟨(R u91 Z1597 91),(R Z5264 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2567 u34 34),Z6014,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3280,(R (R Z6996 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z141,Z3603,Z7158,Z141⟩,⟨(R u24 Z1108 24),(R Z4908 u12 12),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1999 101),(R Z5439 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2748 u85 85),(R (R Z6494 u34 34) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R u10 Z480 10) u12 12),Z3858,(R (R Z7526 u34 34) u98 98),(R (R u10 Z480 10) u12 12)⟩,⟨(R u27 Z1377 27),(R (R Z5018 u12 12) u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2287 37),(R Z5582 u56 56),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2932 121),(R Z6735 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4210,Z7699,(R (R Z718 u74 74) u80 80)⟩,⟨Z1517,Z5139,Z1517,Z1517⟩,⟨Z2432,(R Z5768 u36 36),Z2432,Z2432⟩,⟨(R u121 Z3149 121),Z6881,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z925,Z4524,(R Z7817 u128 128),Z925⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5323 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2600,Z6066,Z2600,Z2600⟩,⟨Z3359,(R Z7015 u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,Z7063,(R u65 Z19 65)⟩,⟨(R u91 Z982 91),(R Z4582 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1854,Z5362,Z1854,Z1854⟩,⟨Z2656,Z6135,Z2656,Z2656⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3729,(R Z7330 u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 Z1154 24),(R Z4937 u12 12),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u121 Z2093 121),(R Z5472 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2804 u102 102),(R (R Z6558 u34 34) u98 98),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3930,(R (R (R Z7578 u34 34) u85 85) u98 98),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1399 27),Z5062,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2348,Z5640,Z2348,Z2348⟩,⟨(R u57 Z2955 57),Z6800,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4308,(R (R Z7754 u34 34) u98 98),(R Z772 u80 80)⟩,⟨Z1541,Z5175,Z1541,Z1541⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z5848 u56 56),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3202,(R Z6931 u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z35,Z3517,(R Z7098 u85 85),Z35⟩,⟨Z1035,Z4666,Z1035,Z1035⟩,⟨(R u101 Z1896 101),(R Z5381 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2686,Z6282,Z2686,Z2686⟩⟩,⟨⟨(R Z323 u8 8),Z3783,Z7365,(R Z323 u8 8)⟩,⟨(R u24 Z1212 24),(R Z4963 u12 12),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z5517 u56 56),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2841,(R Z6598 u128 128),Z2841,Z2841⟩⟩,⟨⟨Z666,(R Z4104 u12 12),(R Z7601 u85 85),Z666⟩,⟨Z1469,Z5091,Z1469,Z1469⟩,⟨(R Z2377 u102 102),(R Z5714 u36 36),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6835,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4364,Z7771,(R u1 Z836 1)⟩,⟨(R u27 Z1565 27),Z5201,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,Z5958,Z2541,Z2541⟩,⟨(R Z3258 u128 128),(R Z6967 u85 85),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R (R (R Z7136 u34 34) u98 98) u128 128),(R u1 Z100 1)⟩,⟨(R u24 Z1096 24),(R Z4714 u56 56),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u37 Z1972 37),Z5416,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 Z2706 37),(R (R (R Z6410 u34 34) u85 85) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3821,(R (R (R Z7491 u34 34) u85 85) u98 98),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u10 Z1324 10),(R Z4995 u12 12),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2224 44),(R (R Z5547 u36 36) u56 56),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2897,(R Z6698 u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z4154,(R (R Z7629 u85 85) u128 128),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1505,(R Z5117 u36 36),Z1505,Z1505⟩,⟨Z2411,(R Z5747 u56 56),Z2411,Z2411⟩,⟨(R u57 Z3110 57),Z6857,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z905,Z4448,(R Z7795 u128 128),Z905⟩,⟨(R u24 (R u16 Z1620 16) 24),(R (R Z5273 u36 36) u56 56),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2578,(R Z6026 u128 128),Z2578,Z2578⟩,⟨(R Z3290 u56 56),(R (R (R Z7000 u34 34) u98 98) u128 128),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3645,Z7165,(R (R Z165 u12 12) u36 36)⟩,⟨Z1114,(R Z4912 u12 12),Z1114,Z1114⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5444 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6526,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z484 10),Z3862,(R (R (R Z7530 u34 34) u98 98) u128 128),(R u10 Z484 10)⟩,⟨(R u91 Z1381 91),(R (R Z5025 u12 12) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),Z5591,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2937 121),Z6742,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4240 u56 56),(R Z7704 u128 128),(R (R Z723 u74 74) u80 80)⟩,⟨Z1524,(R Z5144 u56 56),Z1524,Z1524⟩,⟨Z2437,(R Z5773 u36 36),Z2437,Z2437⟩,⟨Z3160,Z6892,Z3160,Z3160⟩⟩,⟨⟨Z930,Z4536,Z7837,Z930⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5329,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2618,Z6082,Z2618,Z2618⟩,⟨Z3376,Z7025,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R Z7030 u128 128),(R u1 Z4 1)⟩,⟨Z935,Z4546,Z7846,Z935⟩,⟨(R Z1788 u36 36),Z5337,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2630,Z6090,Z2630,Z2630⟩⟩,⟨⟨(R u72 Z179 72),Z3668,(R Z7171 u128 128),(R u72 Z179 72)⟩,⟨Z1141,(R Z4921 u12 12),Z1141,Z1141⟩,⟨(R u72 Z2044 72),Z5457,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2783,(R (R Z6538 u34 34) u98 98),Z2783,Z2783⟩⟩,⟨⟨(R u91 Z544 91),Z3874,(R Z7538 u128 128),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R Z5037 u12 12),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),(R Z5604 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2942 121),(R (R Z6769 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z731 16),Z4264,(R (R Z7736 u34 34) u98 98),(R u16 Z731 16)⟩,⟨Z1530,(R Z5150 u36 36),Z1530,Z1530⟩,⟨(R u44 (R u16 Z2442 16) 44),(R (R Z5779 u36 36) u56 56),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3175,Z6898,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3471,Z7084,(R u65 Z24 65)⟩,⟨(R u24 Z1001 24),Z4612,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5369 u56 56),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2675,Z6158,Z2675,Z2675⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3747,Z7351,(R (R Z270 u8 8) u38 38)⟩,⟨Z1174,(R Z4945 u12 12),Z1174,Z1174⟩,⟨(R u121 Z2109 121),Z5492,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2827 u56 56),(R (R (R Z6566 u34 34) u98 98) u128 128),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z630,(R Z4064 u12 12),(R (R (R Z7588 u34 34) u85 85) u98 98),Z630⟩,⟨(R u91 Z1423 91),Z5076,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2355 u38 38),Z5660,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2977 121),(R Z6809 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4328,(R (R Z7759 u34 34) u98 98),(R u16 Z780 16)⟩,⟨Z1546,Z5180,Z1546,Z1546⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z5853 u56 56),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨(R Z3207 u128 128),Z6953,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3539,(R Z7104 u85 85),(R u1 Z41 1)⟩,⟨(R Z1041 u88 88),(R Z4679 u56 56),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1902 101),Z5400,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2691,(R (R Z6362 u34 34) u98 98),Z2691,Z2691⟩⟩,⟨⟨(R u72 Z334 72),Z3792,Z7372,(R u72 Z334 72)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R Z4969 u12 12) u36 36),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2181,Z5530,Z2181,Z2181⟩,⟨Z2850,Z6612,Z2850,Z2850⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z4120 u12 12),(R Z7608 u85 85),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1483,Z5099,Z1483,Z1483⟩,⟨Z2388,Z5730,Z2388,Z2388⟩,⟨(R u44 Z3066 44),(R (R Z6843 u34 34) u98 98),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4382 u36 36),Z7782,(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z5215,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2554,(R (R Z5989 u34 34) u98 98),Z2554,Z2554⟩,⟨Z3267,Z6983,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R Z7144 u128 128),(R u65 Z118 65)⟩,⟨Z1101,Z4726,Z1101,Z1101⟩,⟨(R u101 Z1986 101),Z5426,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u37 Z2720 37),(R Z6426 u85 85),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3830,(R Z7498 u85 85),(R u1 Z417 1)⟩,⟨Z1351,(R Z5003 u12 12),Z1351,Z1351⟩,⟨(R u44 (R (R Z2248 u12 12) u36 36) 44),(R Z5555 u56 56),(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u44 (R (R Z2248 u12 12) u36 36) 44)⟩,⟨(R (R Z2911 u88 88) u128 128),(R (R Z6721 u34 34) u98 98),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4176 u56 56),(R (R Z7691 u34 34) u98 98),(R u10 Z689 10)⟩,⟨Z1510,Z5125,Z1510,Z1510⟩,⟨Z2420,Z5752,Z2420,Z2420⟩,⟨(R u121 Z3132 121),Z6870,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z913,Z4472,Z7806,Z913⟩,⟨(R (R Z1653 u80 80) u88 88),Z5304,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2589,(R Z6050 u85 85),Z2589,Z2589⟩,⟨Z3339,Z7006,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R Z7035 u128 128),(R u1 Z8 1)⟩,⟨(R u91 Z964 91),(R Z4560 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1812,Z5341,Z1812,Z1812⟩,⟨Z2642,Z6114,Z2642,Z2642⟩⟩,⟨⟨(R u72 Z186 72),Z3691,Z7314,(R u72 Z186 72)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z4926 u12 12),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u72 Z2055 72),Z5463,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2790,(R (R Z6546 u34 34) u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z557 91),Z3880,Z7552,(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),(R Z5041 u12 12),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2325,(R Z5610 u36 36),Z2325,Z2325⟩,⟨Z2946,Z6774,Z2946,Z2946⟩⟩,⟨⟨Z739,Z4280,(R (R (R Z7740 u34 34) u98 98) u128 128),Z739⟩,⟨Z1534,(R Z5155 u36 36),Z1534,Z1534⟩,⟨(R u44 Z2446 44),(R (R Z5784 u36 36) u56 56),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3182,Z6923,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,Z7089,(R u65 Z28 65)⟩,⟨(R u24 Z1008 24),Z4656,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1879 37),(R Z5373 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2679,(R (R Z6254 u34 34) u98 98),Z2679,Z2679⟩⟩,⟨⟨(R u72 Z285 72),Z3753,(R (R Z7357 u34 34) u98 98),(R u72 Z285 72)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4953 u12 12),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 (R u10 Z2121 10) 44),(R Z5505 u56 56),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R Z2831 u56 56),Z6578,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z642,(R Z4076 u12 12),(R (R (R Z7593 u34 34) u85 85) u98 98),Z642⟩,⟨(R u91 Z1427 91),Z5082,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2361,(R Z5671 u36 36),Z2361,Z2361⟩,⟨(R u121 Z2981 121),(R Z6814 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z4344,(R (R Z7763 u34 34) u98 98),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨Z1550,(R Z5187 u56 56),Z1550,Z1550⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z5864 u56 56),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3219,(R Z6958 u128 128),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3548,(R (R Z7128 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z1057,Z4692,Z1057,Z1057⟩,⟨(R u37 Z1959 37),Z5405,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2695,Z6378,Z2695,Z2695⟩⟩,⟨⟨(R u72 Z383 72),Z3810,Z7384,(R u72 Z383 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4976 u12 12),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2211,Z5537,Z2211,Z2211⟩,⟨Z2855,Z6658,Z2855,Z2855⟩⟩,⟨⟨(R u10 Z676 10),Z4132,(R Z7619 u85 85),(R u10 Z676 10)⟩,⟨(R Z1498 u85 85),Z5106,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2398,Z5735,Z2398,Z2398⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R (R Z6847 u34 34) u98 98) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z888,Z4412,(R Z7786 u128 128),Z888⟩,⟨(R u91 Z1591 91),Z5247,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2563,Z5998,Z2563,Z2563⟩,⟨Z3274,(R (R Z6992 u34 34) u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3598,Z7149,(R u65 Z129 65)⟩,⟨Z1105,(R Z4905 u12 12),Z1105,Z1105⟩,⟨(R u101 Z1996 101),Z5431,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2734 101),(R Z6442 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z455 u74 74),Z3840,(R (R Z7522 u34 34) u98 98),(R Z455 u74 74)⟩,⟨(R Z1357 u74 74),(R (R Z5013 u12 12) u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2281 37),Z5571,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2929 57),Z6728,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z706,Z4188,(R (R Z7695 u34 34) u98 98),Z706⟩,⟨Z1514,Z5133,Z1514,Z1514⟩,⟨Z2428,(R Z5760 u36 36),Z2428,Z2428⟩,⟨(R u121 Z3142 121),Z6875,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z921,(R Z4514 u36 36),(R Z7811 u128 128),Z921⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5317 u36 36),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R Z2593 u98 98),(R (R Z6062 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3353,Z7011,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3420,Z7057,(R u1 Z15 1)⟩,⟨(R u91 Z977 91),(R (R Z4574 u36 36) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1817,(R Z5353 u36 36),Z1817,Z1817⟩,⟨Z2647,(R (R Z6130 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3699,(R Z7326 u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u24 Z1150 24),(R Z4930 u12 12),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u57 Z2070 57),(R (R Z5469 u36 36) u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2800 u102 102),(R (R Z6552 u34 34) u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z3886,Z7558,(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u27 Z1395 27),(R Z5054 u12 12),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2341,(R Z5634 u56 56),Z2341,Z2341⟩,⟨(R u57 Z2951 57),Z6795,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z768,Z4296,(R (R Z7745 u34 34) u98 98),Z768⟩,⟨Z1538,Z5163,Z1538,Z1538⟩,⟨(R u16 Z2450 16),(R Z5839 u56 56),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3193,Z6928,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R Z7094 u128 128),(R u65 Z32 65)⟩,⟨Z1029,(R Z4660 u56 56),Z1029,Z1029⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z5378 u36 36) u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2683,Z6262,Z2683,Z2683⟩⟩,⟨⟨Z320,Z3775,(R (R (R Z7361 u34 34) u98 98) u128 128),Z320⟩,⟨(R u24 Z1202 24),(R Z4958 u12 12),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5509,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2837,Z6590,Z2837,Z2837⟩⟩,⟨⟨Z648,(R (R Z4084 u12 12) u36 36),(R Z7597 u85 85),Z648⟩,⟨Z1446,Z5086,Z1446,Z1446⟩,⟨Z2371,(R Z5709 u36 36),Z2371,Z2371⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6830,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(R Z4355 u56 56),(R (R (R Z7767 u34 34) u98 98) u128 128),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u27 Z1559 27),Z5191,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),(R Z5871 u56 56),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3251,(R Z6963 u85 85),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R (R Z7133 u34 34) u98 98),(R u1 Z90 1)⟩,⟨Z1067,Z4708,Z1067,Z1067⟩,⟨(R u37 Z1969 37),(R Z5413 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2699,(R Z6398 u128 128),Z2699,Z2699⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3817,(R Z7394 u128 128),(R (R u72 Z402 72) u88 88)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4983 u12 12),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2220 u108 108),(R Z5544 u36 36),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2886,Z6682,Z2886,Z2886⟩⟩,⟨⟨Z681,Z4146,(R Z7624 u85 85),Z681⟩,⟨Z1502,Z5113,Z1502,Z1502⟩,⟨Z2406,(R Z5743 u56 56),Z2406,Z2406⟩,⟨(R (R Z3103 u108 108) u128 128),Z6852,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z899,Z4424,(R Z7790 u128 128),Z899⟩,⟨(R u91 Z1598 91),Z5265,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2568,Z6016,Z2568,Z2568⟩,⟨Z3283,(R (R Z6997 u34 34) u98 98),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3613,Z7159,(R (R Z162 u8 8) u12 12)⟩,⟨(R u24 Z1109 24),(R Z4909 u12 12),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z2000 101),Z5440,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2753,(R (R Z6495 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R (R u10 Z481 10) u12 12),Z3859,(R (R Z7527 u34 34) u98 98),(R (R u10 Z481 10) u12 12)⟩,⟨(R u91 Z1378 91),(R (R Z5020 u12 12) u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2290 37),Z5584,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2933 121),(R (R Z6738 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4212,Z7700,(R (R Z719 u74 74) u80 80)⟩,⟨Z1518,Z5140,Z1518,Z1518⟩,⟨Z2434,(R (R Z5770 u36 36) u56 56),Z2434,Z2434⟩,⟨(R u121 Z3150 121),Z6885,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z927,Z4526,Z7833,Z927⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5324,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2613,Z6068,Z2613,Z2613⟩,⟨Z3372,Z7022,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3446,Z7064,(R u65 Z20 65)⟩,⟨Z985,(R Z4584 u36 36),Z985,Z985⟩,⟨Z1863,(R Z5363 u36 36),Z1863,Z1863⟩,⟨Z2662,Z6136,Z2662,Z2662⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3739,(R (R Z7343 u34 34) u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1156 24),(R Z4938 u12 12),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u121 Z2096 121),Z5488,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2805 u102 102),(R (R Z6561 u34 34) u98 98),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z4050 u12 12),(R Z7579 u85 85),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u27 Z1401 27),Z5064,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2350 u38 38),Z5642,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2973 121),Z6803,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4312,(R (R Z7755 u34 34) u98 98),(R Z773 u80 80)⟩,⟨Z1542,Z5176,Z1542,Z1542⟩,⟨(R u44 (R u16 Z2454 16) 44),(R Z5849 u56 56),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3203,(R Z6946 u85 85),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3519,(R Z7099 u85 85),(R u1 Z36 1)⟩,⟨(R Z1036 u88 88),Z4668,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1897 101),(R Z5386 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2687,Z6286,Z2687,Z2687⟩⟩,⟨⟨(R Z324 u8 8),Z3784,Z7366,(R Z324 u8 8)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4964 u12 12),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2170,Z5518,Z2170,Z2170⟩,⟨Z2842,(R Z6600 u128 128),Z2842,Z2842⟩⟩,⟨⟨Z668,(R (R Z4107 u12 12) u56 56),(R Z7602 u85 85),Z668⟩,⟨Z1470,(R Z5092 u36 36),Z1470,Z1470⟩,⟨(R Z2379 u102 102),(R Z5715 u36 36),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6837,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u1 Z840 1),Z4368,Z7772,(R u1 Z840 1)⟩,⟨(R u27 Z1566 27),(R Z5204 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2542,Z5966,Z2542,Z2542⟩,⟨(R Z3259 u128 128),(R Z6968 u85 85),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,Z7137,(R u1 Z101 1)⟩,⟨(R u24 Z1097 24),(R Z4716 u56 56),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u37 Z1973 37),Z5417,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u37 Z2708 37),(R (R (R Z6412 u34 34) u85 85) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z406,Z3822,(R Z7492 u85 85),Z406⟩,⟨(R u10 Z1327 10),(R Z4997 u12 12),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u44 Z2226 44),(R Z5548 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R (R Z2907 u88 88) u128 128),Z6702,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u16 Z685 16),Z4162,(R Z7630 u85 85),(R u16 Z685 16)⟩,⟨Z1506,Z5119,Z1506,Z1506⟩,⟨Z2414,(R Z5748 u56 56),Z2414,Z2414⟩,⟨(R u57 Z3111 57),Z6858,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z906,(R Z4456 u56 56),(R Z7796 u128 128),Z906⟩,⟨(R u24 Z1621 24),(R Z5276 u36 36),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2580,Z6030,Z2580,Z2580⟩,⟨Z3317,Z7001,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z3649,(R Z7166 u128 128),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨Z1115,(R Z4913 u12 12),Z1115,Z1115⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5447,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6533 u34 34) u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R u10 Z485 10) u12 12),Z3864,Z7531,(R (R u10 Z485 10) u12 12)⟩,⟨(R u91 Z1382 91),(R Z5026 u12 12),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),Z5596,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2938 121),Z6744,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z724,Z4253,Z7719,Z724⟩,⟨Z1526,Z5145,Z1526,Z1526⟩,⟨Z2438,(R Z5774 u36 36),Z2438,Z2438⟩,⟨Z3166,Z6893,Z3166,Z3166⟩⟩,⟨⟨Z931,(R Z4538 u56 56),Z7838,Z931⟩,⟨Z1765,Z5333,Z1765,Z1765⟩,⟨Z2621,Z6084,Z2621,Z2621⟩,⟨Z3378,(R Z7026 u128 128),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,Z7031,(R u1 Z5 1)⟩,⟨(R u27 Z941 27),Z4548,(R Z7848 u128 128),(R u27 Z941 27)⟩,⟨Z1799,Z5338,Z1799,Z1799⟩,⟨Z2632,Z6091,Z2632,Z2632⟩⟩,⟨⟨(R u72 Z180 72),Z3683,(R (R Z7310 u34 34) u98 98),(R u72 Z180 72)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z4922 u12 12),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2045,(R Z5460 u56 56),Z2045,Z2045⟩,⟨Z2784,(R (R Z6539 u34 34) u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z546 91),Z3875,Z7540,(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),(R (R Z5038 u12 12) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),Z5605,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2943 121),Z6770,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4268,(R (R Z7737 u34 34) u98 98),(R u16 Z732 16)⟩,⟨Z1531,(R Z5151 u36 36),Z1531,Z1531⟩,⟨Z2443,(R Z5780 u36 36),Z2443,Z2443⟩,⟨Z3178,(R Z6919 u85 85),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3472,(R (R Z7085 u34 34) u98 98),(R u65 Z25 65)⟩,⟨(R u24 Z1002 24),Z4616,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1869 u108 108),Z5370,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2676,Z6162,Z2676,Z2676⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3749,(R (R Z7353 u34 34) u98 98),(R (R Z271 u8 8) u38 38)⟩,⟨Z1193,(R Z4946 u12 12),Z1193,Z1193⟩,⟨Z2112,Z5493,Z2112,Z2112⟩,⟨(R Z2828 u56 56),(R (R (R Z6568 u34 34) u98 98) u128 128),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z634,(R Z4068 u12 12),(R (R (R Z7589 u34 34) u85 85) u98 98),Z634⟩,⟨(R u91 Z1424 91),Z5077,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2356,Z5661,Z2356,Z2356⟩,⟨(R u121 Z2978 121),(R Z6810 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4330 u36 36),(R (R Z7760 u34 34) u98 98),(R u16 Z781 16)⟩,⟨Z1547,Z5181,Z1547,Z1547⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z5857 u56 56),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨(R Z3208 u128 128),Z6954,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3545,(R (R Z7118 u34 34) u98 98),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1044,(R Z4680 u56 56),Z1044,Z1044⟩,⟨(R u101 Z1903 101),Z5401,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2692,(R (R Z6364 u34 34) u98 98),Z2692,Z2692⟩⟩,⟨⟨(R u72 Z335 72),Z3795,Z7374,(R u72 Z335 72)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z4970 u12 12),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2196,(R Z5532 u36 36),Z2196,Z2196⟩,⟨Z2852,Z6614,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z673 16),Z4122,(R Z7609 u85 85),(R u16 Z673 16)⟩,⟨(R Z1494 u85 85),Z5101,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2389,Z5732,Z2389,Z2389⟩,⟨(R u44 Z3069 44),(R (R Z6844 u34 34) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u65 Z872 65),(R Z4384 u36 36),Z7783,(R u65 Z872 65)⟩,⟨(R u91 Z1585 91),(R Z5218 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2556,(R (R Z5990 u34 34) u98 98),Z2556,Z2556⟩,⟨Z3268,Z6986,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,Z7146,(R u65 Z125 65)⟩,⟨Z1102,Z4728,Z1102,Z1102⟩,⟨(R u101 Z1987 101),(R Z5427 u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2722,(R Z6430 u85 85),Z2722,Z2722⟩⟩,⟨⟨(R u65 Z443 65),Z3833,(R (R Z7512 u34 34) u98 98),(R u65 Z443 65)⟩,⟨(R Z1354 u74 74),(R Z5005 u12 12),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 (R (R Z2249 u12 12) u36 36) 44),(R Z5568 u56 56),(R u44 (R (R Z2249 u12 12) u36 36) 44),(R u44 (R (R Z2249 u12 12) u36 36) 44)⟩,⟨(R u57 Z2915 57),Z6722,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 Z690 10),Z4178,(R (R Z7692 u34 34) u98 98),(R u10 Z690 10)⟩,⟨Z1511,Z5127,Z1511,Z1511⟩,⟨Z2421,(R Z5754 u36 36),Z2421,Z2421⟩,⟨(R u121 Z3136 121),Z6872,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z916,(R Z4474 u36 36),(R Z7807 u128 128),Z916⟩,⟨(R (R Z1654 u88 88) u128 128),Z5313,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2590 u98 98),(R Z6052 u85 85),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3341,Z7007,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R Z7036 u128 128),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),(R Z4564 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1813,(R Z5348 u56 56),Z1813,Z1813⟩,⟨Z2644,(R Z6118 u85 85),Z2644,Z2644⟩⟩,⟨⟨Z187,Z3692,(R (R (R Z7322 u34 34) u85 85) u98 98),Z187⟩,⟨(R Z1147 u88 88),(R (R Z4927 u12 12) u36 36),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u72 Z2056 72),(R Z5466 u36 36),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2792,(R (R Z6547 u34 34) u98 98),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z558 91),Z3881,Z7554,(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),(R (R Z5043 u12 12) u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2329,(R Z5615 u36 36),Z2329,Z2329⟩,⟨(R u57 Z2947 57),Z6775,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z761,Z4286,(R (R Z7742 u34 34) u98 98),Z761⟩,⟨Z1535,(R Z5156 u36 36),Z1535,Z1535⟩,⟨(R u44 Z2447 44),(R (R Z5785 u36 36) u56 56),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3183,Z6924,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,Z7090,(R u65 Z29 65)⟩,⟨Z1013,(R Z4657 u56 56),Z1013,Z1013⟩,⟨(R u37 Z1880 37),(R Z5375 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2680,(R (R Z6256 u34 34) u98 98),Z2680,Z2680⟩⟩,⟨⟨(R u72 Z287 72),Z3754,(R (R Z7358 u34 34) u98 98),(R u72 Z287 72)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4955 u12 12),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z5506,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2833,Z6580,Z2833,Z2833⟩⟩,⟨⟨Z643,(R Z4078 u12 12),(R (R (R Z7594 u34 34) u85 85) u98 98),Z643⟩,⟨(R u91 Z1428 91),Z5083,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2365,Z5688,Z2365,Z2365⟩,⟨(R u121 Z2982 121),(R Z6815 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z4348,(R (R Z7764 u34 34) u98 98),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨Z1551,(R Z5188 u56 56),Z1551,Z1551⟩,⟨(R u57 Z2490 57),(R Z5865 u56 56),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3225,(R Z6960 u85 85),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3550,(R (R Z7129 u34 34) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1063,(R Z4696 u56 56),Z1063,Z1063⟩,⟨(R u37 Z1960 37),Z5407,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2696,Z6381,Z2696,Z2696⟩⟩,⟨⟨(R u72 Z386 72),Z3811,Z7386,(R u72 Z386 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4977 u12 12),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2214,(R Z5538 u56 56),Z2214,Z2214⟩,⟨Z2856,Z6666,Z2856,Z2856⟩⟩,⟨⟨(R u10 Z677 10),Z4136,(R Z7620 u85 85),(R u10 Z677 10)⟩,⟨(R Z1499 u85 85),Z5108,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2401,Z5736,Z2401,Z2401⟩,⟨(R Z3100 u128 128),Z6848,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z894,Z4416,Z7787,Z894⟩,⟨(R u91 Z1592 91),(R Z5248 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2564 u34 34),Z6000,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3276,(R (R Z6993 u34 34) u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3599,Z7150,(R u65 Z130 65)⟩,⟨(R u24 Z1106 24),(R Z4906 u12 12),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z1997 101),Z5432,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2738 101),(R (R Z6446 u85 85) u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u10 Z469 10),Z3841,(R (R Z7523 u34 34) u98 98),(R u10 Z469 10)⟩,⟨(R Z1358 u74 74),(R (R Z5014 u12 12) u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2284 37),Z5578,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2930 121),Z6732,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z707,Z4198,(R (R (R Z7696 u34 34) u98 98) u128 128),Z707⟩,⟨Z1515,Z5136,Z1515,Z1515⟩,⟨Z2429,(R Z5761 u36 36),Z2429,Z2429⟩,⟨(R u121 Z3143 121),(R Z6877 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z922,(R Z4516 u36 36),(R Z7814 u128 128),Z922⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5320,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2594,(R (R Z6063 u34 34) u98 98),Z2594,Z2594⟩,⟨Z3355,Z7012,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R (R Z7058 u34 34) u98 98),(R u1 Z17 1)⟩,⟨(R u91 Z979 91),(R (R Z4576 u36 36) u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1850,Z5356,Z1850,Z1850⟩,⟨Z2649,(R (R Z6131 u34 34) u98 98),Z2649,Z2649⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3724,(R Z7327 u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u24 Z1151 24),(R Z4931 u12 12),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u57 Z2076 57),(R Z5470 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2802 u102 102),(R (R Z6554 u34 34) u98 98),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z3890,Z7559,(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u27 Z1396 27),(R Z5055 u12 12),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2342,Z5635,Z2342,Z2342⟩,⟨(R u57 Z2952 57),(R (R Z6796 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z770,(R Z4300 u56 56),(R (R Z7746 u34 34) u98 98),Z770⟩,⟨Z1539,Z5172,Z1539,Z1539⟩,⟨(R u16 Z2451 16),(R Z5843 u56 56),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3194,Z6929,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3512,(R Z7096 u85 85),(R u65 Z33 65)⟩,⟨Z1030,Z4662,Z1030,Z1030⟩,⟨(R u101 Z1894 101),(R Z5379 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2684,Z6264,Z2684,Z2684⟩⟩,⟨⟨(R Z321 u8 8),Z3776,Z7362,(R Z321 u8 8)⟩,⟨(R u24 Z1203 24),(R Z4959 u12 12),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z5510,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2839,Z6592,Z2839,Z2839⟩⟩,⟨⟨Z657,(R Z4088 u12 12),(R Z7599 u85 85),Z657⟩,⟨Z1447,Z5089,Z1447,Z1447⟩,⟨Z2374,(R Z5710 u36 36),Z2374,Z2374⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6833,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R Z4356 u56 56),(R (R (R Z7768 u34 34) u98 98) u128 128),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u27 Z1560 27),Z5192,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2532 121),Z5872,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3252,(R Z6965 u85 85),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3568,(R (R Z7134 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z1068,(R Z4710 u56 56),Z1068,Z1068⟩,⟨(R u37 Z1970 37),(R Z5414 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2700,(R Z6406 u85 85),Z2700,Z2700⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3818,Z7395,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4992 u12 12) u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2221 u108 108),(R Z5545 u36 36),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2888,Z6690,Z2888,Z2888⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4148,(R Z7625 u85 85),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1503,Z5115,Z1503,Z1503⟩,⟨Z2407,Z5745,Z2407,Z2407⟩,⟨Z3105,Z6853,Z3105,Z3105⟩⟩,⟨⟨Z901,Z4428,(R Z7793 u128 128),Z901⟩,⟨Z1606,(R Z5269 u36 36),Z1606,Z1606⟩,⟨Z2571,Z6018,Z2571,Z2571⟩,⟨(R Z3288 u56 56),(R (R Z6998 u34 34) u98 98),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3620,Z7161,(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R u24 Z1110 24),(R Z4910 u12 12),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2011,Z5441,Z2011,Z2011⟩,⟨Z2758,Z6498,Z2758,Z2758⟩⟩,⟨⟨(R (R u10 Z482 10) u12 12),Z3860,(R (R Z7528 u34 34) u98 98),(R (R u10 Z482 10) u12 12)⟩,⟨(R u91 Z1379 91),(R Z5021 u12 12),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2291 37),Z5587,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2934 121),Z6739,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4214 u36 36),Z7701,(R (R Z720 u74 74) u80 80)⟩,⟨Z1519,Z5141,Z1519,Z1519⟩,⟨Z2435,(R Z5771 u36 36),Z2435,Z2435⟩,⟨Z3155,(R Z6888 u85 85),Z3155,Z3155⟩⟩,⟨⟨Z928,Z4528,Z7835,Z928⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5325,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2615,Z6070,Z2615,Z2615⟩,⟨Z3373,Z7023,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3447,Z7066,(R u65 Z21 65)⟩,⟨Z989,(R Z4588 u36 36),Z989,Z989⟩,⟨(R (R Z1865 u98 98) u108 108),Z5364,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6138,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3742,Z7344,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 Z1158 24),(R Z4940 u12 12),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u121 Z2100 121),Z5489,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2806,(R (R Z6562 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨Z618,(R Z4052 u12 12),(R Z7584 u85 85),Z618⟩,⟨(R u27 Z1403 27),(R Z5069 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2351 u38 38),(R Z5648 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2974 121),Z6804,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4316,(R (R Z7756 u34 34) u98 98),(R Z774 u80 80)⟩,⟨Z1543,Z5177,Z1543,Z1543⟩,⟨(R u16 Z2455 16),Z5850,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3204,(R (R Z6949 u34 34) u98 98),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3521,(R Z7101 u85 85),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1037 u88 88),Z4670,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1898 101),Z5397,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2688,Z6288,Z2688,Z2688⟩⟩,⟨⟨Z326,Z3786,Z7367,Z326⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z4965 u12 12),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u44 Z2171 44),Z5519,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2843,Z6606,Z2843,Z2843⟩⟩,⟨⟨Z669,(R (R Z4108 u12 12) u56 56),(R (R Z7604 u85 85) u128 128),Z669⟩,⟨Z1473,Z5095,Z1473,Z1473⟩,⟨(R Z2380 u102 102),(R Z5716 u36 36),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6839 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u1 Z842 1),Z4372,Z7773,(R u1 Z842 1)⟩,⟨(R u27 Z1571 27),Z5205,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2545,Z5974,Z2545,Z2545⟩,⟨(R Z3260 u128 128),(R Z6969 u85 85),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,Z7140,(R u65 Z115 65)⟩,⟨(R u24 Z1098 24),(R Z4720 u56 56),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u37 Z1974 37),Z5420,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u37 Z2710 37),(R Z6414 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3823,(R Z7493 u85 85),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1329,(R Z4999 u12 12),Z1329,Z1329⟩,⟨(R u44 Z2229 44),(R Z5549 u36 36),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z2908 u88 88),Z6704,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u16 Z686 16),Z4164,(R (R Z7632 u85 85) u128 128),(R u16 Z686 16)⟩,⟨Z1507,Z5120,Z1507,Z1507⟩,⟨Z2415,(R Z5749 u56 56),Z2415,Z2415⟩,⟨(R u57 Z3112 57),Z6860,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z909,Z4460,Z7803,Z909⟩,⟨(R u16 Z1622 16),Z5278,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2582,Z6038,Z2582,Z2582⟩,⟨Z3319,Z7003,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3651,Z7167,(R u72 Z173 72)⟩,⟨Z1138,(R Z4914 u12 12),Z1138,Z1138⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5451,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6534 u34 34) u98 98),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u27 Z524 27),Z3866,Z7533,(R u27 Z524 27)⟩,⟨(R u91 Z1383 91),(R Z5029 u12 12),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),Z5600,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2939 121),Z6745,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4255,Z7721,(R u16 Z726 16)⟩,⟨Z1527,Z5146,Z1527,Z1527⟩,⟨(R u16 Z2439 16),(R (R Z5775 u36 36) u56 56),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3172,Z6895,Z3172,Z3172⟩⟩,⟨⟨Z932,(R Z4540 u56 56),(R Z7839 u128 128),Z932⟩,⟨Z1782,Z5334,Z1782,Z1782⟩,⟨Z2623,Z6086,Z2623,Z2623⟩,⟨Z3380,Z7027,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3388,(R Z7033 u128 128),(R u1 Z6 1)⟩,⟨(R u27 Z945 27),Z4550,(R Z7852 u128 128),(R u27 Z945 27)⟩,⟨Z1808,Z5339,Z1808,Z1808⟩,⟨Z2639,Z6094,Z2639,Z2639⟩⟩,⟨⟨(R u72 Z184 72),Z3689,Z7311,(R u72 Z184 72)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z4923 u12 12),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u72 Z2047 72),Z5461,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2786,(R (R Z6540 u34 34) u98 98),Z2786,Z2786⟩⟩,⟨⟨(R u91 Z548 91),Z3877,Z7541,(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),(R Z5039 u12 12),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),Z5606,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2944 121),Z6771,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4272,(R (R Z7738 u34 34) u98 98),(R u16 Z733 16)⟩,⟨Z1532,(R (R Z5153 u36 36) u56 56),Z1532,Z1532⟩,⟨(R u16 Z2444 16),(R Z5782 u36 36),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3180,Z6921,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3473,Z7086,(R u65 Z26 65)⟩,⟨Z1005,Z4620,Z1005,Z1005⟩,⟨(R (R Z1870 u98 98) u108 108),Z5371,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2677,(R Z6166 u128 128),Z2677,Z2677⟩⟩,⟨⟨(R Z272 u38 38),Z3750,(R (R Z7354 u34 34) u98 98),(R Z272 u38 38)⟩,⟨Z1194,(R (R Z4948 u12 12) u56 56),Z1194,Z1194⟩,⟨Z2117,(R Z5503 u56 56),Z2117,Z2117⟩,⟨(R Z2829 u56 56),Z6570,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z639,(R Z4072 u12 12),(R (R (R Z7591 u34 34) u85 85) u98 98),Z639⟩,⟨(R u91 Z1425 91),(R Z5078 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2358,Z5662,Z2358,Z2358⟩,⟨(R u121 Z2979 121),(R Z6812 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4332 u36 36),(R (R Z7761 u34 34) u98 98),(R u16 Z787 16)⟩,⟨Z1548,(R Z5183 u56 56),Z1548,Z1548⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z5858 u56 56),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨(R Z3210 u128 128),Z6956,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,Z7119,(R u65 Z62 65)⟩,⟨Z1051,Z4684,Z1051,Z1051⟩,⟨(R (R u101 Z1904 101) u102 102),Z5402,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2693,Z6366,Z2693,Z2693⟩⟩,⟨⟨Z352,Z3799,(R Z7376 u128 128),Z352⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4972 u12 12),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2207,Z5535,Z2207,Z2207⟩,⟨Z2853,Z6618,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z674 16),Z4124,(R (R Z7611 u85 85) u128 128),(R u16 Z674 16)⟩,⟨(R Z1495 u85 85),Z5103,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2392,Z5733,Z2392,Z2392⟩,⟨Z3074,(R (R Z6845 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨(R Z878 u85 85),Z4396,Z7784,(R Z878 u85 85)⟩,⟨(R u91 Z1586 91),(R Z5231 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2559,(R (R Z5991 u34 34) u98 98),Z2559,Z2559⟩,⟨Z3270,Z6988,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,Z7147,(R u65 Z126 65)⟩,⟨Z1103,Z4732,Z1103,Z1103⟩,⟨(R u101 Z1988 101),Z5428,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u101 Z2729 101),(R Z6434 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3835,Z7513,(R u65 Z447 65)⟩,⟨Z1355,(R (R Z5008 u12 12) u56 56),Z1355,Z1355⟩,⟨Z2276,Z5569,Z2276,Z2276⟩,⟨(R u57 Z2916 57),Z6723,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z691,Z4180,(R (R Z7693 u34 34) u98 98),Z691⟩,⟨Z1512,(R Z5128 u36 36),Z1512,Z1512⟩,⟨Z2424,(R (R Z5757 u36 36) u56 56),Z2424,Z2424⟩,⟨(R u121 Z3137 121),(R Z6873 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z918,Z4480,Z7809,Z918⟩,⟨(R (R Z1655 u80 80) u128 128),Z5315,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2591 u98 98),Z6058,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3351,(R Z7008 u128 128),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3415,Z7054,(R u1 Z10 1)⟩,⟨(R u91 Z971 91),(R Z4568 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1814,Z5350,Z1814,Z1814⟩,⟨Z2645,Z6126,Z2645,Z2645⟩⟩,⟨⟨Z191,Z3694,(R Z7323 u85 85),Z191⟩,⟨Z1148,(R Z4928 u12 12),Z1148,Z1148⟩,⟨(R u72 Z2057 72),(R Z5467 u36 36),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2794,(R (R Z6549 u34 34) u98 98),Z2794,Z2794⟩⟩,⟨⟨Z560,Z3882,Z7555,Z560⟩,⟨(R u91 Z1393 91),(R (R Z5051 u12 12) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2335,(R Z5616 u36 36),Z2335,Z2335⟩,⟨(R u57 Z2948 57),Z6777,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z764,Z4288,(R (R Z7743 u34 34) u98 98),Z764⟩,⟨Z1536,Z5158,Z1536,Z1536⟩,⟨(R u44 (R u16 Z2448 16) 44),(R Z5787 u36 36),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3184,Z6926,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,Z7092,(R u65 Z30 65)⟩,⟨Z1018,(R Z4658 u56 56),Z1018,Z1018⟩,⟨(R u37 Z1881 37),(R Z5376 u36 36),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2681,Z6258,Z2681,Z2681⟩⟩,⟨⟨(R Z298 u102 102),Z3756,(R (R Z7359 u34 34) u98 98),(R Z298 u102 102)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z4956 u12 12) u36 36),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5507,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2834,Z6582,Z2834,Z2834⟩⟩,⟨⟨Z644,(R Z4080 u12 12),(R (R (R Z7595 u34 34) u85 85) u98 98),Z644⟩,⟨(R u91 Z1429 91),(R Z5084 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,Z5690,Z2367,Z2367⟩,⟨Z2998,(R Z6816 u85 85),Z2998,Z2998⟩⟩,⟨⟨(R u16 (R Z800 u12 12) 16),Z4352,(R (R (R Z7765 u34 34) u98 98) u128 128),(R u16 (R Z800 u12 12) 16)⟩,⟨Z1552,(R Z5189 u56 56),Z1552,Z1552⟩,⟨(R u121 Z2516 121),(R Z5869 u56 56),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3233,(R (R (R Z6961 u34 34) u85 85) u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z88,Z3551,(R (R Z7131 u34 34) u98 98),Z88⟩,⟨Z1065,Z4700,Z1065,Z1065⟩,⟨(R u37 Z1961 37),(R Z5408 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2697,Z6390,Z2697,Z2697⟩⟩,⟨⟨(R u72 Z392 72),Z3814,Z7388,(R u72 Z392 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4979 u12 12),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2217 u108 108),Z5540,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2857,(R Z6670 u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u10 Z678 10),Z4140,(R Z7621 u85 85),(R u10 Z678 10)⟩,⟨Z1500,(R Z5111 u56 56),Z1500,Z1500⟩,⟨Z2403,Z5737,Z2403,Z2403⟩,⟨(R (R Z3101 u108 108) u128 128),Z6850,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z896,Z4418,Z7788,Z896⟩,⟨(R u91 Z1596 91),Z5261,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2565 u34 34),Z6006,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3277,(R (R Z6995 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z139,Z3602,(R Z7151 u128 128),Z139⟩,⟨(R u24 Z1107 24),(R Z4907 u12 12),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z1998 101),Z5436,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2740 101),(R (R Z6493 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u10 Z478 10),Z3854,(R (R Z7525 u34 34) u98 98),(R u10 Z478 10)⟩,⟨(R u27 Z1364 27),(R (R (R Z5017 u12 12) u36 36) u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2285 37),Z5579,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2931 121),Z6734,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z717,Z4204,Z7697,Z717⟩,⟨Z1516,(R Z5138 u36 36),Z1516,Z1516⟩,⟨Z2430,(R Z5767 u36 36),Z2430,Z2430⟩,⟨(R u121 Z3144 121),(R Z6880 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z924,Z4520,(R Z7816 u128 128),Z924⟩,⟨Z1659,Z5321,Z1659,Z1659⟩,⟨Z2597,(R (R Z6064 u34 34) u98 98),Z2597,Z2597⟩,⟨Z3357,Z7013,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3443,Z7060,(R u1 Z18 1)⟩,⟨(R u91 Z980 91),(R Z4580 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1851,Z5361,Z1851,Z1851⟩,⟨Z2651,Z6134,Z2651,Z2651⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3727,(R Z7328 u85 85),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u24 Z1152 24),(R Z4935 u12 12),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2086,(R Z5471 u36 36),Z2086,Z2086⟩,⟨(R Z2803 u102 102),(R (R Z6556 u34 34) u98 98),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3891,Z7564,(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1398 27),(R Z5056 u12 12),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,Z5636,Z2345,Z2345⟩,⟨(R u57 Z2953 57),Z6798,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4304,(R (R (R Z7747 u34 34) u98 98) u128 128),(R Z771 u80 80)⟩,⟨Z1540,(R Z5174 u56 56),Z1540,Z1540⟩,⟨(R u44 Z2452 44),(R Z5847 u56 56),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3201,Z6930,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3515,(R (R (R Z7097 u34 34) u85 85) u98 98),(R u65 Z34 65)⟩,⟨Z1031,Z4664,Z1031,Z1031⟩,⟨(R u101 Z1895 101),(R Z5380 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2685,Z6278,Z2685,Z2685⟩⟩,⟨⟨(R Z322 u8 8),Z3780,Z7364,(R Z322 u8 8)⟩,⟨(R u24 Z1206 24),(R (R Z4962 u12 12) u56 56),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z5511 u36 36),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2840,Z6594,Z2840,Z2840⟩⟩,⟨⟨Z665,(R Z4100 u12 12),(R Z7600 u85 85),Z665⟩,⟨Z1455,Z5090,Z1455,Z1455⟩,⟨(R Z2376 u102 102),(R (R Z5713 u36 36) u56 56),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6834,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z830,Z4360,Z7770,Z830⟩,⟨(R u27 Z1564 27),Z5193,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2537,Z5954,Z2537,Z2537⟩,⟨Z3257,(R Z6966 u85 85),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3570,(R (R Z7135 u34 34) u98 98),(R u1 Z99 1)⟩,⟨Z1095,(R Z4712 u56 56),Z1095,Z1095⟩,⟨(R u37 Z1971 37),Z5415,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 Z2703 37),(R (R (R Z6409 u34 34) u85 85) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3820,(R Z7397 u128 128),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1307,(R Z4994 u12 12),Z1307,Z1307⟩,⟨Z2222,(R Z5546 u36 36),Z2222,Z2222⟩,⟨Z2891,Z6694,Z2891,Z2891⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R Z4150 u36 36),(R (R Z7626 u85 85) u128 128),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1504,Z5116,Z1504,Z1504⟩,⟨Z2409,Z5746,Z2409,Z2409⟩,⟨(R u57 Z3106 57),(R Z6855 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z904,(R Z4430 u36 36),Z7794,Z904⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5270 u36 36),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2574,Z6022,Z2574,Z2574⟩,⟨(R Z3289 u56 56),(R (R Z6999 u34 34) u98 98),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3642,Z7164,(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 Z1111 24),(R (R Z4911 u12 12) u36 36),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5443,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2771,Z6518,Z2771,Z2771⟩⟩,⟨⟨(R (R u10 Z483 10) u12 12),Z3861,(R (R Z7529 u34 34) u98 98),(R (R u10 Z483 10) u12 12)⟩,⟨(R u91 Z1380 91),(R Z5022 u12 12),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2299,(R Z5588 u36 36),Z2299,Z2299⟩,⟨(R u121 Z2935 121),Z6740,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4220,Z7702,(R Z721 u80 80)⟩,⟨Z1521,Z5143,Z1521,Z1521⟩,⟨(R u44 Z2436 44),(R Z5772 u36 36),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3158,(R (R Z6891 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z929,Z4532,(R Z7836 u128 128),Z929⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5327,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2616,Z6071,Z2616,Z2616⟩,⟨Z3375,Z7024,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R Z7067 u128 128),(R u65 Z22 65)⟩,⟨(R u24 Z995 24),Z4600,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1866 u98 98) u108 108),Z5365,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6140,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨Z247,Z3743,Z7347,Z247⟩,⟨Z1160,(R Z4941 u12 12),Z1160,Z1160⟩,⟨(R u121 Z2102 121),(R Z5490 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2817,(R (R Z6563 u34 34) u98 98),Z2817,Z2817⟩⟩,⟨⟨Z621,(R Z4056 u12 12),(R Z7585 u85 85),Z621⟩,⟨(R u91 Z1421 91),Z5073,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2352,Z5656,Z2352,Z2352⟩,⟨(R u121 Z2975 121),(R Z6805 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4320,(R (R Z7757 u34 34) u98 98),(R Z775 u80 80)⟩,⟨Z1544,Z5178,Z1544,Z1544⟩,⟨Z2463,Z5851,Z2463,Z2463⟩,⟨(R Z3205 u128 128),Z6950,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3524,(R Z7102 u85 85),(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),Z4672,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1899 101),Z5398,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2689,(R Z6350 u85 85),Z2689,Z2689⟩⟩,⟨⟨(R u72 Z331 72),Z3787,(R Z7369 u128 128),(R u72 Z331 72)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R Z4967 u12 12),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u44 Z2172 44),Z5521,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2845,Z6608,Z2845,Z2845⟩⟩,⟨⟨Z670,(R Z4112 u12 12),(R Z7606 u85 85),Z670⟩,⟨Z1476,Z5096,Z1476,Z1476⟩,⟨(R Z2381 u102 102),Z5718,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6840 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u1 Z849 1),Z4376,Z7774,(R u1 Z849 1)⟩,⟨(R u27 Z1572 27),Z5208,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2548,(R Z5978 u85 85),Z2548,Z2548⟩,⟨(R Z3262 u128 128),(R (R Z6970 u85 85) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3577,Z7141,(R u65 Z116 65)⟩,⟨(R u24 Z1099 24),Z4722,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1983,(R Z5421 u36 36),Z1983,Z1983⟩,⟨(R u37 Z2714 37),(R Z6416 u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3824,(R Z7495 u85 85),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1344,(R Z5000 u12 12),Z1344,Z1344⟩,⟨(R u44 Z2235 44),(R Z5550 u36 36),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z6706 u128 128),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u16 Z687 16),Z4168,(R (R Z7688 u34 34) u98 98),(R u16 Z687 16)⟩,⟨Z1508,(R Z5123 u56 56),Z1508,Z1508⟩,⟨Z2416,Z5750,Z2416,Z2416⟩,⟨(R u57 Z3117 57),(R Z6862 u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z910,Z4464,Z7804,Z910⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5292,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2585,Z6040,Z2585,Z2585⟩,⟨Z3321,Z7004,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3661,Z7168,(R u72 Z174 72)⟩,⟨Z1139,(R (R Z4917 u12 12) u56 56),Z1139,Z1139⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5452,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6536 u34 34) u98 98),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3868,Z7534,(R u27 Z531 27)⟩,⟨(R u91 Z1384 91),(R Z5033 u12 12),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2311 101),Z5601,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2940 121),Z6765,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4256,(R (R Z7733 u34 34) u98 98),(R u16 Z728 16)⟩,⟨Z1528,Z5147,Z1528,Z1528⟩,⟨(R u44 Z2440 44),(R Z5776 u36 36),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3173,Z6896,Z3173,Z3173⟩⟩,⟨⟨Z933,Z4542,(R Z7841 u128 128),Z933⟩,⟨(R Z1786 u36 36),Z5335,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2626,Z6088,Z2626,Z2626⟩,⟨Z3382,Z7028,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40440 ok40440)
