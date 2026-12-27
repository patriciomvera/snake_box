import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s19510 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6420241649148895789096) (lf 57349) (lf 57349)) (node (lf 16711622809) (lf 8781541976481743814682) (lf 16711622809) (lf 16711622809)) (lf 132506789404873) (lf 3440955)) (node (node (lf 1216014783430770694) (lf 806229004821676040) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 8486466157489704943750) (lf 990900775847329862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9372026984762366017742) (lf 3187075)) (node (node (lf 10671562897) (lf 130849266237491) (lf 10671562897) (lf 10671562897)) (lf 134155184283858) (lf 8389615675) (lf 131954482855966)) (node (node (lf 59926672416781) (lf 1071931485487497224) (lf 59926672416781) (lf 59926672416781)) (lf 123710025162911) (lf 141304224686305) (lf 1117015865977405536))) (node (node (node (lf 1597579) (lf 9150449844055423057960) (lf 1597579) (lf 1597579)) (node (lf 1564735) (lf 108857020432432) (lf 1564735) (lf 1564735)) (lf 7449976939) (lf 3227975)) (node (node (lf 1237015) (lf 135799081664524) (lf 1237015) (lf 1237015)) (node (lf 1695939) (lf 999920069864292432) (lf 1695939) (lf 1695939)) (lf 2056437) (lf 9664815132)) (node (node (lf 319523) (lf 135805524607056) (lf 319523) (lf 319523)) (lf 8120967255) (lf 141304224768221) (lf 131954482987054)) (node (node (lf 15973466287) (lf 76971183046668) (lf 15973466287) (lf 15973466287)) (lf 8657838173) (lf 3547567) (lf 1135043458626453624))) (node (node (node (lf 13355786375) (lf 9372080991117006307372) (lf 13355786375) (lf 13355786375)) (node (lf 17114325179) (lf 1044957166320730160) (lf 17114325179) (lf 17114325179)) (lf 1639370194860933164) (lf 3162463)) (node (node (lf 10268893321) (lf 1062934182441615386) (lf 10268893321) (lf 10268893321)) (node (lf 7449747535) (lf 8707908158857985982556) (lf 7449747535) (lf 7449747535)) (lf 8121131061) (lf 16107307147)) (node (node (lf 11745435815) (lf 8559919828922833928200) (lf 11745435815) (lf 11745435815)) (lf 16846151899) (lf 141304358985967) (lf 1035935129564659776)) (node (node (lf 1466515) (lf 8117459182130410602508) (lf 1466515) (lf 1466515)) (lf 13134604257418583777378) (lf 3293455) (lf 131954281414720))) (node (node (node (lf 1155211) (lf 1117024661869101120) (lf 1155211) (lf 1155211)) (node (lf 1728707) (lf 120952453726276) (lf 1728707) (lf 1728707)) (lf 9298240007368015970476) (lf 3342701)) (node (node (lf 8043618172539877081226) (lf 130849266098224) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 22549364817) (lf 974935) (lf 105562444922908)) (node (node (lf 128105521160329) (lf 999873890375565320) (lf 128105521160329) (lf 128105521160329)) (lf 12839492374438441861148) (lf 70927023808577) (lf 136352864755832)) (node (node (lf 9076653869361316282518) (lf 9445723834631716569100) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 128108608413863) (lf 3326251) (lf 1135043455203901560)))) (node (node (node (node (lf 155655) (lf 837761893560385576) (lf 155655) (lf 155655)) (node (lf 8254873627) (lf 1071941381092147226) (lf 8254873627) (lf 8254873627)) (lf 132506789388489) (lf 3408193)) (node (node (lf 10109185075051814371347) (lf 98415418048520) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 127556839325832) (lf 1071965570347958342) (lf 127556839325832) (lf 127556839325832)) (lf 9372026984762097385646) (lf 3416479)) (node (node (lf 15100797073) (lf 135802974240838) (lf 15100797073) (lf 15100797073)) (lf 122609976631495) (lf 16980599019) (lf 878307491728326696)) (node (node (lf 1433647) (lf 8707863076682223829000) (lf 1433647) (lf 1433647)) (lf 9371954918371161194702) (lf 141303956119745) (lf 1144037463741677664))) (node (node (node (lf 873787397950750854) (lf 1080987067146305576) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 8523358271) (lf 1153030364848504880) (lf 8523358271) (lf 8523358271)) (lf 7449960547) (lf 3195211)) (node (node (lf 10671562903) (lf 98415686582284) (lf 10671562903) (lf 10671562903)) (node (lf 1794243) (lf 1153042459476590672) (lf 1794243) (lf 1794243)) (lf 2023651) (lf 94567664803884)) (node (node (lf 15235080355) (lf 140746078945331) (lf 15235080355) (lf 15235080355)) (lf 6510256153) (lf 141304224719069) (lf 13423370292)) (node (node (lf 35737416622121) (lf 1062926485121531916) (lf 35737416622121) (lf 35737416622121)) (lf 15101321437) (lf 3227913) (lf 1144052856904466556))) (node (node (node (lf 1188963496369373188) (lf 1144024268192858158) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1581121) (lf 1062977062656868400) (lf 1581121) (lf 1581121)) (lf 139104396091621) (lf 3391845)) (node (node (lf 12416393353) (lf 5369126960) (lf 12416393353) (lf 12416393353)) (node (lf 647239) (lf 8781713150650979549278) (lf 647239) (lf 647239)) (lf 7852564565) (lf 139651064135806)) (node (node (lf 15503515783) (lf 693629113969360904) (lf 15503515783) (lf 15503515783)) (lf 9224371956933029675162) (lf 141304358756543) (lf 1116999922857476160)) (node (node (lf 1515699) (lf 8781541968785162420236) (lf 1515699) (lf 1515699)) (lf 15906676963) (lf 3424537) (lf 123158725263456))) (node (node (node (lf 147337511018500) (lf 1144031966519083094) (lf 147337511018500) (lf 147337511018500)) (node (lf 1459221259480481796) (lf 130849266335812) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 69826438291503) (lf 3309935)) (node (node (lf 2080595991) (lf 140746079264816) (lf 2080595991) (lf 2080595991)) (lf 14295916691) (lf 2023639) (lf 123154631229468)) (node (node (lf 7181033517) (lf 1152996279987863560) (lf 7181033517) (lf 7181033517)) (lf 1135030266232520908) (lf 70926889394241) (lf 139651400097918)) (node (node (lf 3825639449) (lf 9445795892225754628108) (lf 3825639449) (lf 3825639449)) (lf 9076870068535266394278) (lf 3309873) (lf 1144024266716463128)))) (node (node (node (node (lf 548899) (lf 1144006672784982056) (lf 548899) (lf 548899)) (node (lf 1126004372998078618) (lf 108856349327408) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 136905372803273) (lf 3178821)) (node (node (lf 10403111059) (lf 74774777298952) (lf 10403111059) (lf 10403111059)) (node (lf 876623) (lf 8781641079862801956934) (lf 876623) (lf 876623)) (lf 141303419363561) (lf 3408255)) (node (node (lf 15101075609) (lf 120958292295760) (lf 15101075609) (lf 15101075609)) (lf 1108007568553951430) (lf 9372081034554964132026) (lf 1116999921246863400)) (node (node (lf 7449485359) (lf 8781713103371979554824) (lf 7449485359) (lf 7449485359)) (lf 1843297) (lf 9482770506747171569856) (lf 1117019164512288870))) (node (node (node (lf 1105927) (lf 9372062974519473537064) (lf 1105927) (lf 1105927)) (node (lf 8523341871) (lf 129749620490288) (lf 8523341871) (lf 8523341871)) (lf 15906726115) (lf 3178833)) (node (node (lf 14429708439) (lf 1062947927746248716) (lf 14429708439) (lf 14429708439)) (node (lf 1925259) (lf 1153043558988234832) (lf 1925259) (lf 1925259)) (lf 2056403) (lf 107214867136570)) (node (node (lf 11544101026) (lf 1062977067421630568) (lf 11544101026) (lf 11544101026)) (lf 6376104027) (lf 17249050845) (lf 878307492936286266)) (node (node (lf 1369129474381430828) (lf 76971183210508) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 6913040483) (lf 3195149) (lf 131952670801960))) (node (node (node (lf 92919001325703) (lf 1117024660661141550) (lf 92919001325703) (lf 92919001325703)) (node (lf 11806492703664705568816) (lf 1153052355081388080) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 139104396091565) (lf 3424615)) (node (node (lf 50031738724379) (lf 120958292295728) (lf 50031738724379) (lf 50031738724379)) (lf 14966972615) (lf 16712114405) (lf 109964250251288)) (node (node (lf 57727649128457) (lf 8559982879317617229832) (lf 57727649128457) (lf 57727649128457)) (lf 68725718605909) (lf 9445881521099733975230) (lf 1144021520621748288)) (node (node (lf 2023609) (lf 1044912086343876620) (lf 2023609) (lf 2023609)) (lf 1099008067021611234) (lf 3375389) (lf 136352864796792))) (node (node (node (lf 112159850864778) (lf 136355549610104) (lf 112159850864778) (lf 112159850864778)) (node (lf 12027664488512300269574) (lf 1071977664975962180) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13503584176538181550126) (lf 3391859)) (node (node (lf 6375858207) (lf 108859637678148) (lf 6375858207) (lf 6375858207)) (lf 1744981) (lf 141303956185273) (lf 864777999202385950)) (node (node (lf 1342130966160048162) (lf 1062924286098440200) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 69825498701915) (lf 141304359002337) (lf 1117009268907638868)) (node (node (lf 8120705081) (lf 84667764441114) (lf 8120705081) (lf 8120705081)) (lf 66527500755045) (lf 3473717) (lf 864783491727163420)))) (node (node (node (node (lf 1335431) (lf 9297996775047603634216) (lf 1335431) (lf 1335431)) (node (lf 16913006778) (lf 127550328700976) (lf 16913006778) (lf 16913006778)) (lf 9150666052579048063144) (lf 3293509)) (node (node (lf 14228324498) (lf 1071931485487259656) (lf 14228324498) (lf 14228324498)) (node (lf 1679555) (lf 9445732873716808532038) (lf 1679555) (lf 1679555)) (lf 140753663541480) (lf 86870747275294)) (node (node (lf 123158188507288) (lf 122053777408080) (lf 123158188507288) (lf 123158188507288)) (lf 9076798001593970114710) (lf 68727329366109) (lf 109964250431534)) (node (node (lf 7449600047) (lf 693631312992616460) (lf 7449600047) (lf 7449600047)) (lf 6510338129) (lf 3162371) (lf 138554572365948))) (node (node (node (lf 319495) (lf 963880282963492908) (lf 319495) (lf 319495)) (node (lf 12953575583) (lf 1044956066809086000) (lf 12953575583) (lf 12953575583)) (lf 1941613) (lf 3342673)) (node (node (lf 1677910025) (lf 98416625844250) (lf 1677910025) (lf 1677910025)) (node (lf 15906480269) (lf 1153052355081388112) (lf 15906480269) (lf 15906480269)) (lf 1728691) (lf 13423370384)) (node (node (lf 15302230184) (lf 630578719186059272) (lf 15302230184) (lf 15302230184)) (lf 14832853203) (lf 2089087) (lf 109964250579008)) (node (node (lf 417827) (lf 1062926485121695756) (lf 417827) (lf 417827)) (lf 1876069) (lf 3326221) (lf 131953073455150))) (node (node (node (lf 756688309946753158) (lf 1117002671636545600) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2105537) (lf 1044943972181000260) (lf 2105537) (lf 2105537)) (lf 130307497500845) (lf 3195245)) (node (node (lf 837756402512576650) (lf 122053777408048) (lf 837756402512576650) (lf 837756402512576650)) (lf 184724396580942) (lf 16443547861) (lf 1116999920173121560)) (node (node (lf 15637749927) (lf 74771354484744) (lf 15637749927) (lf 15637749927)) (lf 68725987057693) (lf 70927023841401) (lf 125357748936804)) (node (node (lf 1564839) (lf 8191345237617185357836) (lf 1564839) (lf 1564839)) (lf 108203214755541699262988326) (lf 3457321) (lf 1117015862554853472))) (node (node (node (lf 148437157003270) (lf 1117024664285020260) (lf 148437157003270) (lf 148437157003270)) (node (lf 8486466157489772093634) (lf 1071984262045827140) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 140203907735759) (lf 3408249)) (node (node (lf 14966579355) (lf 7986610244) (lf 14966579355) (lf 14966579355)) (lf 7852433477) (lf 1121531563521933496) (lf 954849991749959710)) (node (node (lf 1417261) (lf 990866690986868744) (lf 1417261) (lf 1417261)) (lf 105785658228184424664186958) (lf 141304358904001) (lf 1035951072684589152)) (node (node (lf 12953526441) (lf 84667764604954) (lf 12953526441) (lf 12953526441)) (lf 132506789404901) (lf 3424567) (lf 131956428505116))))) (node (node (node (node (node (lf 155653) (lf 8412499016312405999656) (lf 155653) (lf 155653)) (node (lf 1116998273120665752) (lf 990876586591518746) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 132506789404841) (lf 3506491)) (node (node (lf 9731940489) (lf 1112473779482869768) (lf 9731940489) (lf 9731940489)) (node (lf 128106595147913) (lf 999907975236288582) (lf 128106595147913) (lf 128106595147913)) (lf 9372026984762366017710) (lf 3219847)) (node (node (lf 12953313433) (lf 130853897093188) (lf 12953313433) (lf 12953313433)) (lf 1761367) (lf 8523833435) (lf 1116979578335592478)) (node (node (lf 1417357) (lf 1152996279988125704) (lf 1417357) (lf 1417357)) (lf 140202833862863) (lf 141304224686273) (lf 1135030260728823904))) (node (node (node (lf 1335443) (lf 9298023796645367906344) (lf 1335443) (lf 1335443)) (node (lf 4362592315) (lf 990900775847247920) (lf 4362592315) (lf 4362592315)) (lf 7315742819) (lf 3293511)) (node (node (lf 2080579607) (lf 98415686483980) (lf 2080579607) (lf 2080579607)) (node (lf 1794255) (lf 1044956066809086032) (lf 1794255) (lf 1794255)) (lf 2007267) (lf 13087408156)) (node (node (lf 811043) (lf 130849266335795) (lf 811043) (lf 811043)) (lf 6510272537) (lf 139105067180253) (lf 1116999921649516590)) (node (node (lf 130854635823270) (lf 990868890009862156) (lf 130854635823270) (lf 130854635823270)) (lf 70925010313297) (lf 3383707) (lf 1144050654123114616))) (node (node (node (lf 13355901063) (lf 109962840145966) (lf 13355901063) (lf 13355901063)) (node (lf 12819226783) (lf 1062971565098647600) (lf 12819226783) (lf 12819226783)) (lf 1639378441399517228) (lf 3318163)) (node (node (lf 10268893321) (lf 12013043760) (lf 10268893321) (lf 10268893321)) (node (lf 663631) (lf 8781713149551467921500) (lf 663631) (lf 663631)) (lf 8389566565) (lf 16107724944)) (node (node (lf 15503532199) (lf 8707493781512778776584) (lf 15503532199) (lf 15503532199)) (lf 14967070875) (lf 141304358985951) (lf 131954281373760)) (node (node (lf 169328549208114) (lf 8191246158425383026700) (lf 169328549208114) (lf 169328549208114)) (lf 13134604255219359170628) (lf 3326223) (lf 1116998270368809024))) (node (node (node (lf 1269899) (lf 1144030867007455316) (lf 1269899) (lf 1269899)) (node (lf 1859779) (lf 122052099571780) (lf 1859779) (lf 1859779)) (lf 9298226494919463764140) (lf 3162479)) (node (node (lf 51129237069837) (lf 130853897093168) (lf 51129237069837) (lf 51129237069837)) (lf 5839167571) (lf 2040055) (lf 107215269134364)) (node (node (lf 1044936279962468488) (lf 1044909887320358920) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 139103322218709) (lf 70927023611969) (lf 136352865214584)) (node (node (lf 1515577) (lf 8707863078881247084556) (lf 1515577) (lf 1515577)) (lf 131407143526599) (lf 3178801) (lf 1144050654458658936)))) (node (node (node (node (lf 286727) (lf 864783491727261736) (lf 286727) (lf 286727)) (node (lf 11585104751532957909018) (lf 1153006175592775706) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 132506789388457) (lf 3440961)) (node (node (lf 1237139) (lf 891811141637423112) (lf 1237139) (lf 1237139)) (node (lf 127556839325832) (lf 1153030364848586822) (lf 127556839325832) (lf 127556839325832)) (lf 9372022478413690945710) (lf 3539325)) (node (node (lf 15101075615) (lf 1112510067527876678) (lf 15101075615) (lf 15101075615)) (lf 122609976631447) (lf 17114816747) (lf 109964250382376)) (node (node (lf 401455) (lf 8781650052977196253192) (lf 401455) (lf 401455)) (lf 8265145767599913156766) (lf 141303419248833) (lf 131956697751652))) (node (node (node (lf 872488965) (lf 1080989266169593896) (lf 872488965) (lf 872488965)) (node (lf 4228341791) (lf 120952453726256) (lf 4228341791) (lf 4228341791)) (lf 8255299691) (lf 3244363)) (node (node (lf 14429659287) (lf 135799081926668) (lf 14429659287) (lf 14429659287)) (node (lf 1925315) (lf 1044957166320730192) (lf 1925315) (lf 1925315)) (lf 2023635) (lf 95667176431662)) (node (node (lf 11611218083) (lf 140749501890640) (lf 11611218083) (lf 11611218083)) (lf 8120868889) (lf 17249050869) (lf 16107724852)) (node (node (lf 35737416605737) (lf 1071933684510490636) (lf 35737416605737) (lf 35737416605737)) (lf 17248821471) (lf 3293449) (lf 95667175669788))) (node (node (node (lf 1188972292462395396) (lf 1080980470479093806) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1441187619047669808) (lf 1153049056546455600) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 132507057823949) (lf 3457381)) (node (node (lf 12416393353) (lf 12013142064) (lf 12416393353) (lf 12416393353)) (node (lf 7449862223) (lf 9445795937305731367006) (lf 7449862223) (lf 7449862223)) (lf 7852564533) (lf 83572212072472)) (node (node (lf 1384489) (lf 693629114774667272) (lf 1384489) (lf 1384489)) (lf 1810525) (lf 140204578824415) (lf 1135012668542779456)) (node (node (lf 1564857) (lf 9445624755439914237964) (lf 1564857) (lf 1564857)) (lf 134706081112293) (lf 3162395) (lf 125357748519012))) (node (node (node (lf 147337511141389) (lf 131956429357152) (lf 147337511141389) (lf 147337511141389)) (node (lf 11953940565910645915652) (lf 140746078945348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13503584176538450182222) (lf 3342703)) (node (node (lf 4228112411) (lf 140754065293360) (lf 4228112411) (lf 4228112411)) (lf 14698602707) (lf 2039929) (lf 123158389325852)) (node (node (lf 7181131821) (lf 891787497708224520) (lf 7181131821) (lf 7181131821)) (lf 1135028616763703500) (lf 70926620958785) (lf 963886881576763476)) (node (node (lf 8120639541) (lf 9445804899425009385484) (lf 8120639541) (lf 8120639541)) (lf 9076843046387410583718) (lf 3375413) (lf 1080987066072563736)))) (node (node (node (node (lf 9518817198302440767492) (lf 7084387486198430908456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 16980123821) (lf 5369266224) (lf 16980123821) (lf 16980123821)) (lf 136905372803241) (lf 3195205)) (node (node (lf 14161207443) (lf 1044933528968298504) (lf 14161207443) (lf 14161207443)) (node (lf 876635) (lf 9445723866517553774662) (lf 876635) (lf 876635)) (lf 141303419347177) (lf 3539327)) (node (node (lf 15101075601) (lf 120954265763920) (lf 15101075601) (lf 15101075601)) (lf 1108007568553951382) (lf 2072701) (lf 1135014319756378152)) (node (node (lf 516143) (lf 9445795890026731372552) (lf 516143) (lf 516143)) (lf 6510338141) (lf 9482770506746634698944) (lf 1135033563021803622))) (node (node (node (lf 73735) (lf 9150449846254446313516) (lf 73735) (lf 73735)) (node (lf 8523341855) (lf 130849266335792) (lf 8523341855) (lf 8523341855)) (lf 16846266603) (lf 3211601)) (node (node (lf 14429642887) (lf 1071933684510515212) (lf 14429642887) (lf 14429642887)) (node (lf 8634058124478226382986) (lf 1153049056546455632) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2056371) (lf 105562781081664)) (node (node (lf 125355869667490) (lf 1112518865902731368) (lf 125355869667490) (lf 125355869667490)) (lf 6241869851) (lf 139104664527069) (lf 109964250529850)) (node (node (lf 1466419) (lf 990868890010025996) (lf 1466419) (lf 1466419)) (lf 15504023779) (lf 3244301) (lf 109962706681900))) (node (node (node (lf 92919001391241) (lf 139651399532596) (lf 92919001391241) (lf 92919001391241)) (node (lf 1581247) (lf 108857020432452) (lf 1581247) (lf 1581247)) (lf 132507057627309) (lf 3457383)) (node (node (lf 50031738740763) (lf 120954265763888) (lf 50031738740763) (lf 50031738740763)) (lf 16040714439) (lf 16712114389) (lf 954870333587488792)) (node (node (lf 10920940896786848227366) (lf 8707556831907562078216) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 51133398294557) (lf 9445881518900173848766) (lf 116561655914580)) (node (node (lf 1564851) (lf 1062926485121794060) (lf 1564851) (lf 1564851)) (lf 1892455) (lf 3440927) (lf 138551888052348))) (node (node (node (lf 918828891648401546) (lf 1144050658216755320) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12027736546106338197510) (lf 1062971565098647620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140203907735787) (lf 3473779)) (node (node (lf 10551960982613777399830) (lf 135802974158916) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 5704933445) (lf 1153058410315284712) (lf 878307491057238046)) (node (node (lf 1342130966965370924) (lf 1071931485487398920) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 69825498701911) (lf 141304359002305) (lf 131955758227542)) (node (node (lf 3825541145) (lf 1062934181702926362) (lf 3825541145) (lf 3825541145)) (lf 57731273498665) (lf 3522869) (lf 1116985074618007580)))) (node (node (node (node (lf 1597575) (lf 9371783751342576058408) (lf 1597575) (lf 1597575)) (node (lf 138551351525548) (lf 129749620391984) (lf 138551351525548) (lf 138551351525548)) (lf 8855486620552901755048) (lf 3342661)) (node (node (lf 14228324498) (lf 1071955126732570632) (lf 14228324498) (lf 14228324498)) (node (lf 1794253) (lf 9445777909713082318918) (lf 1794253) (lf 1794253)) (lf 140753663525096) (lf 102263910064186)) (node (node (lf 123158188507280) (lf 127555362160720) (lf 123158188507280) (lf 123158188507280)) (lf 6510272597) (lf 114852675792889672658419804) (lf 1008913530592428078)) (node (node (lf 12752117926) (lf 693631313797922828) (lf 12752117926) (lf 12752117926)) (lf 8657838175) (lf 3252619) (lf 138554572824700))) (node (node (node (lf 581639) (lf 1117024660526923820) (lf 581639) (lf 581639)) (node (lf 17114341567) (lf 1062970465587003440) (lf 17114341567) (lf 17114341567)) (lf 68726792478821) (lf 3195229)) (node (node (lf 3825410057) (lf 84667764465690) (lf 3825410057) (lf 3825410057)) (node (lf 1695823) (lf 8707863122861712195676) (lf 1695823) (lf 1695823)) (lf 9224480056518695862450) (lf 123154967126112)) (node (node (lf 3154452519) (lf 630578719991365640) (lf 3154452519) (lf 3154452519)) (lf 16846135515) (lf 70927023726687) (lf 963877535526600768)) (node (node (lf 417811) (lf 1071933684510654476) (lf 417811) (lf 417811)) (lf 59930162520133) (lf 3162383) (lf 13422952500))) (node (node (node (lf 900803498022609030) (lf 1135017070146060352) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 565315) (lf 1062958370958917700) (lf 565315) (lf 565315)) (lf 9298240007368016167116) (lf 3244397)) (node (node (lf 981871590588432522) (lf 135804584968240) (lf 981871590588432522) (lf 981871590588432522)) (lf 22549241934) (lf 991351) (lf 86870746972188)) (node (node (lf 12416524425) (lf 891787497708060680) (lf 12416524425) (lf 12416524425)) (lf 68725718556701) (lf 70927023841377) (lf 126457260564582)) (node (node (lf 2023615) (lf 8560280119092047478796) (lf 2023615) (lf 2023615)) (lf 108203214782563847118569510) (lf 3162411) (lf 131956831551590))) (node (node (node (lf 148439304486918) (lf 1117024664419237990) (lf 148439304486918) (lf 148439304486918)) (node (lf 7896134315035445444742) (lf 1071986461069115460) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 140203907735727) (lf 3424633)) (node (node (lf 14966579351) (lf 16576544836) (lf 14966579351) (lf 14966579351)) (lf 64327672045637) (lf 1153058410315186360) (lf 963857191004717086)) (node (node (lf 3288702989) (lf 999873890375827464) (lf 3288702989) (lf 3288702989)) (lf 105785658228184424664121374) (lf 141304224751857) (lf 131956428857440)) (node (node (lf 16711688377) (lf 1062934181703090202) (lf 16711688377) (lf 16711688377)) (lf 136904835916005) (lf 3473719) (lf 136355548954652))))) (node (node (node (node (node (lf 286725) (lf 8486285992607378423848) (lf 286725) (lf 286725)) (node (lf 1531963) (lf 999883785980477466) (lf 1531963) (lf 1531963)) (lf 136904835915977) (lf 3350935)) (node (node (lf 9731932296) (lf 98415417884680) (lf 9731932296) (lf 9731932296)) (node (lf 15570903238) (lf 1044943972181082182) (lf 15570903238) (lf 15570903238)) (lf 8855513644349823500462) (lf 3375485)) (node (node (lf 15100797081) (lf 140749501890628) (lf 15100797081) (lf 15100797081)) (lf 6376054855) (lf 8523833403) (lf 1116999920575774750)) (node (node (lf 1941677) (lf 8707854069482969071624) (lf 1941677) (lf 1941677)) (lf 140202833862815) (lf 141303956250849) (lf 1135030264486920288))) (node (node (node (lf 1597587) (lf 9371810772940340330536) (lf 1597587) (lf 1597587)) (node (lf 4362592303) (lf 999907975236206640) (lf 4362592303) (lf 4362592303)) (lf 8255283307) (lf 3342663)) (node (node (lf 5838675991) (lf 891811141905858572) (lf 5838675991) (lf 5838675991)) (node (lf 1925327) (lf 1062970465587003472) (lf 1925327) (lf 1925327)) (lf 2007219) (lf 86871083409438)) (node (node (lf 1368227) (lf 130853897093200) (lf 1368227) (lf 1368227)) (lf 8120885273) (lf 16980599021) (lf 1135014320159031342)) (node (node (lf 26941189365801) (lf 999876089398820876) (lf 26941189365801) (lf 26941189365801)) (lf 8657838161) (lf 3178761) (lf 1144050657881211000))) (node (node (node (lf 13356032135) (lf 131954818531374) (lf 13356032135) (lf 13356032135)) (node (lf 17114325167) (lf 1071978764487606320) (lf 17114325167) (lf 17114325167)) (lf 13429788191944845590572) (lf 3342687)) (node (node (lf 1253513) (lf 16576446512) (lf 1253513) (lf 1253513)) (node (lf 6375989319) (lf 9445804943405474496604) (lf 6375989319) (lf 6375989319)) (lf 8389566549) (lf 136352529252472)) (node (node (lf 15503515811) (lf 8781280757807751200776) (lf 15503515811) (lf 15503515811)) (lf 14698569883) (lf 141304358887647) (lf 131954483134528)) (node (node (lf 1387172460663054386) (lf 8560181039900245147660) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 130307766132963) (lf 3391763) (lf 1135012668878323776))) (node (node (node (lf 1155085) (lf 131955758268502) (lf 1155085) (lf 1155085)) (node (lf 1459221260487139394) (lf 127550328799300) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 9298240007367613317292) (lf 3211631)) (node (node (lf 156136825397274) (lf 140746078707760) (lf 156136825397274) (lf 156136825397274)) (lf 6107619411) (lf 2089207) (lf 13422911516)) (node (node (lf 3154485283) (lf 1062924286098276360) (lf 3154485283) (lf 3154485283)) (lf 1008927827197329612) (lf 70926889590881) (lf 138551888470140)) (node (node (lf 4362543157) (lf 8781650055176219508748) (lf 4362543157) (lf 4362543157)) (lf 131407143297191) (lf 3211569) (lf 1144052853481914492)))) (node (node (node (node (lf 548871) (lf 1008898681950601256) (lf 548871) (lf 548871)) (node (lf 12819325083) (lf 8707854079378573721626) (lf 12819325083) (lf 12819325083)) (lf 136904835899593) (lf 3522881)) (node (node (lf 1269907) (lf 74772159815688) (lf 1269907) (lf 1269907)) (node (lf 15570903176) (lf 8560280150977884684358) (lf 15570903176) (lf 15570903176)) (lf 132507192107241) (lf 3359103)) (node (node (lf 12953264273) (lf 1112511167039520838) (lf 12953264273) (lf 12953264273)) (lf 118211661586583) (lf 17114816731) (lf 131954482937896)) (node (node (lf 7449485359) (lf 8707908112678497615880) (lf 7449485359) (lf 7449485359)) (lf 9371954918371161129118) (lf 9482770506747171700960) (lf 1135032463510175844))) (node (node (node (lf 4630585349) (lf 1080990365681238056) (lf 4630585349) (lf 4630585349)) (node (lf 8523341883) (lf 122052099571760) (lf 8523341883) (lf 8523341883)) (lf 909419) (lf 3260747)) (node (node (lf 10671546515) (lf 1044933529236733964) (lf 10671546515) (lf 10671546515)) (node (lf 1925339) (lf 1062971565098647632) (lf 1925339) (lf 1925339)) (lf 2023603) (lf 95667175841838)) (node (node (lf 15369314467) (lf 140746079264848) (lf 15369314467) (lf 15369314467)) (lf 8120967193) (lf 141304224653533) (lf 136352529055796)) (node (node (lf 11215908654132681343016) (lf 1152998479011119116) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 17248821469) (lf 3326217) (lf 9664102428))) (node (node (node (lf 1188972293469052934) (lf 1080987067548958766) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11806492703664705568816) (lf 1071986461069115440) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 132507057823917) (lf 3359079)) (node (node (lf 32437673631771) (lf 16576544816) (lf 32437673631771) (lf 32437673631771)) (node (lf 778319) (lf 9445795942803289505896) (lf 778319) (lf 778319)) (lf 7852433461) (lf 711652313336627224)) (node (node (lf 26940786663433) (lf 8117261021547782684680) (lf 26940786663433) (lf 26940786663433)) (lf 68725987057755) (lf 140203773386943) (lf 1135014321366990912)) (node (node (lf 1515687) (lf 990868890010124300) (lf 1515687) (lf 1515687)) (lf 15906709733) (lf 3195163) (lf 126457260146790))) (node (node (node (lf 1206988891270258692) (lf 1144037464077221984) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1630279) (lf 999920069864292420) (lf 1630279) (lf 1630279)) (lf 13503516619794991923246) (lf 3482023)) (node (node (lf 6375596059) (lf 108856349327411) (lf 6375596059) (lf 6375596059)) (lf 14430134419) (lf 8658034793) (lf 136352529055772)) (node (node (lf 7181131823) (lf 74772159954952) (lf 7181131823) (lf 7181131823)) (lf 1135030266232471756) (lf 141304359002361) (lf 1008922877850550356)) (node (node (lf 4362543145) (lf 84666959134746) (lf 4362543145) (lf 4362543145)) (lf 9076870067985174806694) (lf 3391797) (lf 92362466721820)))) (node (node (node (node (lf 1138823) (lf 8264979106917989695528) (lf 1138823) (lf 1138823)) (node (lf 12886425772) (lf 120952453627952) (lf 12886425772) (lf 12886425772)) (lf 132506789159081) (lf 3227973)) (node (node (lf 14295441555) (lf 1112516660436992008) (lf 14295441555) (lf 14295441555)) (node (lf 1486246157188972610) (lf 8560289158177139441734) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 132507124990184) (lf 9664815171)) (node (node (lf 105563720712336) (lf 122052099571763) (lf 105563720712336) (lf 105563720712336)) (lf 1108003719927611542) (lf 70926889607277) (lf 783720902490964012)) (node (node (lf 909359) (lf 9445804897225986129928) (lf 909359) (lf 909359)) (lf 53332690051153) (lf 9482770504547611443392) (lf 136355549110392))) (node (node (node (lf 4764803079) (lf 9298023798844391161900) (lf 4764803079) (lf 4764803079)) (node (lf 12953575611) (lf 140746078945328) (lf 12953575611) (lf 12953575611)) (lf 16040943843) (lf 3244369)) (node (node (lf 7895918115861830975622) (lf 1153019920293822476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 15906611405) (lf 1071986461069115472) (lf 15906611405) (lf 15906611405)) (lf 1859795) (lf 107215269789760)) (node (node (lf 15302197410) (lf 5682227753418909384712) (lf 15302197410) (lf 15302197410)) (lf 6376087579) (lf 16980549869) (lf 1008913531397734458)) (node (node (lf 434227) (lf 999876089398984716) (lf 434227) (lf 434227)) (lf 15504007331) (lf 3260685) (lf 131952939237420))) (node (node (node (lf 110511187435657) (lf 1144024268998164538) (lf 110511187435657) (lf 110511187435657)) (node (lf 17248559295) (lf 990900775847247940) (lf 17248559295) (lf 17248559295)) (lf 139104127590605) (lf 3539303)) (node (node (lf 10404368998033204142098) (lf 122052099334192) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16040845519) (lf 16980549861) (lf 1008913529116033048)) (node (node (lf 10920940896786378440712) (lf 8781343808202534502408) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 68725987057749) (lf 9408965512754617893054) (lf 117661167542358)) (node (node (lf 1466535) (lf 1071933684510752780) (lf 1466535) (lf 1466535)) (lf 61029942616135) (lf 3490079) (lf 139651399680126))) (node (node (node (lf 112161729912970) (lf 1117024664016584800) (lf 112161729912970) (lf 112161729912970)) (node (lf 127008023060679) (lf 1071978764487606340) (lf 127008023060679) (lf 127008023060679)) (lf 140203907735783) (lf 3252619)) (node (node (lf 10671579287) (lf 5369266227) (lf 10671579287) (lf 10671579287)) (lf 51132995625029) (lf 9445854497302812360888) (lf 109961767116830)) (node (node (lf 1342130966965354530) (lf 8560181037701221892104) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 69825498701855) (lf 141304358969585) (lf 1117010368419266646)) (node (node (lf 8120639529) (lf 1153006175592513562) (lf 8120639529) (lf 8120639529)) (lf 66527500754985) (lf 3359031) (lf 131953072652316)))) (node (node (node (node (lf 1204363) (lf 900825489865179176) (lf 1204363) (lf 1204363)) (node (lf 16912957612) (lf 130849266237488) (lf 16912957612) (lf 16912957612)) (lf 9150666052578913616040) (lf 3162439)) (node (node (lf 1736850) (lf 98415686320140) (lf 1736850) (lf 1736850)) (node (lf 1925325) (lf 9445795924111591833670) (lf 1925325) (lf 1925325)) (lf 111830139851395718072385586) (lf 83572548526104)) (node (node (lf 1008911880251703440) (lf 129754385449040) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 8120885333) (lf 14020102025499227619436) (lf 131953073414190)) (node (node (lf 130854635823270) (lf 76970377740300) (lf 130854635823270) (lf 130854635823270)) (lf 70925010329681) (lf 3318163) (lf 139654084452478))) (node (node (node (lf 10134560903) (lf 9298276000423524368428) (lf 10134560903) (lf 10134560903)) (node (lf 12819325103) (lf 1071977664975962160) (lf 12819325103) (lf 12819325103)) (lf 68726792429613) (lf 3277149)) (node (node (lf 1261038683667218440) (lf 98416626106394) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 5436465223) (lf 8781650099156684619868) (lf 5436465223) (lf 5436465223)) (lf 8389599349) (lf 123158389719136)) (node (node (lf 6912548903) (lf 8117197971152999383048) (lf 6912548903) (lf 6912548903)) (lf 14832853147) (lf 115457138711704186634747966) (lf 1008911878976176192)) (node (node (lf 1532083) (lf 1152998479011282956) (lf 1532083) (lf 1532083)) (lf 59930430971973) (lf 3211535) (lf 109963646206010))) (node (node (node (lf 900812294115631238) (lf 1144024269400817728) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 581699) (lf 1071965570347876420) (lf 581699) (lf 581699)) (lf 9298240007368016167084) (lf 3260781)) (node (node (lf 981886983952621706) (lf 127555362160688) (lf 981886983952621706) (lf 981886983952621706)) (lf 184724396580942) (lf 1040503) (lf 95666840125468)) (node (node (lf 15637881001) (lf 74772159791112) (lf 15637881001) (lf 15637881001)) (lf 12839492374438441861204) (lf 70927023841345) (lf 16107765827)) (node (node (lf 1368215) (lf 8707854071681992327180) (lf 1368215) (lf 1368215)) (lf 131407277777123) (lf 3195179) (lf 136355549151352))) (node (node (node (lf 148439304617990) (lf 12013461552) (lf 148439304617990) (lf 148439304617990)) (node (lf 8486430125394151096454) (lf 1153051255569743940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507191861423) (lf 3449251)) (node (node (lf 14966841503) (lf 122057803939908) (lf 14966841503) (lf 14966841503)) (lf 14832804051) (lf 2056315) (lf 1008893187278503966)) (node (node (lf 7315267629) (lf 1044909887320621064) (lf 7315267629) (lf 7315267629)) (lf 140202833862875) (lf 141304224751841) (lf 131956429316192)) (node (node (lf 12416524441) (lf 1071941381092048922) (lf 12416524441) (lf 12416524441)) (lf 128108608659625) (lf 3522871) (lf 138554572242972))))) (node (node (node (node (node (lf 548869) (lf 9150368779262130241576) (lf 548869) (lf 548869)) (node (lf 4228341787) (lf 1062934181703188506) (lf 4228341787) (lf 4228341787)) (lf 136905372803301) (lf 3375425)) (node (node (lf 1204243) (lf 135798813229064) (lf 1204243) (lf 1204243)) (node (lf 13490503816) (lf 1062958370958999622) (lf 13490503816) (lf 13490503816)) (lf 9372026984762365821102) (lf 3391869)) (node (node (lf 12953313425) (lf 108863664291910) (lf 12953313425) (lf 12953313425)) (lf 5839052823) (lf 17114833147) (lf 92363473453096)) (node (node (lf 15906218125) (lf 8781641045777941495816) (lf 15906218125) (lf 15906218125)) (lf 140202699579551) (lf 141303956250817) (lf 1144037459983581280))) (node (node (node (lf 1597603) (lf 131954818482216) (lf 1597603) (lf 1597603)) (node (lf 4362592287) (lf 1044943972181000240) (lf 4362592287) (lf 4362592287)) (lf 893035) (lf 3162443)) (node (node (lf 5838725143) (lf 1112497969007476748) (lf 5838725143) (lf 5838725143)) (node (lf 1695883) (lf 1071977664975962192) (lf 1695883) (lf 1695883)) (lf 2056439) (lf 107212988088350)) (node (node (lf 1859747) (lf 135805658841168) (lf 1859747) (lf 1859747)) (lf 8120967253) (lf 141304224719085) (lf 107215269134388)) (node (node (lf 35737416622125) (lf 1044912086343614476) (lf 35737416622125) (lf 35737416622125)) (lf 141302345490653) (lf 3211529) (lf 1144052853146370172))) (node (node (node (lf 1122313) (lf 1117002670428586030) (lf 1122313) (lf 1122313)) (node (lf 17114325151) (lf 1153043558988234800) (lf 17114325151) (lf 17114325151)) (lf 139104396091627) (lf 3514795)) (node (node (lf 1515673) (lf 108863664209968) (lf 1515673) (lf 1515673)) (node (lf 7449731143) (lf 8707908159957497610334) (lf 7449731143) (lf 7449731143)) (lf 8389566517) (lf 138551552508028)) (node (node (lf 15503581351) (lf 693629112627183624) (lf 15503581351) (lf 15503581351)) (lf 16846119067) (lf 141304358887615) (lf 1116998270033264704)) (node (node (lf 93696104730989123072213014) (lf 8707754992490189996044) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15638241507) (lf 3375385) (lf 1144019868133081152))) (node (node (node (lf 147336437276676) (lf 1117010368754810966) (lf 147336437276676) (lf 147336437276676)) (node (lf 1459212463387459588) (lf 129749620490308) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1957999) (lf 3285391)) (node (node (lf 1302559) (lf 140749501890608) (lf 1302559) (lf 1302559)) (lf 14430150867) (lf 2023655) (lf 13423370268)) (node (node (lf 3959808045) (lf 1071931485487235080) (lf 3959808045) (lf 3959808045)) (lf 1135030266232520916) (lf 70926889590849) (lf 139651399639166)) (node (node (lf 3825639465) (lf 9445777877827245113356) (lf 3825639465) (lf 3825639465)) (lf 9076870068535266394310) (lf 3244337) (lf 131954818351128)))) (node (node (node (node (lf 286739) (lf 1116985074618105896) (lf 286739) (lf 286739)) (node (lf 16845856923) (lf 8707908122574102265882) (lf 16845856923) (lf 16845856923)) (lf 136904835899561) (lf 3547567)) (node (node (lf 1728659) (lf 98415418146824) (lf 1728659) (lf 1728659)) (node (lf 745551) (lf 8707854103567829532742) (lf 745551) (lf 745551)) (lf 141303419363565) (lf 3383707)) (node (node (lf 15100747921) (lf 120952453726259) (lf 15100747921) (lf 15100747921)) (lf 122609976533143) (lf 17114816699) (lf 1116985074618228776)) (node (node (lf 3288719399) (lf 9445777875628221857800) (lf 3288719399) (lf 3288719399)) (lf 9371950412022486253726) (lf 9482770506747171700928) (lf 131956831969382))) (node (node (node (lf 4630618117) (lf 1117024660258488360) (lf 4630618117) (lf 4630618117)) (node (lf 4228243487) (lf 127550328799280) (lf 4228243487) (lf 4228243487)) (lf 16040960235) (lf 3342667)) (node (node (lf 14429642899) (lf 1112516660705427468) (lf 14429642899) (lf 14429642899)) (node (lf 1794187) (lf 1071978764487606352) (lf 1794187) (lf 1794187)) (lf 2056419) (lf 107214061830190)) (node (node (lf 15369347241) (lf 1112518865231642718) (lf 15369347241) (lf 15369347241)) (lf 1794139) (lf 17249050861) (lf 138551552344116)) (node (node (lf 1369121227842879528) (lf 891789696731480076) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 140752589668572) (lf 3178765) (lf 109962438246440))) (node (node (node (lf 1188972293469052932) (lf 1080990366083891246) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1441222253865320504) (lf 1153051255569743920) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 139104396091597) (lf 3408231)) (node (node (lf 50029859676187) (lf 120952453488688) (lf 50029859676187) (lf 50029859676187)) (node (lf 909391) (lf 9445804952201567518828) (lf 909391) (lf 909391)) (lf 16980582645) (lf 878307490654584856)) (node (node (lf 57727649128487) (lf 8191047997842755108872) (lf 57727649128487) (lf 57727649128487)) (lf 53332555816989) (lf 9445881521099734106302) (lf 1144019867797536832)) (node (node (lf 1515671) (lf 999876089399083020) (lf 1515671) (lf 1515671)) (lf 16443613413) (lf 3326235) (lf 16107765904))) (node (node (node (lf 94567664820362) (lf 131956832010342) (lf 94567664820362) (lf 94567664820362)) (node (lf 12027736550504854511682) (lf 1062970465587003460) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 13503584176538449985582) (lf 3359091)) (node (node (lf 6375596055) (lf 108863664209988) (lf 6375596055) (lf 6375596055)) (lf 14698569875) (lf 113643749955258445950943288) (lf 138551552344092)) (node (node (lf 1342104577880981538) (lf 999873890375729160) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 1826911) (lf 141304359002353) (lf 131955624009812)) (node (node (lf 4362543129) (lf 891797393312710682) (lf 4362543129) (lf 4362543129)) (lf 1908841) (lf 3424565) (lf 837761893560287260)))) (node (node (node (node (lf 1204359) (lf 9150422822457658785832) (lf 1204359) (lf 1204359)) (node (lf 138551351525548) (lf 122052099473456) (lf 138551351525548) (lf 138551351525548)) (lf 136904835670185) (lf 3260741)) (node (node (lf 1245330) (lf 1062947927477813256) (lf 1245330) (lf 1245330)) (node (lf 1695949) (lf 8707863110767084290118) (lf 1695949) (lf 1695949)) (lf 140753663541484) (lf 9328680988)) (node (node (lf 123155906756752) (lf 122057803939920) (lf 123155906756752) (lf 123155906756752)) (lf 1108007568553853078) (lf 70926889492573) (lf 878307492130979886)) (node (node (lf 7449468967) (lf 693631311650439180) (lf 7449468967) (lf 7449468967)) (lf 70925010329693) (lf 9482761497348356702400) (lf 136355549569144))) (node (node (node (lf 188423) (lf 9371810775139363586092) (lf 188423) (lf 188423)) (node (lf 12953575599) (lf 999920069864292400) (lf 12953575599) (lf 12953575599)) (lf 16846282987) (lf 3293521)) (node (node (lf 1253401) (lf 1153057303689166860) (lf 1253401) (lf 1253401)) (node (lf 14832738445) (lf 1153051255569743952) (lf 14832738445) (lf 14832738445)) (lf 1859763) (lf 13422952587)) (node (node (lf 15302230178) (lf 630578717843881992) (lf 15302230178) (lf 15302230178)) (lf 14967087323) (lf 16980484317) (lf 1116999922454822970)) (node (node (lf 483379) (lf 1044912086343778316) (lf 483379) (lf 483379)) (lf 8634112179769926238370) (lf 3293453) (lf 109962840899630))) (node (node (node (lf 110512261177481) (lf 1117024661466447930) (lf 110512261177481) (lf 110512261177481)) (node (lf 1581241) (lf 999907975236206660) (lf 1581241) (lf 1581241)) (lf 139104127590573) (lf 3178861)) (node (node (lf 10404369013426366930962) (lf 122057803939888) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 184724396580942) (lf 16980549845) (lf 131954482806808)) (node (node (lf 11342766217) (lf 9445426594857286320136) (lf 11342766217) (lf 11342766217)) (lf 53332555767837) (lf 2105473) (lf 123158725681248)) (node (node (lf 1466519) (lf 1152998479011381260) (lf 1466519) (lf 1466519)) (lf 108203214782563847118798886) (lf 3375401) (lf 131956428898400))) (node (node (node (lf 5301985311) (lf 1080990369707769956) (lf 5301985311) (lf 5301985311)) (node (lf 118210990497927) (lf 1062977062656868420) (lf 118210990497927) (lf 118210990497927)) (lf 132507192058031) (lf 3375481)) (node (node (lf 12819095707) (lf 12013142084) (lf 12819095707) (lf 12819095707)) (lf 6241820741) (lf 1153058410315284664) (lf 109964250300446)) (node (node (lf 1342130966965370914) (lf 9445624753240890982408) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 69825364418591) (lf 141304358904033) (lf 1026943873429831776)) (node (node (lf 8120639513) (lf 891797393312874522) (lf 8120639513) (lf 8120639513)) (lf 66527500738601) (lf 3408183) (lf 126450682724380)))) (node (node (node (node (lf 1335435) (lf 8265006128515753967656) (lf 1335435) (lf 1335435)) (node (lf 16913006764) (lf 140746078847024) (lf 16913006764) (lf 16913006764)) (lf 1925227) (lf 3211591)) (node (node (lf 1736856) (lf 76973800292364) (lf 1736856) (lf 1736856)) (node (lf 1679499) (lf 9445804931310846591046) (lf 1679499) (lf 1679499)) (lf 2023669) (lf 107212585435160)) (node (node (lf 123158188458128) (lf 129750358917200) (lf 123158188458128) (lf 123158188458128)) (lf 5839167513) (lf 14020102025499227619420) (lf 131953072824366)) (node (node (lf 15973343398) (lf 891789696731316236) (lf 15973343398) (lf 15973343398)) (lf 6510321745) (lf 3326211) (lf 1135043454868357240))) (node (node (node (lf 11208302727) (lf 9372062976718496792620) (lf 11208302727) (lf 11208302727)) (node (lf 12819325087) (lf 1153042459476590640) (lf 12819325087) (lf 12819325087)) (lf 1639378441399517284) (lf 3293533)) (node (node (lf 1253527) (lf 1062934181702950938) (lf 1253527) (lf 1253527)) (node (lf 6376005711) (lf 9445732885811436437596) (lf 6376005711) (lf 6376005711)) (lf 8121131109) (lf 126456924602470)) (node (node (lf 6912598055) (lf 8190984947447971807240) (lf 6912598055) (lf 6912598055)) (lf 14967070931) (lf 115457138711704186634616894) (lf 1008913531800387648)) (node (node (lf 1466531) (lf 891789697402585100) (lf 1466531) (lf 1466531)) (lf 64328745918533) (lf 3244303) (lf 109964048859200))) (node (node (node (lf 900812294652502150) (lf 1080987068756918336) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1630403) (lf 1153030364848504900) (lf 1630403) (lf 1630403)) (lf 8855504637150434525356) (lf 3309933)) (node (node (lf 981886983751221386) (lf 129754385449008) (lf 981886983751221386) (lf 981886983751221386)) (lf 184724396580942) (lf 974951) (lf 102263909990428)) (node (node (lf 15637749897) (lf 990866690986606600) (lf 15637749897) (lf 15637749897)) (lf 12839366271999406669852) (lf 70927023808609) (lf 16107765955)) (node (node (lf 2023591) (lf 8781641047976964751372) (lf 2023591) (lf 2023591)) (lf 131407277777095) (lf 3309867) (lf 139654084034686))) (node (node (node (lf 148439304618014) (lf 806221308240166920) (lf 148439304618014) (lf 148439304618014)) (node (lf 8486466154191170060422) (lf 1153052355081388100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140203773452463) (lf 3539321)) (node (node (lf 999903581552459926) (lf 129754385449028) (lf 999903581552459926) (lf 999903581552459926)) (lf 16443482325) (lf 8523849851) (lf 1008913529518686238)) (node (node (lf 7315234829) (lf 1062924286098538504) (lf 7315234829) (lf 7315234829)) (lf 140202833862871) (lf 141304224751809) (lf 1117015862219309152)) (node (node (lf 16711622825) (lf 891797393983979546) (lf 16711622825) (lf 16711622825)) (lf 136905372803303) (lf 3359035) (lf 1080987066475216926))))))
set_option maxRecDepth 524288 in
private def p19510 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c960308b2496f702dc04c4afd87562bf25bcc54d07192dde2a2848696eb098c25d4b738bb6195a5b8c0c500b516e630285b88c771a0c31d431589d20c521b0cb0d06c12dbe19b838c96db0cdc2a283a707192dae031808d16612d761d282e096b302341a180da967f16e4302863905c12cf60158068966b0a6c14b8b2d89d213941c443e983aa12dc1f44b158056012a57ec54507192bc60cd848a8f4f1e9c034463f8cbe18fa570c299053e2afe0e081bf00511e9e57084428f3f0e7c4ec47998056054458a45e98c8617a23cac7950f320e641cf8abe8f331e54554839315611e561cd83a507422a820b0c1610192017a3c1c13d15a1197e321865e8eff0a94156838a88e711e423982b28e9f02bc189474b89ca090459e455189ca15423a3c0c7012d1c0e07689a48dfb1e7c37e874b0ab21d3a37ec5610ace1e9a37dc7990f291be602485bb8b761a042d240d381a61e0c59a877e8deb073c0e580fe8de30ea41b446e980661b8603485b10d06169c02446df85861b7603486db8b72181431c82da8c5f18bc14a46cd84b600bc16c82670d97184c31946a5805e1a3e03485ff85b217462dc86050c7113de27184f6841706dc280822b019a082c072c5ff0d1e1744072441789c6105a2d4c6750b5113ee27181fb082213ea350c4430d3b16f432cc6830cb11a6e2718afc8d332cfc0e2469784022bf234ac41300ed1a360db80cd0415177e0db820a8b93181c0b6c68f0d19034e3c1874680ef138c0ff84f480730cd407680d4804300e42e48b5d165a0a9c157806313ea05b40768a47071a17cc03089ad053e0da401080cd019e1a6c29b8a4f02fe109c03485b70b72190c30285df0c5e05cc03b8294804323ac01c82af165a0a9c03189f502da03b4523838b053e17241b282e711ce0e341b4850709ae12ec2898b5d0be601844d682b10042007c03385b70c8614dc32f8a4f02fe109c22280d30772067c23f83b68b9300e403189f500c226b451f80e316d61ba20b6c0390dea05b2128cb6100d100e60b688e900c627d403089ad11ca00741288a3f0b920424087811301321a6436680390de1172607683a9148d09460b6806313ea01844d680e30212043c08986cb0dc21b6c05181ef044e0944305867d010a172402380bc82db05b43528b2d0d2a23a403089ad11ca0074082810b01321a74359803985e228d450f81ef058600bc01c82670b7a184e341861282db018c4fa80ed148e01844d68b59075228fc07186a081a71a5c36e86df00ee05b40b380d3052a2bc403546f5965a1bf437a8061010a23ac02a8a350d9a0e7c1968323065228fc38186fb0df2134c27b82fd09e6073c141831496d70e7c51a46f58dea2cb65968b5896d3172c2d74b6384b62c7e0178b6300cd105e20b8b1e96b32d643504b6785ce0c525acc06313ea01844d682af053e038c5ac8a3f0a6e0d945ae8a4f143e0bc40bf8b6584b601a45b1c26716c316e4302861a965b0074080c101012d00e603d807f007200dc5964b5d80c22d744d64b5f80ce2d760178a1e96b7188433a85be96b3018c4fa8061135a0abc14f836901c628fa5abc17f059200ec0358ae900f51836306860f0d1517be33e85ee96ab1a3c2ff4b538486066a201c40316a51aae0d386aa96a7050c1f54b518c12092a5a7c23716392cee27181ff1675103e271840f09e92d2e2718b3a963b05040cd4af5848a12123a1c77b0f2a15ac3a1473d8e7a2c723c3c153038e2bd42eb473d8e7a1e1a2f9c241169516862d085f28f331e642b387428bb319b42ec4b4d839a066a5a5c063169306f428782108f0f1d3c2b58786968f182c33dc67d0cf51cf62af85610e792d162268134968717b433c478396861e0c2b3873c968715942b5874a9683168430646538cda194a337c4e309a20ecc0e684f48b47168c337849c87670ecc1f54b3f8c1217b634485ec967b143c2a845f58b4617d40e3464d8d1e19322e3c1c715ea171a59dc4cf09e912ce25981e0967302d40f04b37837a139428784ba8f47286c28b8a148f3f1e7c3d1855d0e8d2cd62b4879e966705fc21384428343141c2a7419f833e07640d04b31867a036a597c4e901560b9c1894b2b89c62caa596c22504a2071c57a86069633138c58c4af195e2189a595c1ff09a613e2594c4d907a107f60fe816280e30184038407380c2061c15c8072964f2c3c588865b8cb6185633a8614964b0adc0384b2383f613ea13ec25f04f92c862718b1f83fe13ea58ec7a30efe158c3a3411d83f207f408e44b1894212c41804b1b83fe13e258cc20109f12c5e26884f2962b01a4589c1af0b621a0c2f245db8d02176a588c25b077a00b4134459b80d216cc2cd861504d12c3e1de8440961b199c31e459d8b3a177a585c0c5012d2c2619f84ba960f14cc25d45dd8d061772582c19100f92c0e03e8ae395c61772580c03500952bfe216818d02e12bf626784f695f71a24338461d8d02187257cc42708812bde0e385eb15eb1a3c2fa4af38bb62bc634085ae95df00ec03e4aed82be0172575c29102e12ba62d78ae78d0216ea572c0c303c1172e34085ca95c71a0c2de4ae18cbe190c2db435586aa131428f4adf89ce050c0f04add825a00a256dc4e508fe2b660a383ec90f721ec1f9882e95af050c1f44ad583ca07160da81c495a707941264ad187620f5a095c12b0051) (ReplayFast.packedGroup 6 0x17a5edc02d17b5319e30982668b9f170c317412b82b6055c095808b03c1003e213862f0b9e17840074b0f82fa2c3a60fc2c7183d003e00780d498bb109c0be8c5c98cb00ec164807a96f700b45bd4c63863e099a630c18b1861317e21385f898bb17dc32b844098b7064403f416f831605ba62cc42702fa05c262bc18b18ab109c0b8400f801e05c2582c2cf1609314e0f584ee98a3065434b450986d20d9426b85090975313e11f80de989b11b432185c09897039c5e74c4981620c5a623c0c9012d2c3e2138b0e988b0b2c2fb4c4385fa309a620c00b15fd30fe04680de97a70b1c5e94b1f84ba2c7a61ec019026930ce12f8c32987701140f04c3980f62ba40334c3788421102299c2b50a660bfc1b54ad3805e0ef4615806684130b4c5694207840e082457d4c358572061c03a4c33885e2eba614cc290d2d30b61828c2c963f0bdc58f4c31859a03b403f4c2f875a0da2616c2c707aa09ba615cb6104d130a62de8b5900d1309e2198431097530960178c118316304434b4c2384e606241e9848498430c141384b07856a0acc1b48433160d307e21685f896f7099c02482f116f530761668bb8983716b40a58b98978310bc169848d1781301e1668c069833008c0994c138316304c34b4c178d12169260ac27316b61a5a609c02b182316f45ac8c0f82f601a2291c523097530361a284ba9817193c31583c0981310b42fb4b8d8cce2e3459e4c0781da01ea5ddcae71775149e29384ba8e9f16dc2d7859d15ce1d3a602c6870b7a2d6403542418482143c2aa449d8782192424e4c0395d62ee25ddc2cf1775194e14b82a508bd071e32981c698030b9c1894be5859e2f925d8c42f091a117a572cbb104cd032e0658ae497ff0c3c05a4bf186622fc25fec61d0c212fee0af805897c71244339854517c52fe62a2838897ef2b9c03d4bf5856e01d25f9c01700b501c6041807097e30e4c1af4bef8a2e110a5f6c18b002216f403e40118bba109c0c580110bf12c0e0c58b0316d92fae2fb865697d305c45f3c5e10c5d2f960198b0497c70ab42404be181c601aa1e3c127078d2f7e320864e97bb00bc5edc2f704cd2f66092802897af0d0c3394bd58a8a164a5e9c3d504e5188e321862297a300cc0244bcf811a036a5e6c02b00cd2f2e0628058979300bc1334bc7860a2b425e2c4270bed2f0e1698bc187be1212008c01102e12efe019807a977b060459e40c7817e031c0f043dd85a609ea1e3c3c707ba0eda5ddc033032a01f25dcc03300f92ede5738b78976b023404c4b9f80d2000403e4b79831601fa5b6c42702e7062c0b94b3182be017a01cc1910d2d00260768039001201ea57ec023012d2bbe210819108dd2b4e1ef827c95a300ec1384783806616bc573807c8e9f01f400581708d132b9c343c18b0d2d1a0e0198681831601f233ec02b173d12be25384ae8ceb0af416d459b84b6166a339c2d515f919c616a8b788cdb137c3c1466389be2b421ecc4df07b10f6e26f83da87af137c1eb426784b6099a135c25b04d5099612d826484d3096c13444ef89b613ba29fc4dd0a7d14f626e853c84df0974137427384ba09ca0e1c1b5038509c612e82708c97088c569460585aa2db22e2c67d0b89004e30280128bc318142f045cf8c0a173a2e1c6050b8517e634185f88c9319b432546418d1219c2044c689011118b634486868c571a2432446218cea18822fbc6810bed166634085988c531a0433146278d02190224ec67309390a5631682948bf718ac14a45f98c520a522fbc6270529071e2fd81c68b8b17e40e3459f8bee071a044c5c50111004e2cf80128b331664009469785922bba337c4e30d2d13ee2c384fa8807139c201440f85da1d3a0d0c4e5034107fe0ff840e87f70fec33743b389ce0eca591c06316612c5e2718b169637138c5914ad989c62c6a06ec06301b9036603180d881bf018c06f40e180c60382140c25f050109e612f8278842306f4108455589ca15522a7c4e50a9d036e03180da80eb018403a406f80c201ba27cc4e309f113d627184f489e7138c279455389ca154a1f5c4e707d52b5e2738ad887db139c1f643e789ce0f9a56ac4cb15a912b62738ad684ff097c13f427b84be09ea1dbc263076d0c462748310863313a418c431389d20c4a18bc4e9062d0fa625683e897670bc41b247478e8e07825d8c6130b4d2ebe16982b28c1f0cec3074669852e0a8c1b246438c8619a25d6c53b08dd16c634185b0975700ec12e85a70b7a187c024804b00f601f413880a5045e04ec5cf45b18b622e925d4c5a70b7a012403d8ba7816e039c08b4ba1807a2e825d2c17f00d12e8e0418b24974300fc0f04b9f962a01240f98786973b0b5419b83a907152e6e32d84408b5b18142d64b99806a2c5257dc1c7093a2bec2fb4b9782ba0782307c339097517f60e3860f0bf9173634185cc972b057c09c4b8d8b4e2d6634185b08ccf00ac5c6463d80c62d6230bc63d0cce185a5c9c50d0aa112be257843707d6122a5c8c4bb1706098c1594b8f800a05c2328c67d0ca12e360a88b008ce319c424e4b8b811a02725c4c0190265191e00c81308bab191c2ea4b87800a05d22cdc02f077a166a59fc02f009f2cfc034404d809e00040264b8585ee2d8a5b3c4e916cd2e0e21b843509751bc619b86f09703052c09a4b7f82fa110a5bec3a106b9)) (q (ReplayFast.packedGroup 6 0x120c12384371aeb0e142a84c8d868632326b9cae70d01308601a8c209ae3062c16182db194618cc0058d6f8bba31626b6c0e716d5356e166807a95d7062c575868089130cc4622448389120a942414b439ab62d0c3454d6b811a03625ecc25f008a2f62610c2c51841183627f860d1955147e280851e9ad312fc1fb81f509dd359e0a581329acb08f40cd4d6383ca358626381c49abf07c425e8501049e1836306851c9abb104c5904d5b898207126acc57f03f61a6a6abc5010bbd35562ae853f89fe14fa6a9c23d0421354600f8b210269353e03180610e06265a6a6c1cd09f119e628f862d0cf134861678d209a270ea408c4b698666344c5b4806a9a9714c41b445058a0a14fa601c5af15ce16dc2ce8c0298470b246114d498a6e1182602c17b18091af612f826119f51aee35e86bb0051351e2698b189a6f152407e838c8c8b170c3224bb794ce0b0c5db89b91436351c16d86330c622d64573818b173d2ede53382c3176e34dc5d189709a7f060c5fa4d278ba201aa630c6330ce92ede5338a6f1a8e2edc4dc839f1a6e25c416e863316b2031403580e31a4d2ede5378bb718c229f424d8a671a6e25c469f820914b60e8c16e863115ce1a1c50d4c6194ce34fc65c863115ce34dc4b8807118c2039c5bc8a1a98c30a6c57389fb143619cc6308a72976f29bc69b897100e20a6c5e78a671436039c07c8a7319a22edc3184d479a8e26e40bc8d371a8625c26a3c17b1435350e041806e9a7f12546a18d3e9a8b06bc0f681b09a8734dc4b88d41850601040af80c500bd34fe5338a7b14b60b0401d8a1b032201f469ecae70c6219d269dc05b082a016268cc2c30066054468c4d3980d22d643198c9a9a6f286c0198a6705861a0469b8a669a6b34d43404d37858634d657385ca8b8b0b342e24d3385861a0263ac68118ea06ba698c4bb1706098c64e4d2f87560462696c18300e9346e01a8d1b0ce93486690807c9a57010402e4d298c622b9c6284d279a4627ea692c2ab0051348e04680969a431704321846e9a3f010413e4d1d858600cc16d8d1b98fe012a68cc2db18fe2c5207ac17b1371024604880f501b5345e12c821e9a2b055c09281309a27038c06a4d11879e0f2425d4cd1872a3342687c259093117f60db822b0bf90f6609e83d89a1b04d401181bf19bf04943a343d987620f62580c02d0c6618c431a86130c3a16a4580826895a30b245684b27884e2c9a215c42108561272666cccd19bd342e1e682b9030e2ec2611c03b15ce1874611807c998300b41334ad18c3a2b9c01d8ad100f60c0c6604c95992a198a223c2b5055a111c1b54273806a09ca684c18100d1185e133861706b9341e1e6845c9a0b038c5c24d038c2a0992680c52f08b930ee0218c3a8ba3174433a42df874a0b7a1f6c2d507d933fe2ff8066975f097c5d74cfd80660b0c5df85bb19d52bee1d88afa99f702ac18a4cf999e602725fcc03305862fe402446e1806600ac3704cf784e631f416d4cf5813633ce011813499e30b245684c6b85860b622e2c0ed177d136e1c282470aa50c4e18a8c6b062507de26d81f701461712677c39905b133b61ef819b090933860de8ce099d700b40244ce9805e01a2673c2c300f9339616186f980661be403e4ce38a620d9a670c2590a6208622e5c63105b500262e58ae7059a002266fc3bd04d133762478ca0878b0f143074cdb8076328a057c0af005133661f1828099af00cc03c4cd5858601fa669c39919a30afc16f4ccf85860b6a666c6cb05b5314e36582648d17130462945a18b421a2a5b2c02f16c9332e15682a31993139c2728480998f00cc0254cc588420b042fb4c85990a0b72661c18108853306073838a997f0bdc1ae4cbd857e32ec3198cb899770cc415f85f886db00ec139436786ce0a6c1b64cb9873e0b6233ec1b10bca178c5ac8ae700d2000403c459f8a760dea212c34301f20e2a1afc2670c2e0d7a211c02b00662ee403d8b15009208bc05181a5027619f217dc3990d990bd62db85c100d2000403d4175884e05d2138c03504e103ae016825b066618cc31886350c2617e457385a904ce108c212807b0092012c17d82f50c8203a407581f30276167a65bc39f05ee0b6465ac6cb04cd32ce0718465805e019a22ec45d053a1192118c2310a7932c600c813684130a0c0208208995f0adc1b24cad8a0a177a1adc4c506b6147a0d0c56f048a11ec0d04cab8aba32a6114824e994f11d42a94ca588e6153a588cb11164e1854148863505b5328e16182db190e01f2650c42f08c1327e28385508b9f03b419a85cf00f5327619b82d50565326e16082da99332f4c63e86748aab091c2aa4c9787460b5a3bfc2a50efe0e24123854e992b048409f8170992716a45bd45d98bb217c2627cc4f179d32461568364970f0e9c5c34c8f990e0b625fccc7f05b12e1e16a8bf881a317745ac842702fe17e4035806901a22e1a14ac295161a0d72646c0f9179d322e29683ad06d20ab422d4c898c660b625fbcbf70c61320e1618c8305b1321e2e18638990b17dc3184c838c622b9c5df4c818c620b5a63fc5ad0c710226044859e96032c041394c7d8c4218d263dc5d100cd31e633a85d100d131de19985f896030fcc5804c7595ce178a639c3a706d131c60c58ae70bb62c14637c00b18b131b61f081e098d70b4413e4c69802e) (ReplayFast.packedGroup 6 0x37607b820d01b9374e134826707720bc46e94b7b98322dea716c6151c59111e134826707720bc42234e0f8066184430d861515ce16b431a8e0e9c87038c00448e1866e2382710c2ad06d538662168e188fb338843ec4e2f96ca00bc37482c31c5d3906141827a8d971b2c1344e3f8c2a18d46674e0f97a20b0c635807b016e0e447074e3d8a6e0ad423144ab89560c0271dc63105bd167e167833501da167a71cc537088d38d60bf8e349c6f08ec2434e358842386218dc31b19e138660178e189c67084410b4e31837e04c2717c3290d4916c615e802f0b6138b631a8b5c96032c0433a4e2b8c6636b25a8c5ed16a1225616685f684ff010413f4893912a224c0f04e2998760c3c14044238b4e16f42114e278586333c643807e9c4b0af416b48598ab22162711c32917a1388608f8d5906cd355619e809100c60cf45e7808d1aa9387e1d28b3e9c3b138c27285949c370ef4213817f086902a608f80a902352dc6141804116e1386616781950e9f1d3c0344e0380d216dc2d7859d15ce380a65accb505b5385e2df8621164d380e701807c9a570a0c6954e159b3e25e2709c02f0dbd111621384449c232bf40984c6785e2319a707c0e702312266309889888d7137426f846a9c1b00bc63c4e0b8752046a704c3a906cd381e15f839902f61a925b7c3a916dd381615f83990d492c4e5898d089bf70b046fd442b805e3332214c4290855380e0058c549c03023c1804dff87520cdc3384dfd88f611fc20c4dfb884211b2640c39f190133161cf8cc505823202656ccad19a137e61ea878e9bef0cd462f4ddb85ee0e7c12d8cd30c66376c65d4df58c6a334a6f9c3990fad196e1528280888b09a432d84449be32bf46dd42c788420b1c2fc404d813e027405b8023009a37be0a58dba9bdb0c143aa45538476154a698c5210a5234c26f5c2f7147537a61f282809bcf19d43198613198218d42d486310c3a0af4138831f1b2537966c486331bc7184c5ed4de1805a0af465b4ddf824e0eda5bfc42716fd05360a683d697670cdc5d94c73866e31ca6eec4210885376e14986130c763766132843b06b914462a585109baf008c04e4dd5877209926e9c09d1817008c09b464187e60f5e1d88c0b07ad15f6320864f0af937461788dcf8c26330262ec33118b92c3e30c865f161d33161998cc498b3195c00285db18b137360df81349b97060c0374dc98382026a6e3c1bf094a12dc1e881349b730f4c6dc4dc587aa36e25efc2f317bd370e0ad815703c137065b589969b7f0bfc25d4c6d8182022c05a4b73877a109c0be8b73000a10d25b9cb0f16e631620b0c28302c231b413e4db9885a36e26dec02302612be60be8af89b77060c0984b9782b22e5a06ec33d01b9142628482b29b7306342364db78c1e14a41b34db5867a30fa6d9c1bf026d36c614d82ad08c1111e15a845d088e118a6d7c2e7060136b616082de96c301b45b082669b57139c1404da9850a01720bbc29702ed2c0615e80351601369e15f83350bed3116198842d188928161998331140936960de821c9b4707040de80de815b02b405480969b4300bc36e4d9f85ee2d92606c3471819366e13386cb8d960b826bcc2bf196d357e14d82ad08c5355607b8bd90e8d354609281329a6f14bc64f4ce3856a14dc37846298c5218c25d6c2cb175933660178d9b0ce932b66bc8630991709a43658cd08c1b157430645cf859a173a581c17d160500460be8010973f0b0c5cf4b6981c62da25ffc5671abd2f8e15a8c8a97af0b0464b4bc785aa2f8a5a1c1eb16852e6e58b8d5096db0eac69b4b2785922f1a464c17d164d010e0218bfe8fcb05f45b64505845235521b6c2c906d908b6116850487b30fcc1ec47e385a63362337c3ad19c519b61168cac8c7303e45eb457d87e619b221acb9b04d1103e2be866e878f02ac5b34357886a0f1a152c4e9081d07fe26881fe82ef0a94230416f830a05dc1dc802f02de1f8c464417786ae14dc15a81b70372118c20f842f0c7205bc0ca81770b3a18dc64d88c88fc70b0c6ce47c78fc61f1c2b387e49b3b366c16d4d49856a35226cdc6cb04d1366616183a50d992bce0bc83b908c50d5e1ab88cf02df00bc0b78af3181d365e0bd8b649b1f14dc6c74d7d84d21b2c64d443f86a210fa5dac0e701c122ee0bd8d8286af00bc6c68b8506ae038c45d888d818a348a1abc0e3005e096c0dd81b9176a16642d286110c622f241ab8c6b117635f44464bb5805e00cc6c6888c95eb03145da492395ea120231cc639124523861d483648c7318e44704d95805e36361618cb69203018c459c08d018f36345ec80c7012d18e631c88b305860b6c31985dd02df05ec0b7489997662f2231ccd9500de2404491801301062262009c2c304b606ec0dc8033005a0b6c00986389b2b23846ca817902de167431b82db12453656161892282df06dc0dc816e9b2700d46754d91857a09ca6c7c33d06d5363610680f701b1080610084f69b1718cc6c4c2c31971361e1788bb49b0b00bc65b443d805e333c3198b590cb2184c034843d04d131066208b0498df18c457386330bba062c637868097e30bdc5f84ba980662ea221ec43d1665360e1788b649b0306042cd4b7584c22dd26bfc02d196d35f60468b7a9af7061c23144f389a613ca2d8c2db0b6218ca6bcc25d06620b142fb4d77890a))) (q (q (ReplayFast.packedGroup 6 0xa2523c2971c8928fe1ca8e56946b0a5c14d838c90f701141698de88ffb15943fe4879853a38822c6c4e309ca163220ec3cd0839192e325887b10f128a60a08e76943f306459149f58cea31f467849ad82fe1a3a4b4c187026523ae01d8c9891d300b46158b3c851f0bdc1478cb691cf0ad419b852d06d121de12d8c44905b00140ba482b853a32421c0c381189112d625a84a30601192e325882b07e220b2325c3f707ea21da109c1f10982192a063c331059a00cc5f64021946a287c06388e7147e0adc03880c711ce28fc0108a47056e2fd44b4802d11c21bc41788cc10426383a473c0c711ce020c6f2896891cf372c06348e580023632075c03305860b6c0758ca288472d8c5ac8e891911031e4d68423018e28fa211ca35143e26b401788e7056a108c4b482c31d2e292c7398e0d1a7229445144423946a26b450f802f11d223941618e2f1d2e108c1e5c1790795239e0108a4711c226b450f802f05e2099c30a8635199e28d2063ca1f1cea26b40638b5e81af03ec07e8dc2818f008452380e3191a27d2010ce91147e28d415f80c713ea008406b89688043008451a8e91147e01c450f82b91bb6293a063c08d00423a4451f8a35072a0afc063829b00e225a40198a1f05b218cc31a86131925031e5e780e7189e3a4451f8a35072a320c4b480c115e900864d6802111ce3a4451f8e8b01c627d404688eb1d1e031c5144e8b9d1618cc5ac8b5e9d173a447458a3e9d233a3c5148e9514963a4c51a8e911d320e646418b7112d13a666a08084966301041418b309d2b28d474989ad057e287c74a8e97805e33345274e95943e3a4c4d68cd31c0a18cc0bc8537088d3a4e5d18969146a3a441cc8c829d23039c0768b6b13e92ff65fe8bc89d1f020451a4e8d95a20ab46114e8b99a228d2744c31b0b5d29461048a509ce705fc5274dff827606940a94b47968e1a2a617c2b5185d2ffe1118bfe983f097460f4aef859e2bba6adc3a91ce533b61e48d5a8bb307ec2ec4c4f811a313a258c4cd096131b607e8dfe807b00f4636491d8dd224725d5c2c9175532061698cec840f06dc1034bed82fa2fb2285c50b056505ae2f181ae81af32042e2406780ce01ac19980030bf205ac06b4e73866e32ba18dc61d0635305601d854505aa121c240818907a63052040c2c31ce5003e0c582cd01da004400785bd001a02025f9cbf3012d0586020816095d700040028aea95db010457646898d1218c2743c18717e9356e09383e31ab53a160c88ca298ff0b6c63f8bd09777326c5dd86309d07061c22f4e819246066a73fc48112462e4a6f1cbe51bc616f2661c4211985316e1678c5a95cb2b945e84e7d858633340008ca29cf7031408a4b5b96b633c26cbc2f71b2d153e4f680ed142d091623d82450a9d39e600c805c8973127c25c8dc29cef090c0d14e758b6618545ee4b798b7a2de206fc34701bd39ce1cc82d918fa2c9a617c52d185d39c616a848b090a151424d4e038302062c7014e6f805e096c19985f70b5e228a5dac32f176939b60198bdb1ccb35cc3084bd587562f52723c25f050a1ae266ec5bd0cb22dfa637cc6f05b5311e2978cdc876b05141da83ea8bb3161c20384f48b13051401444f783f613442c484f68afb159c5a14155838a17640aa44b183d20712255c4df076215f2060c08d188e018c24f84b909622e8469180c103c2370c0928135005213645ba449f893e12aa25cc4b9094a0c023e2c5590f89356e21883b682cf059c3de4d359c8e2c121c1c38306fa0aca5f3c2b50a5a3372451c0e300cd225e0198d5a81a30b0c06885bd084e05fc5d2806b000a0004003807b019a033c5f3817481a32d645d2800701a103562e680d491172c9473446e99116225c37488a3057234d403888889a6b011c449c1d50392399444983cd02c51ba644586e902f6230a374c88b1a6a23fc37488889cd3129425c81c106020272374c1c1012e02dc3744d35838200ac585888898f3326c31986dd0bba2bfe0028afe81c30d0c0de81c101c12dde16a8b76912706fc0c38136911723fc44b888b1cd207540e981c903ae0f3469a8892911707540e481bf1b9a04dc0a5816302f2061c735888510fe00bc03485b70bd206bc0c4818d11362f0463c888a9cd700b468e4e6983aa07241f78163037e06140984e6782a23472732c1bf030e04c2731c1851c9539866948c9a9cbf321c3404e5d9936321c5f24e1982f6386272dc1d503a6066a69ac8dd17030b0c0198d3491ff07045854073810601ca44bc1c111fe2c2c44b48ff91be23fc01681bf058600cc0c5807d0b7a16fc30985a904d22e0466340d9837a070406c40f980561b7a070c0f901c13966319863116b22b9c5cf48b182f622c272bc2c318de0b7272ac18b0f71014602880289ca7061410b4c89857a3222147c28f06bd2e560c283cd17292e061dc8b809ca312dc25281bf030604dc098815f07a1393e0c58cda9c9b018434c4c8195ce3202725c5371b49392615a8c329c8f2b9c3188c6a8d33097c0208abe8c971a64325451f898e147a107c33d1b45037e046820f01bd0f2e3098dd2878b0f2c1e24e4585460daa5ccc02b006a2e640248df5829602dc7084827904e3082616c00518a921be61688278c4237d2223c02f0c26111a259c4a709650d9617e808f01310836438886f07ea209a07bc2b506c9) (ReplayFast.packedGroup 6 0x16a459e8b1502f2052c718403184be018455f803111960b0c47f88850dd20b6c31880e115ce235c2e2807b1172039c06c41c991fe232c37481d503920fbc0b18e3102f22c420c6c4b703aa0a9c1e18699031a0fb40e943c3910a232c1ea88c705a600cc1e143d5910a232c01a83d5104e235a1eac8cb05aa0f0e0d18ca283a70a9c46586e9087203ac34c8e5b031a0b540d1884f03a623740af8dcd0772394463e418d854e1a6446382a1157e00c412e88cb0dd2235c21386750b9e18cc45c8cbb041e2342075c3d50882237c1e188dd01d605e40bf889d031a102c718444191160f561ea844101d605e40df84a5081604da252c0eb02f238c2220c0eb02f20fa60ea81c902c638c21eac3c301d605e4718815f07aa05f449843d5878610e4374891a878703ac1e1817b11160f0c07583d502fe237a1eac3c300ca03ac0c088b087870fbc1e1891d01d605e40ea81c902fa22747188d4302c50f0e21c86e9186a22a2116c6e9120d084e3c18b3c83a7238c1ea88c68347062c0ca88e2831b060c6d9416b83220b3c63a40eb82d6232c0758925031a052c0c882cf18ea06bc000803300761794447890716b2393403488a882d706340a580eb0dd210e424a815f02d639ac4618903058206440198c7482d7226c442819102d631c4374419d8c9e18ac1e1418d833a063407581a3124a074c47f888e83a7054448d8dcd07720f3448e8c370cae2b9c5f241a381d61ba421c8497033a12541f7855703aa074c0d18dcd080e10240c588431686211a0cec0eb11c6232c3748421045a197c31b8c9b1195063607581bd0c32155c0c688e311961ba4670825911a2086410a85130af6377432b8ae7030622740ce80e3117223fc06c8c8d110a039c44b88d6833b06f43f987ed0fde084c3f8418d8c3203ac0c686e90872067424a422d920a11020cec6e9084e0fbc2ab81bd07d2067440988090fde15e42c385830b16206c40b8819102a13fc260868b06b219e20cec3e9094a0fbc2ab819d16860964410419d8aae161c2ba8585104a207c0ce822d0d0906762ab85870b0a067440f839f0a3d129612c880a87d306f412483e91012086411185570b0215bc2bd880d1022203c0f8824f0c0e08b60b6839904590fa612483ef0dd2155c0f283e90446093c30586070cf62d540b6868b094a144c2b7857b08861c3c41886570cda369c11644a5837a08621f4c24907de06f410c81e50aae15bc2bd8800831b18642ab80eb037a24940c6891d092a10841f783e9049212946708219122215bc2bd84430cae1c1c0f287991003206c40b8b4719511e660f28223049e182c303867b02da1a2c3878831091208b2383c1bd0e0e20244078811091207c465485c9045912961f48249037a144c10c43e981d6063424a861907d210442c3881c87d30fbc2ab825910162d0c410419d8b0e15ec411418d81d6249430c8493123603ac24983e9094a07540e981c9031a06744008805089a200c1f884f9100d186607581d503a6125c21c86e9124a232c0ce818d030a2002075c6190f32224c075469d87722be434e868081d71e640758888962322144658b11118522260e481d502c6371a3ccc6190e2b020c6e5461996de1e640c58b450c32241c01d82c90d0e31d42de888916b2177448e8c2d1a1118665b780eb0c321e645a281d503a6066c38a4b4583161ba416184271c060014000817110ff2b8c67347159236062c34c8715030a24745a283bd11ed1e664548d710dd118665b7861911522e0443f461996de03ac5da86e90c321e6448d4bb581d62dbc0e481d502c624145a24b6f9116247407588cb11ba2274161842b11852d1657c86570cc22b9c2ed85b915d63422482c3b91b991e660c5879891fb0afc36e488b88721ba44654889837e052c5a281308c331ba444740eb891a12444458889123a186447e8d7101c3221446182c301c222e443e81b301d60b6c46886331ba2356a47ec8fd1ae2241248bc2bf18dd241612d81bd0382008444288d7058600cc213839d0b9e32146418bb5117123f6461890511fa0e7472b46199116223c24888cb091a22240df818b006618646f78c748c33232c0c5888b111e12442468889123a322430c8b6f0b82244448b8cd696df2f6c47b491781ce0b24483825f059a245c15d8061056e0cdc2398b6e99130a440de865f0bd2110c0d8851318ff092410c4889923a021444488cb115224ac447802b167a16dc2d7865f0bd22b9c7018291059a2fbc48b8911031606c466b88ef8492039c7054889911222d444e887f006634cc573863116b9222644480f91109229601d88a49113384c44448a58586062c3408e030b7a00146b7488991120b0c0158e029117123448e888b02be37341dc820918fa062c45288a9120e23dc01782c91c05229663f88a51c2623ba63fc6970d3a2be263ec89d118e232c66c88c29117020c4454a51874a00823fec02d00660b0c16d8ca314a23474318813b03e62b9c3fe8dfe989300cc16182db1857328c5288d1b0c6204ec0f98ae702a61ff603d85d70ff708bc05185f484d705f40bf899c84a300bc128826a8ff31fe43fe87fa86870d0c61f4b6389320f3424b487990f235225afc23b0aa114362868b08964700b4528c2c318fd293e1588d249497055c6a8468d85320aac231453f84561a321bac375046614fa372c6e50dce)) (q (ReplayFast.packedGroup 6 0x134420383d08823097c20882848ddf098412f883685330f9c1548299004a1bbc1b585670dda218e0e48096907b07cc41e4855863e1dca07ac26b01ea286a429c2371c6d213e086805e8f130e143a54785909e214c3c485590f09214e2af85650f51213e3d087a50ab61e0240ec6ff0dd61cd440e86d488ef098c12f847715ad210e42187a90ac61e12421c5690aba1e2241fc83f0f4215ac3c2409b804a026a0d1c4d7034521063d2855d0f4113060ca84c08f2307fc3c8483f8ace15a43c0483786fe0c423c9c3f30e191c5e272850716e91c4e508817b135d0b9e17387168e131c243894791804e04c23a0c75907e21d8a388c7410f251c2638485670e211d063c885670e8120d639c87630ace1d923cbc79b0f2e159c3a248258efa1e6c2b287968f3b1e742ae879a8df30b240b846038ec60c861908754865b1b4419687628a4700ac37c41df89ce076c0ef84e515e10f9e35c825f07ce0fbc2918083051230d41f7849b0ebd148e010882504be275c72789ca87cf20941f388b7116a20d401085231ae227a2291c5230c050f9e41b883507ce1ae4041883f108200b471f8269077200b401381871ace3472420c9951a16263a41fc6b9010620d4010883f1ae2264a41fc83f106e379c41a483f906a0f9c010825f15362a7c6858d71153920d641b86b9104a275c0418983005a097c54580210d0e16f42df86130b5209a466383b9029620944eb8027030604ca1f3c021106e1ae42338191106a011c0168be5010a12dc573814b0c62326c1f3883f092e067c390483f804e0f344b44835859e008441286b9106a00e4573863105b6260c04189d6907b04ec3fd85d702a5108e2118464904b019435c8825010920de5358837137a008412f8a5f02f6062c72c8674906f00845358d71186a29f241ac29904be272c03889768d7320d412f82870d7120d6723801b018a2fea419c25f05090f9e24c825f04c60f9c5458ab31bf22ae2418c151096d1dc63aa86bd0da11db62d68b988ed71db43b886d384c2097c19683210da633ec3b5482789aa0f421afc2f706bd20960128b0a9047010472048218322277a3f4c09f1c02025a30ac1851c21148e1e689b707920f3c1dc89d10a46276c17b82650c2a18d46c44523915e22b43078c2f13ce38b4457826904ca00b41788941018a148a3b3c1ff02611c960168c8a8e4700e46438c9a8bf7051c1d984808aff15fc0fd458986823442260c18b14390d6e166833117d905ae0c0816b0322000458943138ab213fc1ad42e78e4a159c391424f82b639e4098422182fe2e3c5d240ab9a0617ea04ac85310e6217443684c103e207142f6860910ba15ac0f8824f04420894111884910aa06f45a687690ece0c9c196832110c61fa443483c709d202ac1738095187607842c483128bb313442ec46db8db601aa072c0e51aad207e61d82808a77033429d41e983d2358240ec0cd103905562658154903b028c29d45fd814617f240dc025012d20662048284828f12040a38486902f0ed41f5826300512056217848d0901204e17e82ff17211c3e5f28191059e31320b8c1810316380c2138005000205c45718680801f0cd400747078e1e1c1a1c8c3911295204629781851a2d203e0178e751a1120365fe8b26888b0ef4222480b8a6e35242998878888f111c63048079bae1a2a1c8c391129a0b0c6c289488723201c4a889470722254c6c08948872305ec15a8949167e38145b283911766253a403c8831102201c1e28957129200bc1d28b3f1b361b2c404c17905e20ee471c4807928e254c0c08e13129120161d68d4a878b30bc24983c49007043c02f4801873217fa3f9c4750b2117fe2ff8d088fe309645ea43c5878a2f8a3f7cae7084217dc0068b048fdb357c1b445098c1e142213cc4e909ce09e23ccc51319851e0e3198179088d1c3e38788350ab220ca387c5610aba20f2383c841106e159c41f45239b92183c15a83650a460daa346c02d1b39180e30181850d191a2e0c281368c07149429a8b748bbf07640e581628bab04fc23486628a7708ac2ef80f30baa180a1bcc53b175a11c414983d306f20c0c13f429586620b2c14a46858422086233cc3371a9519b61618d8d197219860008bf68c9f109c44a462f88420b0c0bf81950e9e0014000887f18a918ae0c08c370cae198457385b9160a0004684437b86f6062429c84868c330104141805e8c0f34f463245cf8a0214fa06ac0d50b790bb617682808adb023c2b6456f86120a022b6c2fd013914ce15685331885147e223863287cb0e9c473427d83162dca022c04507ca09f225bc033198e12962dd8b04888318cc3188b590bba2b9c575806887db05ec57f8c0e86bf00bc071833306bd0f5629284ba878705ec015804e86c706d41138af71ac109de2b68c9e83f707ec27a41d384762e4a0e4c4d3040102ce1a08388815f02cc05741c185ce0c4a0dfc293072632fa0d9c6e911ed068e1b18300831b1084167862e81c322a4726890681b32ba444b4031806223fc4658885118e1ba421c887d0366230c44483ef005a3122018c8cb006222740e488dd11fe221416180e101d606fc0e080d9149e2ee40c48bc30345038601888ff010a232c1618885006622740c680eb01b201ec07380e11172171446b8e6907520cdc1c582770f9d03861078e6881b300cc2de85bf16b2) (q (ReplayFast.packedGroup 6 0x32ac0f681ef0e161b442098d46813714140da836f06e61bdc0fb8754804f006c35c8027013604343af80eb03d21c5a04dc02700361d5c3b4875f0b060f9c2af8d590ec5009e3b2809b004e15e43af40278eca026c00d87570402180c2c3875e80371d7c00d870b0496068c3b180270aae162c2c085770e721d943b484ff02da102c0d081eb020a1c62013c01b0e16068c3b180eb07ce026c3b280270e7215843b4871709ae08c20d1c5851ab9068604d8557097a098c13086910c5a073c3a984d906022ca41a584390a35041611484ff0136155c130825f0a0a041429e416d845213fc0f8809b0aae13ac130825f0eb21d0411386770c9a05b42ea85050a7a1c64082c36f08ce0c44514875506ee1bda013c1130d71006e35c81050ec6006c01381a30eca16041f382450ac206a43b481a10e31068e08287630eb2098412f809b0aae162c2bb8d690e721da433b81a90c9a05b438c850508ee0dbc3ad83111bda0f62013c2490eca026c2c5873903521c6423b875b07ea15f4394401b820a1d8c0fa8027003600940d182490eca026c2c585770e721da4372822909fe026c2ab84bd04c6093430586090cf618b427783130a3a0fbc3a984391651092635c80eb0b0213541f387170ed21584122c1130e71068e08287630eb2091412481a30ec909260fa809b0aae162c2bb8d690e721da433f822916820932122c1050ec608c63a981cf863a0cac3b8410584c2097c2c2810501361d94207869b0da2073c18a886c83d3135c26781e8844f12fc1f884ee8447133c38b41a384c2068a105c4e309ca163a0eec1cf03ba058a0f4c76b03d20cac194878083d31b540f486d884030aa413082a104be0c4418a80b1071907de130825f01620c620f5c46904610296052809b0e99075e156877e81b7075c06d41e9864e1b4a0f3c3a70cf10726272850c838b0ae46bd41b7805e09a20dac55b06e90556267857e808b0b4c022409b8a26026a084c02b1755040e1648c1481b7073c71440a7841e3552050c25d058d026e0e483e70142159404d80a5014e1d4439f80db0e960dfc39d8325106e1b3a06dc3e70142159405280a70e7e036c08486b481b7029c05080a50de61cc428086e30a7e18042f7872703d63582053c3e70142159404d82a9004e006c01280a702061e1441286bb0476041c08686ff01b61b540aa8735036e140411585cf103a18041b781f70aa6329c23d8779027e1c6a081c3e70aca029c15480250216044c08880db0d4e1b2434f810302aa1ac2081c0a304761b0c0db8501045614fc29d860106de07dc2a98ca708f61afc09f86ae814f1bac08986a2814302943a4872d014e028408181e90db1040e3c080a50e92026c3d282a9004a040c38280db0dda0d640aa820b0e6d055611d8b48814302943a4809b0f4a08ec15480250bd62d5405086d902061c1406d86ed0b9e2d2439b40a1816e206a04dc0a507ce14e404d8785014215643a480a782261b12050c53907ce026c052874d0f0a044c363409b87ce029c050820102aa1dbc0da872f099a2c6c27b809b0ec906d61f380a1040205543b784c5014e2c6c27b875f0137105c202879b09ba13fc395878b0e1a1e3c0da81e70762026c35e877305c6168c2f581c481370bc404d42018f36156c3be40a1814e13ec3b280a709f60284082c1550ea502861f3855b014e1374130825f0eae2c6c1ff84130eb61c2c09e8729036a079c0828755062a1af41c080a10da21bdc258823315ed04161f3855b0eae0c7c08886d0814f02943a284110e7102961f380a50a7215743d4879d08221d92052c0a507ce041412487a103e208043c688350f2e097c1438285008e100420a87110e12029c397420187ce09240828835020a0f9c124879704be2062082c0a5020a1d94206883282ab00944314105814a1d9420b8362814f0fcc09e8154814b0f9c2b48105044e029c052884310820914250869507a102960538105044e0a6415582e7082211dc3b486ef048a128427e850f04021a5438587530eb21b443aa87330eb607b409e84c5014a138417181b704462bea173c2ab07ce098c12f879d0ede1e2c3778adb098a1d7c3b9878f082e1384171879307621cac0da8d630bd617c42d186490a2a0f02155c3e709a20804173879d0ede1b5c3778854814f041411383e7014e100c14c840705561e74208876885570aac150825f0dde1e2426d887309fa159c25583fb05ce12122b3c2a1106610442028d768957119c3af870b0ea61d643aa873308ea131417181b709561d6a203c4170ed221cc25086950ebd100e1f385690805029e082822707ce15a40538403908235741e8c3d10eee0b9e173879087a30ee41b1c02702690a6613084d305320c02053c10507a2089c1f3879d0e421c04377877309c2029c3af84170e1a07b409d83630e550f46082822708221b9a173c44d07a1092e131825f0eb6100c385422787ce159c376418f83ca0d8a082c025012e0f9c0e4883f0f5209243cb856704be04143828879044e0f1c39684070eea06d40f28d610e6e138405385eb0bda143c2fa8609048a092c0c782e690f3009404e41c9804a206c0e4809c880f0094396809703ca35842f58b550b9e101a439c2471ae921b618f875490831e6c2b4877c8f5321042b385610f5121a62138beb16fd20de08786b4880f041438243d184c6) (ReplayFast.packedGroup 6 0xab469180e713da153c50e80e3173a285218ac03d014205fc69342e3807a16c405042ad8142229401ec2ad007a028415e840d081e286a156cb95062a0ab415a803d08ce1ba405082e3030a14dc50c88c5101621bc24c8c73142d0ab65ca80a1055a102c18a8a1501c6104644689ec88170284017803d057a102c6be43158e4600f2156c03d01420af415683151432103e0bd8c78862b108c05042ad8142326464d800118f508c634580c515f907ae06283148313057c1a8403d881a08c420686e91c9e287401d867513ea336c0f58631060606241e98ae718ca039c01e80c5118a348c30a854f1b861534156440d814200bc15e86751b420f2e1e58632881732d4203c3b905e2201a202c17b1b410ff669189ec87eb039c6e043e7856a363a1e8c56d1716037c6df414f829e171a1e3c537030a087410f823504210d360c28e3c860f190c6e242498a9612ba079c185078d02860508e4f01e60f9c15e8081134a0b5419b83a907a22b4471d802081e7028412483fd010209241f38467057a09746c486330c6218ec3098ae70c3a1a5c6328cf106da08bc183813f069a0bdc149826518ee0ef4079434d81420d344ce424981420f9c15e808107ea268c4ee89d90492278434482de87eb36243188ae7080a37846c4863115ce028420283f51c9e26a21fac0a10d0e24dc06283f4880b0284343899c88070ef417b8c5287fb35c44d143f5857a0b6c31983f38c260fb604b809f00460bc46ea868a87cf02847308e4f13550676219819c84e710b41394145828a205a156c2d5071e0ab424543d18c0a089c073830316b631921e3c48f1a01035606a8c6487830b54746438d81962ce2139cc77191a24d2084c02b007609742d78b590c3a06e413984df02110e0e1d2899487030eb46f94315844e18141b280fb06290dde260807c81e703cc33186510ba50dd619e8c2e86e73374343434d82fa00ec21382bd17da395c343834d0d410a4e149837286371534243400980123342125c2890f5d04065b5808d02022c92050cd3f049602847278a14849730d405082bd04ba08c433a86070c66039c125842718be31dc1c1424b9ae208c67278a1a8207031404f40a1820602841368229818a020c1428bf2820730d408182291602257c6b88984845302840818c3506ea2b02081c103186a2c0415e825d1c9e259433a83bd0c6619643098265084e10fc62f4103986a028415e8d7f12c635c44c640a186ee30d40508231020637841254103814200ec1188985147638fc3448cc11c4a0c6c11440a18142342c08183808497092c4b241038462286c1188bb701421a1c573863119a231ac53983a3020629f21c0cc3514de08c6118837780e20a7414b808301420af42e580c5184634ec00b8096869f0a6c14b854d01fa0e3a118c34f1ae20ddc15e825d04610dde6f082bd04ba109c1bb8cad142d0dde2138c8d13da31dc6c54373873e0bdc6ec434f9ae228546f3895e8207040c14e8d2c8463362404084270c66258463b8c8d128d088e16a8372833b0d0415940a1833a088c050807105722b0c1258a4c8143088c0ce80a1186a2642111c223010608c40cf8c51032a16f457387ab183e18c41a78e2484470674050822284630674118807105721c8c51d4231833a028461a8984844730d44c2822312c906760508e611ae21c544b340a187de0ddc05082bd046206746bf8a1c8463379c53840a184ba0e046628c9b0c622b9c319872318ca08c405080e7070727b41978bce8703326c3188ae717ca08c450a419d833a19d21bbcc3506ee1c8c15e8a3b1afe286a1bbcc35057a29ec6bf8ac2844700ec1114351830a04e20cec25d057a18cc62f84270cb22be45bf817d0a320d44318861d0c66184c2ee8d91198206721bacd7114710dce1a0843705650d8e4cc842d18ed0d6616a8337165a0adc030831f086e204c41542318e46108415e8c9b0c6e190c235802d002608c21aac19b09050cb61978c5e84df137c270826e864f0b546658b2c864b0b546648b090565006e00d8508815f006c057405180360142190c01b07050c7e00d8c9c863b006c652412b803604aa18cc01b160d0c4e00d84728603006c56e42b380360aca014c01b00510b9e19c833b1a22357a171c537088e05e470642c7830a341a155c0931a210aa664d863305432d642ee83ec85330ed42454263840a30fa130ce170d0d097e60f85bc849b18cc31885dd15ce3102125c68715ce18c46c44009801218c2124c42f091e040a122c2ef1a2108c601a82bd1856326a114c3290b4a33aa113c337170d06761d8819d1929088e1cf8d3484031a2c0a1813083ef05ec36f41f580660b0c318863515ce16a403e807b198e20f45e841f1824e04da0ddc51710d106e60dc81bb0b31050e0a183fd076507be2ae85610fc10526210870e828b006c0a28149005107b600d8b930a1615420f5c2bd19ed07a63f98596839f09642cb41b5988a26ca0d1c6291bf5068616d8661196905b666888770c6104160a08484804b0ccc5f6401b8036009404b86b904be015414340a5898e358c2d0851c813706440178c28804f069c5a88ad480371d7c07580270036026c082857504460292082c01b020a1d5a04dc7390eae1da404d81058ec60cb43ab825f064e1d4c1e383208137158c1f3857b0eca026c3498b410d2218b427f83550ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c3e581b70f7d04ce5908138813b02340568063166a061467682d308ba14d429284bb061232c4209408d815a018c59a829b05a601dc2a6854b1a220c2443d838b01f6078412b8063015a01dc2a68b350a96344418482d3084a11540c28e3280ef112c169842f028e130c51a406380c606140468c4705a610bc056807708c614945af809d027101de0c2808d188e018c1e780ad05a610bc03b8c3303a6103404ec1f9034901de00e809c80c706140468c47075e02340318185085e01dc2318525048a10bc5d7801f0d1501de0c2808d00c601dc1e78133099a14941a482ef013904ce0c2808d188e00842178baf003e018404286b30d5204c413786aa80c70614676842f00c630cc2398345068e02b46068d1107cd02b60c283e880ef06140468c47085e02b423185350a4a01dc0998c33048b0d24175828d19620f72099c01f0e7a04cc2ef8c9e815b06140468c4705a610bc2668449048a30cc73f8449030a10bc61a80ad1696072c092cd37088d02b604284c5193e11fc2ef80ad024a1f5a266c185043d0e5e3e987c90ad21efa122cb9b0e85034e00f876701a508d6108821480ef01dc09c41a58bbe07740b18adf0282122a092c125072e0e8c5164125946e0e7451540ad8f621ed40d287b8811b0a7c14d808d030a091410e821f046a02b42258351026e08440ee81f9024a12ca056c0ad048b061429a8455026e008c04e40ad85a610bc0c28da508ba087c1e7810508190236169808d179e313c5ec828d1b4602b413c874680530b4c02084770d3200a41228c32815f0b4c020847700be0f7409680af1b850e1e169804108ee018c34c8386881b36f404ec09d051a025c02281fd0262006420641058bbe07e4082438780c60e1a262c7c10fba15843ef44c396a6121a258c2a507b9069e0d3885b10b212c20d3c1a70962158442344bd9c2629b21ebca6b19d2275a09fc13f07ad07be3e381ef0f8a1f0a258c849034e2172257c02f16c112ae57e813486830d04288431f85a611d418f44a18fa61f442ac87d48907008c66f447789d236aa239c2d303bd11a650989a11b3e28aa223c1470336121a21fc5970a82149a21bc2671792000434089a2886707841468044820b077408281628487091c1218486820b2b7c0824423803e04c220bc5450756165220ac2d3090209d41c74413851a09ea206cdaf07b9102601982cd198e16ec03e43e78a6a118a1f1c0330586397c66843b7805a399a094c2d307c60edc0948164870f3034619437b8b6616a4663436b805636321a7cd9f12dd0c7e1c38280862f0b0c573862706f6335218ac0ed072a320a182c9d109da275a15ec02f0586384c5798d9c84e30b0c16d8261996e18c40008d72845f0ecc241400981c600220dbc4c30c1905a65d080930051042612c83ae817f123c29787f08143022411789ce806b00d46858e8702d100d60448035021222a4455826d19c605a41e68185064a04dc05080bf00460494403874716ce0d3a084c0350112273c044803504c22682048c2f107cd00d61368035057a06dc0848271067a0244617831708260cf40bd8089184a0ad4136828514c62994535830509da20e4432886708a213cc1b54271821209c40448a63045e27e2138cc25036d08be01d822e836f02245098089006a00ec0848a2d164e187c31286130b862f2460382f115ea27c2084c03519c60af201ac0890812257401a826d085e04245178169056a284c144827102f22f9c01084ed062a0c7c5168c210c4a306c0db431597361d820dbc61f0c4a184c2d68315036d09c60448ce916ca16bc178861d11c230845164109811210245098271056a0224204895d07de0f345d8817905920424674427188120224509895d04e2367c5ee8179081910260448409184a25b2204cc25081209c415a8065011209b421782870826299433385a50c3a3084531831f010a1ada209c2b5081f0f3405044099b2e1022206c76d0c3510260448c1312d90fb61e68325830a302c04b42e5991a27c215ecb9502d10ab607e867084e305a404482711a162732138c08914560224138422384460c92117ce17180d05a60448169045e28aa0b4c22f0112284c15e895d005a30d40b4818505590af6044822f142601cc0b4802f011206140628dd31a46186c4f885b9196508061da8200855b2e642d6861b1ba508be61a8089045e29846128168845f02241178a65184a30d40b4422f986a05a46128089180a05ec071822f111a27e2138cc2514c109be2ef8b1c845f02245c68e1512d906e62b88c9e82d302244e889a1136205a449d8151005a305c6634169811226844d8803b0592031473283ec82cb3a0424240cf83b20ecc49140a1830a2ec2033c5cd16b2038c0334089855a0af42e882db01422cf45e6802b006a0af412e86330c6218d4573861d037216a434b8c6504de09c458a80490276028c11781f302d205942fc859905ca033c04442ad855a10347278958878319d469480a11c1a00bc15e8675196a336431884c915ce187434b836d027e05fc1eb431587722dea171cb291bad0ab6171815f055a00f405080c5062a102c70683fd142a020450b8c8d075227b404b802318d218bc0688135081228741e085ae87fb038c1fe440b82f23842181c26b00d50b8e156830305c62862181c03d014227d418188eb0c0e0af42158315018a) (ReplayFast.packedGroup 6 0x25604a812f02550256014801905aa00d42178095038a02cc04287bf0fa61adc09c845302160acc1cb855d06fa1f520b1c16303921adc1894095812a113410f4095879e0f2400c842f0256061c22c8085012904ae65082b9016504960ad8ba1025503860ec823b046e08ba05fcd1502cd01de54289c5151a2a5403b8a5880b3056c09681691b85014e02e824f1741006640880191d0e061400c82b5006a00a4217810b00a6016421784631942176401482850249016615a842f08c60f3c1e480bf0546077c30740538052006402c828501c210bc01a8029056a118c029810b079e0f2465087070dfa069c23e82b30c1e075645388f3057a242202cc42f056a2c5c231401980b201cc00c413f87e204fa00cc059003208c20e9c42f026e2d3c14c4019830a00643a5821c81c31d2c7294019806a00a400c842f01c22c5c08582850941059e1d9816683a3191c02f4167885e0a5c225816482172a2c4e582bd14bd006601482850031014e510899f057a284200cc18500b20f3c00c80530fd1006602c81310032017c086821e81c310bc14b844b0bf50166014842f0872119c02c82b51d0e059c22d81d301c211d423d847905121f2c35b87bb099607b42ef810a81c3074c01a802900b20a2474382b5085e059c231817903a212840e98b1b00520a2407041d380b23a1c04241d19516272c52f8e051531059e1e783c90052016414482b5006a10e404286b702c6139430783130165058e04281bd03f6029202cc02905160162057ca8507462a3202cc059015e058c3a5818508ba11ec3db81670f65058e0578163085e01640e28029006a06f625081b99516272c4bb8a9b1a3200820dbc96b14b20544508416380b20614099410b8f96092c3db813b0c821f32070c439014b1f4c3dd87d50f7e13fc2ae80a4815f10bc02c81c50109016661a803500520ee408580af05120384225808500b2049635b84a103a60c4a02cc0af00520a2421c81250e960162092c085006a00a41dc810b015e07ba085ca8b152625dc52f87251531042645388f31212242c03b890c81c300a406dc289016702143e740af986a02bc22683cf09ea078c0fd8029051210e404287d30f7e1eec10b84c70e9618343ea40af830a0f3c0fd8029085e05dc2fd874b042d01de0178c8a805310bc1698029091a0f7c4918077015e075464040af85a60f7c40a8507091a10bc4918cc9079a33b405780db172e10642678c3d0ade12ea057c48d05a610bc1ef8923102a33241e68bc119da327c0dc82770ae637f421f815d172e0c3440f40778052010e24682c68053010c47f804305a6010423b802900ee02bc724801d016502fe08983688167061412980c9012d02be014804305a6010423b833b06723444217834c813b0e6450b408d80ae12c203bc029030a14dc10f4043805210bc021834c80c72d7c02dc853088d016604287bd0f7e1f4c5ff87d080870f3c01482b519da0b4c2178d3f1cc6021414682790d6e183c5d7402980c608c46768063079e01641c38185188e00d421c805b00ee00a4129809d00861ba407081b3122222f449583a106bd010e169804108ee10bc06482451b862ebc07d801d008500a60c282d3008211dc014808d015e06f410a40af82ae0b4c0208477085e09145d7801d099a14942248d11061207441c68385088d00a60c28ced079e0b4c0208477085e02340ab802901d611240db8245042e34441568b3701660c3c259402985a6010423b8ced079e0e1c0c2808d025a10bc230852500520abc1568234811b06142178e31048a108c5d7407780b2018c03b818505a6010423b8253011a03ac06483cf0fd1027612982d3008211dc0c28e3101921852046c185085e04942304077830a016462383af00ee1124266404585a6010423b80450196017a03bc18500b2311c0318795085e11842928077025a1dec0144077815a018a02dcb17011901660318041053e0a6c225845515c2027403b82d3008211dc0c2842f043e214c06481130216016c02c84150602370c2a582aa811b056c12b808c80ef018c04e804115c20a6c1698477017e0ab403b8b170a963444184887b0716032c07d8dc303c2095c101409d813a0424031842f05a6112c04e885300822b8414f8477030a09643ca80c90c2a02bc02b87d68193345406540ad818a1852046c0c90405018e0468063051a0114056411d885e332422e853507a902b60b18350811b018c0e6835103fa0c92031c063011a30d4056808505a60a3413c86b7048a30ca046c08d00c60b4c217844b08aa02b4664809d10a6095c08e8c3b08250746121854d071d0476169842f19920dfc184811d090e344411e8340813b1154266408d80c60614676842f011a027422f846301d614d429281b708e612ea0dbc2d306120cfc1c58baf0712005418f409d80c60234056809d03a2095c21781b683a30f3c0c28ced05a610bc082819b8846088a04ecc35030a02346238063085e02b40cd809d036f11cc12282ad036d027667680850139066e676842f03a207340e58085013a11240cd8245867e16220cdcbaf01a61aa4359819b0d56008204ec3cf085e02563608222811b061404680f302660ae40568063166a0a6c04e844f010a0ab40db8257012906de1698c3b023a0e2c18f8388823b0c3c2194095830a10e40f18351023a32c418f828d012a)) (q (ReplayFast.packedGroup 6 0x52c05b8df0807f020c01f8aaf015a28b201fca2d04122a0c0af8687010616fc310836d07a601c45e58297053a00fc0b240f394c62ab4516880f139d03861048c25150502b60c880ac81b7170c0c640d9945a2ab4555827d14c5034e0c0842716fe062c62c87a6819f0a9458540c9877a0bdc5878264817f2c6c43a40638c6e18c4321862700c502d65028335140502ce044895a815f02245084093986a02bc0598093016a155c00c8e19115102d62ab843903660062049c557012502ce0578557002a249400c40af8aae10e43748018815b067c3dc40a59b1a28f2049c0310031014606c8b3c805300bc6bc40278c8a167a00ccc35005214dc00c802700a2043430a804304a612e404f4051804e00a406281850a4a01441924027805214dc013408b94d6275c70c8ab880a3085404b809f1a46084417481db1a2100f65b28a6880530b1c0144035951229a461289d4805306146d88029006a129c01e82b506d213341e381111a4500f661a818508ba0ee421c80db021200f447d88ab184a233201ac029186a061406d84cd04a6032401a8dc30087022c04b4035899a095c61a802901b6094c5d080d2805330d40c28177005209e423b8041051900a60c2808f002a00d40c2845d079e309c15883c902ee1e541d78029008202b425682ed060100d60c28461053e11741e48177002a1e541d78029008202b4256865b060100a6042828d0f91007e01588fc802b0054021801f006a00a421c822d091a10bc16a8cc910a60d5c1e6840f030a047414d813919622e5c185809301f60e2c08880b4808700541e6848d003e01440214095841e0f42047ce4b101501de58b813280c70b2c1bc405d877a1ff202dc0151ce1003e0be800e80b3109c1104053873e0a3a028c42f030a03cc292865300c5010e0218014803f00541e68189003d009e0428018803f005401483cd091a10bc0c282c701e614943298287003e009c20e8159042a32341088d650635009e34d815d0271007e00a83cd01e610bc1a68d0b010a123400cc3af0f2a1f5a00ac439006a00a411680150a5e30d421c8035005208b400a8537003210e401a8029045a005402882d500b6007c013815700b211440e984e50a6a149412981f10129009e013801f85aa10bc1e483cf08ae11240298cc9003e042c098405b806a00a402882d5087208b400a801902aa10bc14480850fa21adc02987cb00ee1ebc0fc81dd0bbe04140d285350a4a2b7c227831d1bbe0722029c42f07920f3c22484550445014601a8029087208b400a801900a2014c1184059830a0172013c05b004d014e01a8029087208b400a801900a20ee422480e10212014c292805880a710e401a8029045a0054224801901c20ee4084845700a20a14029810d03a101460aa8439045a0a2404287d100a21f2c03b824b03f207742ef8adf0f9a0fc40474077836e0fdc5428975138a0dac5464051851211243e74019986a00641188051003210e401a8029045a00542178076811f2a144ba8a9b144e271405783c280ef0a2404287bf0372036c228844f027201dc59d87d080ef1adc2b585610f920c843ea4051986a00a401a8439045a00540288077003208c203bcb3b02960a242ef8085193e1f443df87d50ac22a2c52f8e6b12ed0176329842f026e0ed40b24051803210e401a8029045a0054028805b88a204e2028c42f0032014415c8e8280a3006401480db004f0614217865308be30645c4829f149605140b24019887200d4014822d002a10bc224801905aa009c0a1848502820592013c439006a00a4116801508ae10bc224845507920f3c0cd8019806a00a421c822d002a112402d8073004e04b41dc842f0a6e14940848059019e0a9c00c8051012d006621c822d0772042400c4059889210bc64f8059054e17ea02cc0591a21009e0148285006a00a421c822d002a112422b805b1a86009c29b83b900ee0804106405b805210e401a822d002a11241448c350165009e5a583fb039a072c64f83548033023c6884015885e006416a8027002a123c2a2805a802b10bc00a80bf00b9005605f80a5004e006416a842f00e6056c0ef8015079e0f24014842f0216034e14280d282170b540ab8143169e0924245854d0129034e4278da8817f02fc11880a4817f02940148459017d02960138019005200d42178b1b0516042c05281c5010a1adc06983210379042e05282b900520a2c0138b1b006a10e423380b3010a1f443e581bd097e11ec23a87b7027e1f32069c7d30f921f442b2810a814b00a400c83c9079e0a24095812f0165009e00c82d5005210bc013848f0a8a164c2c785fb028e12041d383eb094612d458c8ad919e901760c28462804f01741188026812b029425d405d80520a140138029006a10bc04a844b00e6042c0ad805d03fe1bf42f98e5280bb0254226844b004e00a401a842f0216056c00a80d300b9056e00c82d5005200d421782b303aa0912069c0151006034a097c42f00c20ae41114095804e01cc04a40a582b6055c6e180d71742032c18580930169025601a8029004e006416a842f1992091404a84590566042c58b86fa812b02fc650402780520a2c21780950256071404287cb004e06143d9402788721efc3dd80a503ca11ec3db8225004d04ae61a844b079e0f240148019006a10e40428162812b10bc04a81c50165) (ReplayFast.packedGroup 6 0x2605a8029142a223400489ec8053031415f842b00522cc451c40b581120afc5088d85144502560088021003602d44d0895d005609644668085019e14c41d6813101fe36d404a859306ae0902067ca13145611a4198839305ee05e430b85131a2d02d600880210036268412c8a13016a14c406c80cf02f2087a067c0f11426166c51780cf104503c614b82a31009036633782f1101a288205aca13145605fc05a40bd8a561fa205ac2f70662096c67482510b5e16d444a8b0d087606fa00fc17f0112007c4ad403f875a0362008c01b016a00fc0088d3f137203d4533818b1cb2334a008c0b51a7e02f4008803f016a03c400d40ff875a14c412c811b0152164c12380fe81e3021415f838102e226f2077c5e90c862b9c01b40bd803600fc0aa40118036245c008403f816a34fc00d80b5007e044405e80ef07de022404280f113262a7472e8acf07be38fc01682691982132472e8e6b029a1f6a078c085070103be69f8145010a04c205ec01b016a00fc08880bd174635040448e07138d02f65d182bf017a10144f440bd875a02f41cc813309ce12a427189330b1a1f5c02b88270c9502f615f8ba302160eb4023839902660b5c3eb805700aa18c441487eb15ce029c05e87ff00fe041c0d4885e817b07cc07880ef01da02f450788c1117e053a085c0890216271a094c32d195d04466b8803e81b30a0c099405181ce068201fc03f156e02d469f89d3117619ba01fc011016a006c01f898300a234fc4eb40518302014437080ed016e348c505403f816a34fc00d82cd016a0eb406c8011010a00fc49d88ab115200b408889d506ae2ea4309826705e20d9c29485210ada12ea088c0330842036c0c88d2106e21f5a06cc011016a006c06c898311922aca06cc3ad01b20b340888129005a00cc5f68683065e16f46338cae822324ec46489d081b30eb40328181005e01a404285b30b520a346c08b650f92388c4be4011816a006c5d180d9002202d400d815f007e03cc050cba3137e0284593899b0c4a0cf42e18c4b18c9004600d8111016a00fc5d188ab059a029c4cd833501da0042088c0b5075a0a1443580c506ca1f9c188832310c902d600d80b5022204fa0a0c0f5167904fe5338a6f027e0f8c4b8413f94ce334c318813f0e2a26e209fca6f1c8622344fd4111816a006c0888aa5027e2614016839919062fe407680b71a46283209fc089151e096c1cc8c6b0c622b9c4468a0d066a03b46d38c5b083e04fc561413d80022c12088c01b02220afc1308cd0825700043404111803602d416681110e2a39b44bf4111803602d416689d3005e303c0c585af0b6a2b9c5868bb912fe04bc5f840b58282044405a896d14c2031c00d40b58256044400d82cd12f200cc5f68b03065e098c05a412b8036096c1668331084e05f40c58be900160d6a06dc25b01b62f92094c27d12f9044638a8110802300445bc4111803604a408881650256058c15f808914aa25ac1ca813c82cb0444094801b025605740b1c089135d05760c0808914aa33443198b59018a348c0acc06b01c627da095c111003604a40ac8089147e2702088c12900360444095415b81b600e2088c18102b604a400d8ce90b5e1874088880f02b704a400d89b114a60b140b84129828204a20acc2bf005e2002094c1291a82006c0aa825b007e27444e683bd059a31720abc59b154504a600d803f025224ea0aac03f1361051656689e91a32264a0a1c00719790136178804c8283245c00d413f85a60c5a09ec02b0bfd04ce1cc886a82630eb412c812d0cde351c08f412f81c622345034129806604a2096c3ad0a62073a095c9bf007604a61ad89cc823b05c44e64111964e2a0206cc9d7007f0b340b8401b807e006c06c8a431482285c1de82c302221a344b04111942e03e438a89a481f30b0c21540d9803600fc07c80d9158e29cc1db898881f300fc07c8ba31ae229cc1388aba81f300fc06c89e314e6038601781f680e30b0c0b8401b807e01c40108111142e022451288d911aa0fbc00d8a45193603844b0802d03e9006e50b82c300c2022451288db006208241698961005a32dc51b83ad056e0d5c07c82ff05fa006a088c071007e290c4d28a17022225840bf8e2e822302246a08a2480e301c401f808901b22b2c48e892f152e29cc1d6811100c22e8c15b8989005a38fc72e8cc104d22b2417883b905a632bc1b3882b067214a4094801a82230b0c4f1810b805e042665a810585e219ba07ccdb7195d03ce062861880e300fc03880d9157629cc16180f31afe2622079c089152e03860418b7080e300fc03880e113c62aec4c4802b1b1a29ca070c03f00e203844ec89b51bca24fa070c181097a03e41a74071807e01c44f18abb01122a5c1048ac9058236145394071807e01c416182090506057c5768619021e0384079879f10d503ce0c881810c560ee420d83d31bf619943358b590b862e7a070c9e514ea361455e407180e200fa06ccd71007d02b63188ae711ca2c12038c089058605c44e1403f95620364531803f1a7e0eb45568a2d122a24644e7802f030201a42db85af0bd2190c5738037155e0384042897b16ca1b8417880b706520cac3ec4037830210840c882cf0c5605ac5828aef0072316c6a2846d027a0f6401b8233038d00fe55080f3007e298c4bd802d17b6186c2d68cc717a2))) (q (q (ReplayFast.packedGroup 6 0x2a8c2db85af0bd2190c5738037154e0824059401f8df2294a00ccc25150d000e38a80030032007c04e8021002a03644de82c313d63a140008d8d196a27841788337075203da06cc01519c60b0c010803f158a361453f40d79432361451c401b8036287204ec811003d01fe16180f50db9007e00c801f0042000c03f80c50756096408c80e701ae267404e89a281af03141d58259023203f407d80e71c3a035c50a853117aa130471340d78062031406b8dc30815035e06280d581162d9200fc0c50006007c6b889e914fa00bc1618cb501170bc404f401f8006006404580d707560964062811901fa03641d580c50232039c06a8417003e2b0a06bc0d707560964062811901ce037c07e80d907563874062811901fa23fc07d82d102c203544d989db082e208473e40df811227044d7809d8cde0b0c04e40d787560964062811901fa03640c080d5199e105c3198e5916b206446748a70817b360c337407f869601fa045c34b003201fe06283ab04b2035405e859680071c5400c800300fe338c5098a2b134200f45c2407f800601fc04540d5818a027c26987e881372a9c07180fe80ff000c00a807f007e2ae203fc811000501b601f8a68808b026c5404025802a00d2001c019004a00844d083ab000600f406b8a2a807b038c17240038032009401089a11462000c01e817f146600841d58a13005e12bc03682f10b6e0d9c32f8044807b28cc1678a31084228ac64689f11cde284a001c9a1146200f40018a2b0c0a039c4d08a3116ae2882001c9a11462000c01ec209145e2b4c50940038c7227c419989a10756288412c82c90076031408c80e701aa000c61c4025803200f44e989d7075600944ea819101be0b4403f833716da096406cc53101b101fe4ea84210756273412c89d5059e031464681191336039c03f85bd18ee096c4d840df875626fc06f80d7866e096429880f10b262db406b40df939a097464680a981be266a012c025015218141138c6d061203ec020854505aa22ac4548dc3018a2f2c02f810704ea105c5ea8481099e2e0a054c259018a02f45ea4025804a274a022c5131bb90096646899b137e0b2401d81eb004a273201ec03d156e24b4494818114d60f5c2cd85b70b5e2acc2f4864315ce00dc55c8209015100f6022803d007e2ad206cc59301af150c12c8c8d0d0900f600c804501ae03640c0803d0c5605ac1dc814b04b2010400c82d108ee0eac062811901f603f4686403d954e19bc178803c81ff323450440d981b2038c646803f1411036612c8181075601ac2db865f0c8603fc06c8259075628240c080c50232039c5b48087012d03fe2ce834301db08143f240d781ae09640c083ab01fe14c42c98539018a344c07380ed059e2bbc32182f481ff2a9c07f8a8081bb0bc41b340d784b20eac06b80e3191a282407f89fe81af0eac0c0806b04b20374076401194d20044529404580320eac16a83270a8a0414080891d154a18141138c6d066e07ac18480d7008a09d424082b1053a34c41b44101820a00640c0810b041209645ea85130a622a8c0808a60821709645ea8531019d041600c863904b22f5428980d3140e34145334101805e111207fc191084200ec01c8d210b7a14e432c87990b2503b655a86f91511037e199815a81bb16dc321865f01b3330c28985930a722bba067caa5145602ce54082c9023902a60108ab715161be44eb4019801201cc00c40a587320b840c88d350c6200345738c3113320dd40da409d85e20682045c81113ad02060448d4114210066040800908721ba440880188103002400a88110116008201fc191059e10b40bd82a10e9e16f409e401f8322389a00dc02f0149004601c8a128013006c0088009003e00fc5d1896514620e6464180e701da2dac4f9403f94761c544b28a31072a0afc50d831505b200b44f9863317f2184c05b8d871981007e00480110042006c00f8a311352286c1cc82bf020a1b3200fc0090022006c5188a3b13520afc6c28a1a8013006c00880210012007c01f80a90102285404e8959057e0b643188ae70b8a225c6b689ec8103007c04080a90166007c15f8cef057e00b4666825b0c66184c66082f1016a0eb409440b591a6233c0fa40b392be0e64443825b057e0b6431980a71bee251a054cddb00eb256466886330c6218d42ee8ae70b52171444b89ed01ce2f3c6918d6b053602dc102807517a205e44164081803e020405980958112288c1cc8c8301da04044f74081815e0afc6bf808112b500fe38a8008803f1c544ae8a13003e34fc515401f805a096c198864f0b4a184402682668013025400d80110012007c01f89370732228415f803105b218c457388970b8a353c4598996807f007c00480110062008401f812d0cde134c2988259075a164c105808501fe04c408d80a901ba037c6da84f105fa15546008c3b0fc62cda01fc009012a006c00882bf016a00fc4af40b599a618cc5ac842702862e9200fc095002202c4004801b012a004400f403f873200ac4d64009803602540088021016a002412c899d1bb6268c1d6866f025a00fc062811905fe033a05ac01b0022008404a8009016302244cf4009806200241d682590a62164c10580f1025a19bc05a84d3018a046412380cf02c202c441140cf89f2348c37a40b58cde022417882bf05f62842014c88d13dd) (ReplayFast.packedGroup 6 0x54012405f974602844e7405180be125c15a805080bf14c4078866f0b22208c2a48b2e806b010468f827f038219a2012c2b50a5a0eb4075818519c6343c402821b04820cec19c8d5f0b22138c688401981c2006400680251a8200d2028c1850a6e1fb201ac041000603ac01e84950a5a0ad40c280f1100a11dc1734025803200345d18e1900690066006817b0006006410480bd0079006600a802f003234242db865f1b0200940af8af9077203142554045858605c401f8bb7002a297200ec2d30082347c0f48d471656017a007c2d308ee0b0c0418061018a2f2c03781250206095417880510229003638a801d001a26cc007803f14e1003e007801d001a0b0c4d98029800600540b88bb6801b003c00e8089000600a44d782c3008a26ec0c88071001a124c14189bd0746325c31b80630c8626d41688db91a3d0036001800f003a00a4022807113760b0c01e80a51b1226d47428633001a26ec646836280e326ec0c882c3011226bc4dc8495050601c44da82d11a3e0e7c1e981a305b901c61618cd106621fbc3184045801e007401480151ae226e2014c0450052007400780c500762cc4038403b8076000a038c089007e2972022c00f005200740018bb7092a031459881810112297447688f102ba295c01b8c8d02b100a6001801d002a2edc038800e803b007400782c3018a0b6c31986310c262b9c04f82f1086d00760628003008a00a4062800f000603ac04b8017003a008c04f87e9093e135c26984d9026e33cc092815f04a600f424a80570432151c11f85911cf60eac04640578112013e6b889c6808b0fb401dc811007900a66ca800f8e2a00a44d8803b005226c4530800f14ce145c06940298006003c2ab803d172a00a4001800f0aae00f424b8209137e27344e9851706e5009e0138c30805300a4001800f0aae2e5401e40298006003c2ab803d092e08240678003001e155c01e84970412203c014403d8936005424c40378b6e03bc2d7400f806e26c4007803b802a01b2007c037136229ac533825903022984062888d161627e404380e3001e2da453180e71a5d00de01b803b13ae000c24989d30922275412d8d41137e273444680a8807705ec00180370076367c5538d41008900ee2488d9f155100de01b89d113ae000c01d89cd002a03244e94037806e000c24c803b9022125201bc0150076060401b403b954a04bc5c24037802a2d9417b8157154900a6543812f163d009637c8a84800700dc001809319c600dc03980370006009400a85570052294401d899d134626ac161825b05ae10b43198c77111a265a01dc037002a000c0cf8029004a00ec50e8a1509820b045eb842d0e3e18cc63b84108077000c01b8029005e0b0c6cc84071b3900a601289a1006e000c0498025145600f45c28a12804b00dc00a8003012600a4012819f07520e940c5884c804b00dc03980030052009401b8015009e0b040cf8057007626cc2608bd7085a1c7c31985f918ee0cbc4cc87f5189e03041a9884a8077155c05680c5074a2cc464d89db0076093202bc003006e00540128029007e013e161804f1376277c65c8633018a0fca027c2c30aae038453883a5192e18cc062888d16b22cc44fe8a7917c200ee27680568053009402080370006024c1688477002a155c014803b056a0ea419b819f032a1c740ce82b30862075c1848699063100ee01b8073005200fc4e6803700060e842ab8185172a0c1403b804e805300dc0018093002a29a46718037002a01cc4ea8aa701362e12012c025006e000c049803b00e60224508899f058600bc0148ce3144500a604483a319fe038c014403b804a284c5108037002a28cc0ca803b059201cc4d0807d0b7a16fc5ac862119d211945e98179011628bc68385371455009600180370126338c01b80150006009404480b3017e27044e489af015b02b45eb40bf858600fc0448a5d152200bc1d18cff01c6223450040b38106067c72a4025806e01cc0018093002a323401289cd137e27544cd80390666097a012c03700e600fc012408b81c622344f8404f80ae20ea01bc715006e000c059808b1352013c50d40b187961a3a045c0b3006e022c4ce80b101122844104862f143902c600183a50aae2864276899d04d6333c3188ae70c662d6416180690db6000403d80c501ce0ff44468a150a9e0ea405f8d12811700dc00180b301b20b0c16f86330c26031405880c5134e0ef4045826481632cc405840d9806e000c0bf8e1e816700dc00180b301b226e41d2808914b6037c0af8b31041234ac087810d14f620a442f819105c206ac72c40df874a155c53b84ed16ba015c22089b880af05e403b887110ea015c3ee40d9806e000c1d282c318d618c40628ae702560e940458d9a809f00bc16183a505ba0f2c027405780ae044c41781ab10c102ce6b880378e2a00dc4d08037018a284c518817f01a900de38a803714ce274c0bd80c501aa274a01bc037136203140c58b0b004602744df8b3116e6274204ec18b059200ec5b989d102be1a7409a40378006034c28b85130302155c06280371a4602744fc803f031605c437c8a6905760b345298a6304120ea470486f118da2994279829d088e13b43fc88510a9621d46a9856910ae033433e409d830233a42db85e90b3a062c3f281b1040a31fa01bc1811226243c530859b19d2)) (q (ReplayFast.packedGroup 6 0x1e00880070586003400784051285004e0038d71001e00344c28271000d00466b88006801f30d4006801500262514007853719c6262c15f8011073205e428f8c6a8023003400a801107061a92007c015002600344c38945005e003c6bc898a801f004c0068015130e2514646895501c6003a009c00d0026338c00c893f000e0b0464d863115ce06447428c31000224d40488cb48033004c29b802f19361e0c69c4013801a006449e80130032003412d893d193618cc160827280330aa4003400d9702003200bc017085217e4237846d0a060ec424e401789ba137c238401382da24fa007c945005e014c4c34007801e34fc003400f801a257c0078965002625846ed800880270b0c006800904b632e4336863301ce18ec309863d052631dc4a3400f986a001e0068937000e00344b2843d0011001e003800d126e003400a896705820024017800f12c20044010839d0d4a1b2c4048cb4802300bc29682db0f061b72007c2b5066e0f941d48018800f00344af8015000d00360078d3f0012004400682c3002e003c016801b199a004a00dc2c3004226a4521839d0d4a0b0c16d863115ce05e434683b91486171444b8e6b13e6039c0a58a1e802700cc0098e6b16460b6c651813b03e618cc318815316b22b9c2eb8bbf0ff62e9444f400d801e00c41d4801b06b20024042800f0752005c010802d074a00345d38bf88037003c1d4801700420024008802d058632d41788d5b010a0e9400d4017801200b400b82f1058632d200bc66f001d004600780230012007400f80150042024c24c802d002a004465a82f101120d2c5928bf508a20d9c523810f0132005c1528025012a2892012c281080209ea00fc00f0012005400e801e804700740078009002a004416d863115ce008c4d285c507ea2efa011c68d077200b465a82f10dbe05e471c401f802200b41d6852d00850076671800e803322647158020801f006400e8a37057e0024016800f1476333405a82da803b0064004802d0112288c161800f1476333400e8a39147a0f7c00680e7178e008405a82de801f30d4007401b892e1f5a007c009001e37944d1400f801e2944004802d1bca233c469801b14760b0c36f805d0d19006e0078021001200b400a8a3d058202c46d6401185820afc522400f8022002400a82c3001e006a008c009002200b4011802d05860074666801e8047363451d401f8036001406b89a68023002404283ab04b2046c008811e8037006c4d5400d8586320c67e800d177d007621082c1193618dc321846b0c622b9c0168ccd006639ac591801319462efc05181f30332065c3c340199bca0022008c0e7016e33f2007c195006601f46478033005a339403e800d8652373c2de400992b200340048d3f142900360068015133a00ac03f400d97762872004c00912b1001e49b8085001a25844b382c1073e32340038946801b259c0cf8195085a1ab465e4009815e36243198b5900660b0c3188ae7001200540068a1b00f6039c31a85a90c760e7c1a58075142e32344f68333001e0f7c5e380210f4601341ae400f802a286c6c48633191a27b41998b59001a18c4161828d1a5a0a6c5e28673007a1d72006c1411339002616180331b1218c45738376800f002416e8633000e019a004c2dd0c662d644518390800b155c24880088007000c002800d0102284a002c715000600340078005001e00bc36f83cb199d003e001800d1342057c062840b01a900160af808901e6267a001c00d000a000c38a899c800700ec00184950022001401e800d0112003c5d1899f1142269c4d482c305b63334318800115ce01ec05380e7132e1814381400f8022000c00680050032125401e80eb045201040074019934e26a44d182c308060b6a008c00d000a1c544d04005800600f40088811001a284c16180651436006416d863316b219642ee826b00d201ac0688b3300b2064c00280e502e900660328cb90c6603141fe8b5906050046001803d1022003400c801d000600f401782c30212004200ec003007a20440178e1b14610066001803d001a28bc1618019002a009406b4019801a28bc21e8a48802300bc16180f91bd632d2006c019001a2e8c0018011003a02246a08045135d00760068ba3003226c40368019001a2e8c4d8801100060054104801f176d00460068003007a004400e80610929007600c8003002a35c45db4011801a2e8c00c89b100da004400c800d174626c4001803d075a00545db866f04b214c400e805502e20b3453181e7044e151414e82750b22016c2698d4d16a5004600c802314a60b24532801114d20c1c2e040238032294c164800d174600a44d840198032003400180eb0046015c027820916e22cc414180c3021e043401a84e707fe0fe41f080510195013e02f8003009e125c5b18230809f2e8c0448493009d017e00a83ef17460f040274057804600640068ba3000600f41d6866f04b214c403082f1092a015c00e805501ce0b0c0d040558232015408d404381ba32d2011c0631a82018c00c800d1746062c00189bf00462754216804319c6124c4e7806f13ad010e0068ba3003226fc455800301d6274c24b80f100be0cdc5b680c50086120c04e4023801a2e8c00c89bf002a274c5858023013901be59386231759018e00c800d1746062c001803d13a201845b989d280c3) (q (ReplayFast.packedGroup 6 0x1e0008005000601fc03a8811030a023c5b1800c800700140008043000e000c0028001003e0102003c001000a010c0458003000e0102002c015000a002c02b80090106007c03940099b96002a002c00b1a7e003c00f8053000a323401b83331a5a0a7414d8017084e05f40048011009e0e8428b8bef0cae197400d8360801300240a58012802f003c005801f00d9003e03b80170006002c0028d3f00460bdc696829b053a32340188333001e109c0be801100422fbc31f801880230b5424885450ce600445bb400f80ee005c001827d004d00160028033003a003c002800b003f00b40c18dd30c3616b45e88df5198d003e028806d06b6014a002c01d001e000c02e805f0046096c16683310009003e00e8003001d001603b800503760082007c05d00be008c01382cd05ee0cc4007401d9a7e002a009c17d0025006e2ed8ae703161f940668cd68027062c00940198a2e2df2005c00b0032006c02b806d005634242db859d0fca16bc5738033031601e41158c1d00a2060462b81210df2015402d805900020094370804d017602e42fe8c8d07be17d432a80370bd60f6c06681c30fed006e0058019000f00ac00d808d000e01bc0bd8c110316303c5b286e11b3e01c41098c030b6e0bcc17c80bb0172018c1488121024616740538173040e00d200dc02b006605fc5d288e90b660ee42d48b150296007a00cc00b0036022400c8047010a00b4019817d031600741dc801f0296012c20485a70b56169403086130bd22b9c5ed81ad00f223bc033401f805a33e425582f1016e2b9200ec089084e05f421a400b8052000c00b8073003e02140178d090b5e2b9c2db859d0bd2197c0c0801d031605c43f28c57059a002c090805f00f2323401880cd01d21eb45bf818f036100a6001807a804b00ac5de815106f5004e0d785e50bc6179c2ee8ae70b522bac6634011828e2d4a007c3bd084e0242006ce3d0a6638e2000c011001a003c0098065069600041678003010a00945ed861310220ebc014400d80260194008834b00020b3c23384c1002e00ac1098bb90b7a16fc5ac8621114639a40068c210e2600fc462890113d9005e001805c8027003c61a80030022020400c4011802e0044001800f002600bc1678195004a148c20480b70296185200bc003001e0044009816f0872000402f80170075004e0018011001e00040298051008a012402e802b032a30742df8621184201540368831009a029c1e280370026013a014c02b1751003e0078065002200a4001803900e6378c037403980ca0044000803907260cc417b825b0842063424482950bc21844289851717b6008400f8259030603b410d40398076378c02f4029801e019400880010006014402b805d018e01b2007c0290006003c70c80810021003e02b801b00b2016c007805c805301b404980188003000461a8038800300e4032801100d2096c00182cf005206446f180730842060c6468031066631dc04385bd0c2201f40008dd2805301bc01c8065002201a4167825b084201dc5ed86110bee0ccc01440778006007a034c06d00060dbc02e805717ca16f42e086590bd2190c0be819108422bbc2218d45036232ac2e48504802f00bc12d8191059e2f9441885bd0b82184c3218269002e2f2201cc077007e01dc00182cf00da025401c8b8501c600a201cc085003e01a415a803880533234014409580ee01b4049ce3500dd001600a80048123096c0554087859e1fba040c01b1bc601ea03bc003002201ec00d8bdb0c22096c1678c8d00ee0ccc604401785e60be400b403980560cdc1d488991751009670c801e8023004404a8081010e009413680690006008c5f285bd0b8216fc30986430b5230d4031805302922bbc06d802d0a06099c1348093198d009601280690006008c01c85bd0b7e184c2d4862119e2014c0488d92812b0044033409387760efc5ef83d8812300b463140119a7e0042003c007123d023600389208117001c4ea4089800e274a043c00712250206003890e80ff001c492407b800e24ea03bc007133501d6003892680e7001c4bf4071800e2a1a037c007146101b60038a1280d7001c5194069800e28aa033c0071399018e0038aa480c3001c4e7405f800e25ea02ec00712d9016e00388f480b3001c47c4057800e299a02ac00714a5014e0038a6080a3001c531404f800e29aa026c00714c9012600388f6808b001c47d4043800e29a2020c007130100f60038aa68077001c5164037800e27e201ac007140d00c6003894a8053001c4f84027800e25f2012c0071501008e00389788043001c4c1401f800e257200ec0071121006e00389b08033001c4d040118022000c0428007000624ec01988a9115600644e789a1160a06442df8621184226c44df80a713360cd400980db13ae0f144e94019800e000c49d8033059e22ac1d489b1005a268400c84b7016e052c08b811f047203ec6718d0d0d3a274a00cc00700662684252804880270e6c0134011800e0044551800312f228ac0a884b7005a2982008c46700222e8c61a819f032a0a3424a88448023001c4e889a1000624ec0a884b7005a26c2006c03f142d001e00180068013060c6dd812705c604e2003c007001235c4006400f806e2ef2006c011001a003a008cc35001a001c0048015127200fc4b9400f92e2001e0038d3f0025) (ReplayFast.packedGroup 0 0x1000a01ac0218003186a022c0038d970079))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19510 : (runProg 6 (evenMask 217) (s19510,get4 s19510 0) p19510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h36 h38 h44 h56 h71 h74 h78 h80 h82 h85 h88 h94 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u90 := (R u94 (R u82 (R u74 Z1350 74) 82) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s19510 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5313,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1430 91),Z7368,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2679,Z3593⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z5966,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨Z1817,(R Z7770 u104 104),Z1817,Z1817⟩,Z2853,Z3866⟩,⟨⟨(R u80 Z808 80),(R Z6561 u98 98),(R u80 Z808 80),(R u80 Z808 80)⟩,(R (R Z2164 u98 98) u108 108),(R u57 Z3112 57),(R Z4240 u56 56)⟩,⟨⟨Z1111,(R Z6861 u104 104),Z1111,Z1111⟩,Z2415,Z3304,Z4664⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5370,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1553,(R (R Z7652 u88 88) u104 104),Z1553,Z1553⟩,(R u37 Z2703 37),Z3645⟩,⟨⟨Z512,(R Z6056 u88 88),Z512,Z512⟩,⟨(R u101 Z1894 101),(R Z7803 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2931 121),(R (R Z3978 u8 8) u78 78)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z6620 u104 104),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u44 Z2229 44),Z3187,(R Z4408 u56 56)⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R Z6974 u88 88) u104 104),(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,(R u44 Z2447 44),Z3339,Z4724⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5508,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1592 91),(R Z7678 u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2776 u38 38) u56 56),Z3750⟩,⟨⟨(R u74 Z593 74),Z6283,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u37 Z1961 37),Z7837,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2950 57),(R (R Z4034 u8 8) u56 56)⟩,⟨⟨(R u91 Z967 91),Z6727,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z2316 101),Z3239,Z4536⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z7003,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R Z2563 u18 18),Z3388,(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5747 u56 56),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7742 u98 98) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2803,Z3817⟩,⟨⟨Z670,(R Z6485 u88 88),Z670,Z670⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R u57 (R u27 Z3015 27) 57),(R Z4146 u78 78)⟩,⟨⟨Z1035,(R Z6824 u88 88),Z1035,Z1035⟩,(R Z2353 u38 38),Z3271,(R Z4578 u36 36)⟩,⟨⟨(R u91 Z1393 91),Z7026,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2630,Z3525,(R Z4901 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5340 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1467 21),(R Z7375 u104 104),(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2685,Z3615⟩,⟨⟨(R Z429 u10 10),(R Z5990 u98 98),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z7774 u104 104),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,Z2857,Z3875⟩,⟨⟨(R u80 Z812 80),(R Z6572 u104 104),(R u80 Z812 80),(R u80 Z812 80)⟩,Z2207,(R u121 Z3136 121),Z4272⟩,⟨⟨Z1148,Z6875,Z1148,Z1148⟩,Z2429,Z3309,Z4672⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z5399 u56 56),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u27 Z1560 27),(R Z7659 u88 88),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u37 Z2712 37),Z3663⟩,⟨⟨(R u91 Z544 91),(R Z6070 u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u101 Z1898 101),(R Z7807 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2936 121),(R Z3990 u8 8)⟩,⟨⟨(R u65 Z872 65),(R Z6625 u104 104),(R u65 Z872 65),(R u65 Z872 65)⟩,(R u44 Z2236 44),Z3196,(R (R Z4432 u36 36) u90 90)⟩,⟨⟨Z1206,(R Z6979 u88 88),Z1206,Z1206⟩,(R u80 Z2465 80),Z3353,Z4732⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5550 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1606,(R Z7682 u88 88),Z1606,Z1606⟩,Z2790,Z3776⟩,⟨⟨(R u74 Z605 74),(R (R Z6461 u88 88) u104 104),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z7846,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R u57 Z2954 57),(R Z4048 u8 8)⟩,⟨⟨(R u91 Z982 91),(R Z6769 u98 98),(R u91 Z982 91),(R u91 Z982 91)⟩,Z2325,Z3247,Z4544⟩,⟨⟨(R u91 Z1378 91),Z7007,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u82 Z2574 82),Z3434,(R (R Z4861 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5767 u36 36),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7746 u98 98) u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2824,Z3824⟩,⟨⟨(R u7 Z735 7),(R Z6491 u88 88),(R u7 Z735 7),(R u7 Z735 7)⟩,(R u121 Z2100 121),(R u121 (R u91 Z3041 91) 121),(R Z4162 u78 78)⟩,⟨⟨(R u21 Z1046 21),(R Z6828 u88 88),(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R Z2379 u78 78),Z3280,(R Z4588 u36 36)⟩,⟨⟨(R u27 Z1397 27),Z7035,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2642,Z3550,(R Z5020 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5351 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1499 u85 85),(R (R Z7643 u88 88) u98 98),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2690,Z3632⟩,⟨⟨(R u65 Z443 65),(R Z5999 u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u37 Z1880 37),Z7785,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2890,Z3882⟩,⟨⟨(R u80 Z822 80),(R Z6606 u104 104),(R u80 Z822 80),(R u80 Z822 80)⟩,(R Z2217 u108 108),Z3155,Z4304⟩,⟨⟨(R u7 Z1158 7),Z6881,(R u7 Z1158 7),(R u7 Z1158 7)⟩,Z2435,Z3313,Z4700⟩⟩,⟨⟨⟨Z88,Z5416,Z88,Z88⟩,⟨(R u27 Z1571 27),(R (R Z7664 u88 88) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u101 Z2732 101),Z3689⟩,⟨⟨(R u91 Z557 91),Z6090,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u101 Z1903 101),(R Z7811 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2940 121),(R Z4004 u8 8)⟩,⟨⟨(R (R u82 (R Z930 u66 66) 82) u90 90),Z6690,(R (R u82 (R Z930 u66 66) 82) u90 90),(R (R u82 (R Z930 u66 66) 82) u90 90)⟩,(R u37 Z2278 37),(R u94 Z3200 94),Z4472⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R Z6993 u98 98) u104 104),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u57 Z2490 57),Z3373,(R (R Z4795 u8 8) u56 56)⟩⟩,⟨⟨⟨Z175,(R Z5581 u56 56),Z175,Z175⟩,⟨(R Z1631 u16 16),(R Z7687 u88 88),(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2794,Z3787⟩,⟨⟨Z628,(R Z6470 u88 88),Z628,Z628⟩,(R u101 Z1995 101),(R u121 Z2974 121),(R Z4084 u36 36)⟩,⟨⟨Z1008,Z6775,Z1008,Z1008⟩,Z2335,Z3260,Z4552⟩,⟨⟨(R u91 Z1382 91),(R Z7012 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2588 u98 98),Z3451,(R (R Z4865 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),(R (R Z5783 u36 36) u56 56),(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨(R Z1787 u36 36),(R Z7757 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2831 u56 56),Z3835⟩,⟨⟨(R u7 Z744 7),(R Z6535 u98 98),(R u7 Z744 7),(R u7 Z744 7)⟩,Z2117,Z3096,Z4210⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z6845 u98 98),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,Z2385,Z3293,Z4612⟩,⟨⟨(R u27 Z1401 27),(R (R Z7335 u88 88) u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2649,Z3568,(R Z5077 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5361,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u94 (R (R Z1549 u78 78) u90 90) 94),(R (R Z7648 u88 88) u98 98),(R u94 (R (R Z1549 u78 78) u90 90) 94),(R u94 (R (R Z1549 u78 78) u90 90) 94)⟩,Z2695,Z3639⟩,⟨⟨(R (R u74 (R Z507 u66 66) 74) u78 78),Z6021,(R (R u74 (R Z507 u66 66) 74) u78 78),(R (R u74 (R Z507 u66 66) 74) u78 78)⟩,⟨(R u101 Z1890 101),Z7790,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R Z2910 u88 88) u104 104),Z3907⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R Z6611 u104 104),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,Z2222,Z3175,(R Z4384 u36 36)⟩,⟨⟨(R u7 Z1168 7),(R Z6922 u98 98),(R u7 Z1168 7),(R u7 Z1168 7)⟩,(R u44 Z2440 44),Z3317,(R Z4714 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5465 u36 36),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z1585 91),(R Z7674 u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2753,Z3696⟩,⟨⟨(R u44 Z574 44),(R Z6246 u88 88),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u101 Z1941 101),(R Z7817 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2944 121),(R (R Z4012 u8 8) u36 36)⟩,⟨⟨(R (R u82 (R Z935 u66 66) 82) u90 90),(R Z6721 u98 98),(R (R u82 (R Z935 u66 66) 82) u90 90),(R (R u82 (R Z935 u66 66) 82) u90 90)⟩,(R u101 Z2307 101),Z3211,(R Z4516 u36 36)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z6998 u98 98),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2541,Z3380,(R (R Z4822 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z5714 u36 36),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u94 (R u80 Z1648 80) 94),(R Z7737 u98 98),(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,Z2798,Z3811⟩,⟨⟨(R Z665 u78 78),(R Z6475 u88 88),(R Z665 u78 78),(R Z665 u78 78)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u121 Z2980 121),Z4112⟩,⟨⟨(R u82 Z1019 82),(R (R Z6819 u88 88) u98 98),(R u82 Z1019 82),(R u82 Z1019 82)⟩,Z2345,Z3265,(R Z4568 u36 36)⟩,⟨⟨(R u91 Z1387 91),Z7022,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2618,Z3512,(R Z4886 u8 8)⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R Z5857 u56 56),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1812,(R Z7764 u98 98),Z1812,Z1812⟩,Z2840,Z3859⟩,⟨⟨(R u80 Z754 80),(R (R Z6539 u98 98) u104 104),(R u80 Z754 80),(R u80 Z754 80)⟩,(R u44 Z2131 44),(R Z3102 u108 108),Z4218⟩,⟨⟨Z1095,(R Z6857 u104 104),Z1095,Z1095⟩,Z2403,Z3299,Z4656⟩,⟨⟨(R u91 Z1425 91),(R (R Z7354 u98 98) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2674,Z3575,(R (R Z5174 u56 56) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5334,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1446 u90 90),(R Z7371 u104 104),(R Z1446 u90 90),(R Z1446 u90 90)⟩,Z2680,Z3595⟩,⟨⟨(R u80 Z390 80),Z5968,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1854,(R Z7771 u104 104),Z1854,Z1854⟩,Z2854,Z3868⟩,⟨⟨(R u80 Z809 80),(R Z6562 u98 98),(R u80 Z809 80),(R u80 Z809 80)⟩,Z2170,(R u57 Z3117 57),Z4242⟩,⟨⟨(R u94 (R u82 Z1138 82) 94),(R Z6862 u104 104),(R u94 (R u82 Z1138 82) 94),(R u94 (R u82 Z1138 82) 94)⟩,Z2416,Z3305,Z4666⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5371,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1554 27),(R Z7654 u88 88),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u37 Z2706 37),Z3649⟩,⟨⟨(R u27 Z518 27),(R Z6062 u98 98),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u101 Z1895 101),(R Z7804 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2932 121),(R (R Z3980 u8 8) u78 78)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z6621 u104 104),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u44 Z2230 44),Z3192,Z4412⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R Z6976 u88 88),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,Z2449,Z3341,Z4726⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5511 u36 36) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1596 91),(R Z7679 u88 88),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z2777 u38 38) u56 56),Z3756⟩,⟨⟨(R u80 Z596 80),(R (R Z6454 u88 88) u98 98),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z7840,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,(R u57 Z2951 57),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u91 Z971 91),Z6728,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z2317 101),Z3240,(R Z4538 u56 56)⟩,⟨⟨(R (R (R Z1328 u10 10) u18 18) u30 30),Z7004,(R (R (R Z1328 u10 10) u18 18) u30 30),(R (R (R Z1328 u10 10) u18 18) u30 30)⟩,(R Z2565 u18 18),Z3390,(R Z4856 u8 8)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5760 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7743 u98 98) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2804,Z3818⟩,⟨⟨Z680,(R Z6486 u88 88),Z680,Z680⟩,(R u57 Z2067 57),(R u121 (R u91 Z3029 91) 121),(R Z4148 u78 78)⟩,⟨⟨(R Z1040 u88 88),(R Z6825 u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2367,Z3274,(R Z4580 u36 36)⟩,⟨⟨Z1394,Z7028,Z1394,Z1394⟩,Z2632,Z3545,(R Z4902 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5341 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1470 u30 30),(R Z7376 u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2686,Z3616⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5994,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7775 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2858,Z3879⟩,⟨⟨(R u80 Z813 80),Z6580,(R u80 Z813 80),(R u80 Z813 80)⟩,Z2209,(R u121 Z3142 121),(R Z4276 u36 36)⟩,⟨⟨(R u21 (R u7 Z1151 7) 21),Z6876,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,Z2430,Z3310,(R Z4680 u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5404 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z1565 27),(R (R Z7661 u88 88) u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u37 Z2714 37),Z3665⟩,⟨⟨(R u91 Z548 91),(R Z6072 u104 104),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u101 Z1899 101),(R Z7808 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2937 121),(R Z3994 u8 8)⟩,⟨⟨(R u82 Z910 82),(R Z6626 u104 104),(R u82 Z910 82),(R u82 Z910 82)⟩,(R u44 Z2239 44),(R u94 Z3197 94),(R (R Z4456 u56 56) u90 90)⟩,⟨⟨Z1212,(R Z6980 u88 88),Z1212,Z1212⟩,(R u80 Z2471 80),Z3357,(R (R Z4754 u8 8) u78 78)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5555 u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z7684 u88 88),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,Z2791,Z3780⟩,⟨⟨(R u80 Z608 80),(R (R Z6462 u88 88) u104 104),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u37 Z1972 37),Z7847,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2955 57),(R Z4050 u78 78)⟩,⟨⟨Z989,(R Z6771 u104 104),Z989,Z989⟩,Z2329,Z3251,Z4546⟩,⟨⟨(R u91 Z1379 91),Z7008,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2578,Z3441,(R (R Z4862 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z5770 u36 36) u56 56),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1737 u38 38),(R (R Z7747 u98 98) u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2827 u56 56),Z3825⟩,⟨⟨(R u7 Z738 7),(R Z6492 u88 88),(R u7 Z738 7),(R u7 Z738 7)⟩,(R u121 Z2102 121),Z3052,(R Z4164 u78 78)⟩,⟨⟨(R u21 Z1051 21),(R Z6839 u98 98),(R u21 Z1051 21),(R u21 Z1051 21)⟩,(R Z2380 u78 78),Z3283,Z4592⟩,⟨⟨(R u27 Z1398 27),Z7036,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2644,Z3563,(R Z5038 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5352,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u94 Z1541 94),(R (R (R Z7644 u88 88) u98 98) u104 104),(R u94 Z1541 94),(R u94 Z1541 94)⟩,Z2691,Z3633⟩,⟨⟨(R u65 Z447 65),Z6014,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u37 Z1885 37),Z7786,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2896,Z3886⟩,⟨⟨(R u80 Z823 80),(R Z6607 u104 104),(R u80 Z823 80),(R u80 Z823 80)⟩,(R Z2219 u108 108),Z3158,Z4308⟩,⟨⟨(R u21 (R u7 Z1162 7) 21),Z6882,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,(R u44 Z2436 44),Z3314,Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5461,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z1572 27),(R (R Z7665 u88 88) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u101 Z2734 101),Z3690⟩,⟨⟨(R u91 Z558 91),Z6093,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u101 Z1904 101),(R Z7814 u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2941 121),(R Z4006 u8 8)⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z6692,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,(R u37 Z2285 37),Z3201,(R Z4476 u36 36)⟩,⟨⟨Z1254,(R Z6995 u98 98),Z1254,Z1254⟩,(R u121 Z2516 121),Z3375,(R (R Z4803 u8 8) u36 36)⟩⟩,⟨⟨⟨Z184,(R (R Z5616 u36 36) u90 90),Z184,Z184⟩,⟨(R u94 (R u80 Z1635 80) 94),(R (R Z7733 u98 98) u104 104),(R u94 (R u80 Z1635 80) 94),(R u94 (R u80 Z1635 80) 94)⟩,Z2795,Z3789⟩,⟨⟨Z634,(R Z6471 u88 88),Z634,Z634⟩,(R u101 Z1996 101),(R u121 Z2975 121),Z4088⟩,⟨⟨(R Z1011 u18 18),Z6776,(R Z1011 u18 18),(R Z1011 u18 18)⟩,Z2336,Z3262,(R Z4556 u36 36)⟩,⟨⟨(R u91 Z1383 91),(R Z7013 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2594,Z3463,(R (R Z4866 u8 8) u36 36)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z5787 u36 36),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1788 u36 36),(R Z7760 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2834,Z3839⟩,⟨⟨(R Z747 u16 16),(R Z6536 u98 98),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u44 Z2119 44),(R Z3099 u108 108),Z4212⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z6846 u98 98),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2388,Z3294,(R Z4636 u56 56)⟩,⟨⟨(R u27 Z1402 27),(R Z7340 u88 88),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2651,Z3570,(R Z5085 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5362,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 (R Z1550 u78 78) 94),(R (R Z7649 u88 88) u98 98),(R u94 (R Z1550 u78 78) 94),(R u94 (R Z1550 u78 78) 94)⟩,Z2696,Z3641⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u90 90),Z6022,(R (R u74 (R Z509 u66 66) 74) u90 90),(R (R u74 (R Z509 u66 66) 74) u90 90)⟩,⟨(R u101 Z1891 101),Z7793,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z2911 u88 88) u104 104),Z3927⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z6614 u104 104),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,(R u44 Z2224 44),Z3179,Z4396⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z6924 u104 104),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,(R u44 Z2441 44),Z3322,(R Z4716 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5503 u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z1586 91),(R Z7675 u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2758,Z3743⟩,⟨⟨(R u44 Z585 44),(R Z6261 u104 104),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1958,Z7834,Z1958,Z1958⟩,(R u121 Z2945 121),(R Z4022 u8 8)⟩,⟨⟨(R u27 Z941 27),(R Z6723 u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z2310 101),Z3219,Z4524⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z6999 u98 98),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2547,Z3382,(R (R (R Z4828 u8 8) u36 36) u90 90)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z5715 u36 36),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7738 u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2800,Z3813⟩,⟨⟨(R Z666 u78 78),(R Z6476 u88 88),(R Z666 u78 78),(R Z666 u78 78)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R u57 (R u27 Z3003 27) 57),(R Z4122 u78 78)⟩,⟨⟨(R u82 Z1029 82),(R Z6820 u88 88),(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z2348,Z3267,(R Z4572 u36 36)⟩,⟨⟨(R u91 Z1389 91),Z7023,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2619,Z3517,(R (R Z4894 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z5863 u56 56),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1813,(R Z7766 u98 98),Z1813,Z1813⟩,Z2841,Z3860⟩,⟨⟨(R u80 Z757 80),(R (R Z6540 u98 98) u104 104),(R u80 Z757 80),(R u80 Z757 80)⟩,Z2134,(R Z3103 u108 108),Z4222⟩,⟨⟨(R u21 Z1098 21),(R Z6858 u104 104),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2406,Z3301,(R Z4658 u56 56)⟩,⟨⟨(R u91 Z1427 91),(R Z7359 u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2675,Z3577,(R (R Z5187 u56 56) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5335,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1447,(R Z7372 u104 104),Z1447,Z1447⟩,Z2681,Z3613⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),(R Z5982 u88 88),(R (R (R Z402 u71 71) u88 88) u104 104),(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z7772 u104 104),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2855,Z3873⟩,⟨⟨(R u80 Z810 80),(R Z6566 u98 98),(R u80 Z810 80),(R u80 Z810 80)⟩,(R u44 Z2175 44),(R u57 Z3118 57),Z4244⟩,⟨⟨(R u94 (R u82 Z1139 82) 94),Z6871,(R u94 (R u82 Z1139 82) 94),(R u94 (R u82 Z1139 82) 94)⟩,Z2418,Z3307,Z4668⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1558 27),(R Z7655 u88 88),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u37 Z2708 37),Z3651⟩,⟨⟨(R u27 Z522 27),Z6066,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u101 Z1896 101),(R Z7805 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2934 121),(R Z3982 u8 8)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z6622 u104 104),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u44 Z2233 44),(R u94 Z3193 94),Z4416⟩,⟨⟨Z1202,(R Z6977 u88 88),Z1202,Z1202⟩,(R u44 Z2452 44),Z3351,Z4728⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5547 u36 36) u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1597 91),(R Z7680 u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2778 u38 38),Z3757⟩,⟨⟨(R u80 (R u74 Z602 74) 80),(R (R Z6456 u88 88) u98 98),(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨(R u37 Z1969 37),Z7842,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2952 57),(R Z4040 u8 8)⟩,⟨⟨(R u91 Z977 91),Z6729,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z2320 101),Z3245,(R Z4540 u56 56)⟩,⟨⟨(R (R Z1329 u18 18) u30 30),Z7005,(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,Z2568,Z3403,(R Z4857 u8 8)⟩⟩,⟨⟨⟨Z247,(R (R Z5764 u36 36) u56 56),Z247,Z247⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7744 u98 98) u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2805,Z3820⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R Z6489 u88 88),(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,(R u57 Z2076 57),(R u121 (R u91 Z3038 91) 121),(R (R Z4150 u36 36) u78 78)⟩,⟨⟨(R u21 Z1043 21),(R Z6826 u88 88),(R u21 Z1043 21),(R u21 Z1043 21)⟩,(R Z2377 u78 78),Z3276,(R Z4584 u36 36)⟩,⟨⟨(R u27 Z1395 27),Z7029,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2639,Z3546,(R Z4903 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5345 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u94 Z1476 94),Z7385,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2687,Z3619⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5997 u104 104),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z7783,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,Z2886,Z3880⟩,⟨⟨(R u80 Z820 80),Z6584,(R u80 Z820 80),(R u80 Z820 80)⟩,Z2211,(R u121 Z3143 121),(R Z4300 u56 56)⟩,⟨⟨(R u21 Z1152 21),Z6878,(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2432,Z3311,Z4688⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5408 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z1566 27),(R (R Z7662 u88 88) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3666⟩,⟨⟨(R u91 Z550 91),Z6086,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u101 Z1901 101),(R Z7809 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2938 121),(R Z3995 u8 8)⟩,⟨⟨(R u82 Z913 82),(R Z6627 u104 104),(R u82 Z913 82),(R u82 Z913 82)⟩,(R u44 Z2242 44),Z3198,(R Z4460 u90 90)⟩,⟨⟨(R Z1222 u8 8),(R Z6981 u88 88),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u80 Z2477 80),Z3359,(R (R (R Z4755 u8 8) u78 78) u90 90)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5568 u56 56),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1628 u30 30),(R Z7685 u88 88),(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2792,Z3784⟩,⟨⟨Z621,(R (R Z6464 u88 88) u104 104),Z621,Z621⟩,⟨(R u37 (R u7 Z1973 7) 37),Z7850,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R u57 Z2956 57),Z4054⟩,⟨⟨Z995,Z6773,Z995,Z995⟩,Z2332,Z3257,Z4548⟩,⟨⟨(R u91 Z1380 91),(R Z7010 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u82 Z2580 82),Z3443,(R (R Z4863 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z5773 u36 36),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1765,(R Z7754 u98 98),Z1765,Z1765⟩,(R Z2829 u56 56),Z3830⟩,⟨⟨(R u7 Z739 7),(R Z6533 u98 98),(R u7 Z739 7),(R u7 Z739 7)⟩,(R u121 Z2106 121),(R u44 Z3069 44),(R Z4180 u78 78)⟩,⟨⟨(R u21 Z1057 21),(R (R Z6840 u98 98) u104 104),(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R Z2381 u78 78),Z3291,Z4596⟩,⟨⟨(R u27 Z1399 27),(R (R Z7333 u88 88) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2646,Z3564,(R (R Z5075 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5356,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 (R (R Z1547 u78 78) u90 90) 94),(R (R Z7646 u88 88) u98 98),(R u94 (R (R Z1547 u78 78) u90 90) 94),(R u94 (R (R Z1547 u78 78) u90 90) 94)⟩,Z2692,Z3635⟩,⟨⟨(R u74 Z489 74),Z6016,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7787,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R (R Z2908 u88 88) u104 104),(R Z3895 u8 8)⟩,⟨⟨(R u80 (R Z824 u78 78) 80),(R Z6609 u104 104),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,(R Z2220 u108 108),Z3160,Z4314⟩,⟨⟨(R u21 (R u7 Z1164 7) 21),Z6883,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,Z2437,Z3315,(R Z4710 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5462,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1580 91),(R (R Z7666 u88 88) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 Z2738 101),Z3691⟩,⟨⟨Z560,Z6098,Z560,Z560⟩,⟨(R u101 Z1939 101),(R Z7815 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2942 121),(R Z4008 u8 8)⟩,⟨⟨(R (R u82 (R Z933 u66 66) 82) u90 90),Z6715,(R (R u82 (R Z933 u66 66) 82) u90 90),(R (R u82 (R Z933 u66 66) 82) u90 90)⟩,(R u37 Z2291 37),(R u94 Z3202 94),Z4488⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6996 u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u121 Z2529 121),Z3376,(R (R Z4809 u8 8) u56 56)⟩⟩,⟨⟨⟨Z185,(R Z5671 u36 36),Z185,Z185⟩,⟨(R u80 Z1642 80),(R Z7735 u98 98),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2796,Z3792⟩,⟨⟨(R Z640 u5 5),(R Z6473 u88 88),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u101 Z1998 101),(R u121 Z2977 121),Z4096⟩,⟨⟨(R Z1013 u18 18),Z6777,(R Z1013 u18 18),(R Z1013 u18 18)⟩,Z2341,Z3263,(R Z4560 u36 36)⟩,⟨⟨(R u91 Z1384 91),(R Z7014 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2600,Z3465,(R (R Z4867 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),(R Z5847 u56 56),(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨Z1799,(R Z7761 u98 98),Z1799,Z1799⟩,Z2837,Z3854⟩,⟨⟨(R u80 Z751 80),(R (R Z6537 u98 98) u104 104),(R u80 Z751 80),(R u80 Z751 80)⟩,Z2122,Z3100,(R Z4214 u36 36)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6852,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2392,Z3295,Z4640⟩,⟨⟨(R u27 Z1403 27),(R Z7342 u88 88),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2656,Z3572,(R (R Z5111 u56 56) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5363 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 (R (R Z1551 u78 78) u90 90) 94),(R (R Z7650 u88 88) u98 98),(R u94 (R (R Z1551 u78 78) u90 90) 94),(R u94 (R (R Z1551 u78 78) u90 90) 94)⟩,Z2699,Z3642⟩,⟨⟨(R (R (R u74 (R Z510 u66 66) 74) u78 78) u90 90),(R Z6054 u88 88),(R (R (R u74 (R Z510 u66 66) 74) u78 78) u90 90),(R (R (R u74 (R Z510 u66 66) 74) u78 78) u90 90)⟩,⟨(R u101 Z1892 101),Z7795,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2929 57),(R Z3974 u8 8)⟩,⟨⟨(R u80 Z828 80),(R Z6618 u104 104),(R u80 Z828 80),(R u80 Z828 80)⟩,(R u44 Z2226 44),(R Z3180 u30 30),(R Z4406 u56 56)⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R (R Z6972 u88 88) u98 98),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,Z2443,Z3326,(R Z4720 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5506,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1590 91),(R Z7676 u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2771,Z3746⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R Z6262 u104 104),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u37 Z1959 37),Z7835,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2947 57),(R Z4024 u8 8)⟩,⟨⟨(R u27 Z945 27),Z6725,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z2311 101),Z3233,Z4526⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7000 u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2553,Z3384,(R (R Z4839 u8 8) u36 36)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z5716 u36 36),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7739 u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2801,Z3814⟩,⟨⟨(R Z668 u78 78),(R Z6478 u88 88),(R Z668 u78 78),(R Z668 u78 78)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u57 (R u27 Z3012 27) 57),(R Z4134 u78 78)⟩,⟨⟨(R u82 Z1030 82),(R (R Z6821 u88 88) u104 104),(R u82 Z1030 82),(R u82 Z1030 82)⟩,(R Z2350 u38 38),Z3268,(R (R Z4575 u36 36) u56 56)⟩,⟨⟨(R u91 Z1390 91),Z7024,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2621,Z3519,(R (R Z4898 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z5907 u88 88),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1814,(R Z7767 u98 98),Z1814,Z1814⟩,Z2842,Z3861⟩,⟨⟨(R u80 Z760 80),(R Z6550 u98 98),(R u80 Z760 80),(R u80 Z760 80)⟩,(R u74 Z2150 74),Z3105,Z4226⟩,⟨⟨(R u21 Z1099 21),(R Z6859 u104 104),(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2411,Z3302,(R Z4660 u56 56)⟩,⟨⟨(R u91 Z1428 91),(R Z7360 u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2677,Z3579,(R (R Z5188 u56 56) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5337,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1461 21),(R Z7374 u104 104),(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2684,Z3614⟩,⟨⟨Z406,(R Z5984 u88 88),Z406,Z406⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z7773 u104 104),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,Z2856,Z3874⟩,⟨⟨(R u80 Z811 80),(R Z6570 u104 104),(R u80 Z811 80),(R u80 Z811 80)⟩,(R u44 Z2179 44),(R u121 Z3132 121),(R Z4263 u90 90)⟩,⟨⟨(R u82 Z1140 82),Z6872,(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2427,Z3308,Z4670⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5378 u36 36) u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1559 27),(R Z7656 u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3661⟩,⟨⟨(R u27 Z531 27),Z6068,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u101 Z1897 101),(R Z7806 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2935 121),(R Z3984 u8 8)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z6624 u104 104),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u44 Z2235 44),Z3195,(R Z4428 u90 90)⟩,⟨⟨Z1203,(R Z6978 u88 88),Z1203,Z1203⟩,Z2464,Z3352,Z4730⟩⟩,⟨⟨⟨Z141,(R Z5548 u36 36),Z141,Z141⟩,⟨(R u91 Z1598 91),(R Z7681 u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2781,Z3763⟩,⟨⟨(R u80 (R u74 Z603 74) 80),(R Z6458 u88 88),(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨(R u37 Z1970 37),Z7843,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2953 57),(R Z4044 u8 8)⟩,⟨⟨(R u91 Z980 91),(R Z6767 u88 88),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z2322 101),Z3246,Z4542⟩,⟨⟨(R u27 Z1377 27),Z7006,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u82 Z2571 82),Z3432,(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z5765 u36 36),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7745 u98 98) u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2806,Z3823⟩,⟨⟨Z724,(R Z6490 u88 88),Z724,Z724⟩,(R u121 Z2093 121),(R u121 (R u91 Z3040 91) 121),(R (R Z4152 u36 36) u78 78)⟩,⟨⟨(R u21 Z1044 21),(R Z6827 u88 88),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R Z2378 u78 78),Z3277,(R Z4586 u36 36)⟩,⟨⟨(R u27 Z1396 27),Z7033,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2641,Z3547,(R (R Z5017 u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5349 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u94 Z1483 94),Z7392,(R u94 Z1483 94),(R u94 Z1483 94)⟩,Z2688,Z3620⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5998 u104 104),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u37 Z1879 37),Z7784,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2887,Z3881⟩,⟨⟨(R u80 Z821 80),(R Z6605 u104 104),(R u80 Z821 80),(R u80 Z821 80)⟩,Z2214,(R u121 Z3144 121),Z4303⟩,⟨⟨(R u7 Z1154 7),Z6880,(R u7 Z1154 7),(R u7 Z1154 7)⟩,Z2434,Z3312,(R Z4696 u56 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5412 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z1570 27),(R (R Z7663 u88 88) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 Z2729 101),Z3670⟩,⟨⟨(R u91 Z554 91),Z6088,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u101 Z1902 101),(R Z7810 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2939 121),(R Z3996 u8 8)⟩,⟨⟨(R u82 Z922 82),Z6680,(R u82 Z922 82),(R u82 Z922 82)⟩,Z2276,(R u94 Z3199 94),(R Z4464 u90 90)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R Z6992 u98 98),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R (R Z2482 u104 104) u108 108),Z3372,(R (R Z4789 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5577 u56 56),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1629 u16 16) u30 30),(R Z7686 u88 88),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,Z2793,Z3786⟩,⟨⟨Z622,(R Z6469 u88 88),Z622,Z622⟩,⟨(R u37 (R u7 Z1974 7) 37),Z7852,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u121 Z2973 121),Z4080⟩,⟨⟨Z996,Z6774,Z996,Z996⟩,Z2333,Z3259,Z4550⟩,⟨⟨(R u91 Z1381 91),(R Z7011 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u82 Z2585 82),Z3449,(R (R (R Z4864 u8 8) u36 36) u56 56)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R (R Z5779 u36 36) u56 56),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨(R Z1786 u36 36),(R Z7756 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z2830 u56 56),Z3833⟩,⟨⟨(R u7 Z742 7),(R Z6534 u98 98),(R u7 Z742 7),(R u7 Z742 7)⟩,(R u121 Z2109 121),Z3074,(R Z4184 u78 78)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z6843 u98 98),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2382,Z3292,(R Z4608 u56 56)⟩,⟨⟨(R u27 Z1400 27),(R Z7334 u88 88),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2647,Z3566,(R Z5076 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5360,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 (R Z1548 u90 90) 94),(R (R Z7647 u88 88) u98 98),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,Z2693,Z3637⟩,⟨⟨(R (R (R u74 (R Z506 u66 66) 74) u78 78) u90 90),Z6018,(R (R (R u74 (R Z506 u66 66) 74) u78 78) u90 90),(R (R (R u74 (R Z506 u66 66) 74) u78 78) u90 90)⟩,⟨(R u101 Z1889 101),Z7788,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R Z2909 u88 88) u104 104),(R Z3903 u78 78)⟩,⟨⟨(R u80 (R Z825 u78 78) 80),(R Z6610 u104 104),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,(R Z2221 u108 108),Z3172,Z4380⟩,⟨⟨(R u7 Z1167 7),(R Z6920 u88 88),(R u7 Z1167 7),(R u7 Z1167 7)⟩,Z2438,Z3316,(R Z4712 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5463,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z1584 91),(R Z7673 u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2740 101),Z3694⟩,⟨⟨Z565,Z6100,Z565,Z565⟩,⟨(R u101 Z1940 101),(R Z7816 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2943 121),(R (R Z4010 u8 8) u36 36)⟩,⟨⟨(R (R u82 (R Z934 u66 66) 82) u90 90),(R Z6719 u88 88),(R (R u82 (R Z934 u66 66) 82) u90 90),(R (R u82 (R Z934 u66 66) 82) u90 90)⟩,(R u101 Z2304 101),(R u94 Z3204 94),Z4504⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6997 u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2537,Z3378,(R (R Z4816 u8 8) u36 36)⟩⟩,⟨⟨⟨Z186,(R Z5702 u56 56),Z186,Z186⟩,⟨(R u94 (R u80 Z1644 80) 94),(R Z7736 u98 98),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,Z2797,Z3810⟩,⟨⟨(R Z643 u5 5),(R Z6474 u88 88),(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),(R u121 Z2978 121),(R Z4108 u56 56)⟩,⟨⟨(R u82 Z1018 82),Z6778,(R u82 Z1018 82),(R u82 Z1018 82)⟩,Z2342,Z3264,(R Z4564 u36 36)⟩,⟨⟨(R u91 Z1385 91),(R Z7015 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2616,Z3508,(R (R Z4885 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u7 Z320 7),(R Z5853 u56 56),(R u7 Z320 7),(R u7 Z320 7)⟩,⟨Z1800,(R Z7763 u98 98),Z1800,Z1800⟩,Z2839,Z3858⟩,⟨⟨(R u80 Z753 80),(R (R Z6538 u98 98) u104 104),(R u80 Z753 80),(R u80 Z753 80)⟩,(R u44 Z2128 44),(R Z3101 u108 108),(R Z4216 u36 36)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z6855,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,Z2401,Z3298,Z4652⟩,⟨⟨(R u27 Z1404 27),(R Z7353 u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2662,Z3574,(R (R Z5122 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5366,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 (R (R Z1552 u78 78) u90 90) 94),(R (R Z7651 u88 88) u98 98),(R u94 (R (R Z1552 u78 78) u90 90) 94),(R u94 (R (R Z1552 u78 78) u90 90) 94)⟩,Z2700,Z3644⟩,⟨⟨(R (R (R u74 (R Z511 u66 66) 74) u78 78) u90 90),(R Z6055 u88 88),(R (R (R u74 (R Z511 u66 66) 74) u78 78) u90 90),(R (R (R u74 (R Z511 u66 66) 74) u78 78) u90 90)⟩,⟨(R u101 Z1893 101),Z7796,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2930 121),(R Z3976 u8 8)⟩,⟨⟨(R u80 (R Z829 u78 78) 80),(R Z6619 u104 104),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,(R u44 Z2227 44),(R Z3181 u30 30),(R Z4407 u56 56)⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z6973 u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,(R u44 Z2446 44),Z3327,Z4722⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5507,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1591 91),(R Z7677 u88 88),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2774 u38 38) u56 56),Z3747⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z6281,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨(R u37 Z1960 37),Z7836,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2948 57),(R Z4032 u8 8)⟩,⟨⟨(R u27 Z954 27),Z6726,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z2313 101),Z3234,Z4528⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z7001 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2558,Z3385,(R (R Z4849 u8 8) u36 36)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5734 u56 56),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7740 u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2802,Z3816⟩,⟨⟨(R Z669 u78 78),(R Z6482 u88 88),(R Z669 u78 78),(R Z669 u78 78)⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),(R u57 (R u27 Z3014 27) 57),(R Z4142 u78 78)⟩,⟨⟨(R u82 Z1031 82),(R Z6823 u88 88),(R u82 Z1031 82),(R u82 Z1031 82)⟩,(R Z2351 u38 38),Z3270,(R (R Z4576 u36 36) u56 56)⟩,⟨⟨(R u91 Z1391 91),Z7025,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2626,Z3524,(R (R Z4900 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z5954,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1815,(R Z7768 u98 98),Z1815,Z1815⟩,Z2850,Z3864⟩,⟨⟨(R Z776 u71 71),(R Z6558 u98 98),(R Z776 u71 71),(R Z776 u71 71)⟩,(R u74 Z2162 74),(R u57 Z3106 57),Z4228⟩,⟨⟨(R u21 Z1105 21),(R Z6860 u104 104),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2414,Z3303,Z4662⟩,⟨⟨(R u91 Z1429 91),(R Z7362 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2678,Z3589,(R Z5294 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19510 ok19510)
