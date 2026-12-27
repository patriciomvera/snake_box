import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s38705 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 8191246184813662093372) (lf 57349)) (node (lf 2751782949) (lf 98967723868206) (lf 2751782949) (lf 2751782949)) (node (lf 9445602264933327044768) (lf 8265105231896812109908) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 909419) (lf 9445804897225986129928) (lf 909419) (lf 909419))) (node (node (lf 1269899) (lf 3342687) (lf 1269899) (lf 1269899)) (node (lf 1062952877763625100) (lf 16644964472) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6107619411) (lf 806241099718197260) (lf 6107619411) (lf 6107619411)) (node (lf 1153054011597390000) (lf 8707863078881247084556) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 120409073901723) (lf 109961364463640) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515687) (lf 9150611967044938924060) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 1112511164489383968) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 130856648556636) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293657) (lf 94568200896536) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 9150593961442522431532) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010313249) (lf 103363220307976) (lf 70925010313249) (lf 70925010313249)) (node (lf 14167680482238152835136) (lf 8191201133424225517600) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1204359) (lf 3408183) (lf 8707854109065387671632) (lf 1204359)) (node (lf 792726454291169416) (lf 16107601972) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 98531217821735768159698950) (lf 1080990369707769956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057873125) (lf 7305604284502109274124) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1216014783430770694) (lf 3342703) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 1071961176731410598) (lf 7895918115857467949080) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376054855) (lf 1112518859728715788) (lf 6376054855) (lf 6376054855)) (node (lf 1859763) (lf 140747824168986) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569869) (lf 1008893187278503966) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543145) (lf 900814494748737576) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 1112497971423395888) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180253) (lf 6936714446720102334490) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 864779649745649816) (lf 102265050841116) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808193998979228) (lf 8486529190285791756334) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1013431976714698912) (lf 8707556831907562078216) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141303956250849) (lf 9445732852826087604256) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1105927) (lf 3211591) (lf 9445804952201567518828) (lf 1105927)) (node (lf 3288702989) (lf 138551351017536) (lf 3288702989) (lf 3288702989)) (node (lf 876623) (lf 806232303356608520) (lf 876623) (lf 876623)) (node (lf 69826438291503) (lf 6493992581253686394892) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 3408255) (lf 10671546515) (lf 10671546515)) (node (lf 106114751766697) (lf 963880281621315608) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967253) (lf 16577511494) (lf 8120967253) (lf 8120967253)) (node (lf 16443547861) (lf 122056797306916) (lf 16443547861) (lf 16443547861))) (node (node (lf 990895282651873420) (lf 837765197531136046) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094124059) (lf 1035937876733116456) (lf 4094124059) (lf 4094124059)) (node (lf 105784551419033653416149022) (lf 1153030368271532102) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513899808129212) (lf 8191246166121964421146) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274414894044227608610) (lf 116558836432926) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325179) (lf 8412670162993851039802) (lf 17114325179) (lf 17114325179)) (node (lf 15906676963) (lf 8117306057544056471560) (lf 15906676963) (lf 15906676963)) (node (lf 3211529) (lf 8781541981979301953572) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188972292462395396) (lf 3342673) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926403915789) (lf 123159664394326) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449862223) (lf 1071955126732570632) (lf 7449862223) (lf 7449862223)) (node (lf 1144046262788341934) (lf 8117414146134136815628) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 828750302635278472) (lf 1638539) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466531) (lf 8412471988117571960860) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 846775146571595802) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315284664) (lf 129754989428796) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122608365609119) (lf 16107765827) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860085) (lf 1080990365681238056) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144036915530088606) (lf 76974940848136) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445881521099733975230) (lf 7305649331493499338784) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229436549) (lf 126455112319016) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691323553) (lf 1008923977697722454) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846534) (lf 8781541966586139164680) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391763) (lf 8191201142220318539824) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 155655) (lf 3309867) (lf 8781587036667273412678) (lf 155655)) (node (lf 3825541157) (lf 117659421818926) (lf 3825541157) (lf 3825541157)) (node (lf 14295834757) (lf 1080987070233313366) (lf 14295834757) (lf 14295834757)) (node (lf 15906726115) (lf 96766418878476) (lf 15906726115) (lf 15906726115))) (node (node (lf 147337511141389) (lf 3309929) (lf 147337511141389) (lf 147337511141389)) (node (lf 401455) (lf 139654620758136) (lf 401455) (lf 401455)) (node (lf 14698602707) (lf 846775145632071692) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 9445795892225754628108) (lf 2056437) (lf 2056437))) (node (node (lf 8043618171440365453450) (lf 711654512359882780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1466535) (lf 6420223629252828135454) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861148) (lf 846775147242684452) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889558125) (lf 140752387571806) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10625756967207516225560) (lf 105563317338136) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557138589) (lf 9297969756748374245422) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010214945) (lf 122054918258696) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304359002337) (lf 8707755003485306273824) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335443) (lf 3506491) (lf 9445732879214366670928) (lf 1335443)) (node (lf 3154485283) (lf 116560715481146) (lf 3154485283) (lf 3154485283)) (node (lf 127008023044231) (lf 1135043461646352504) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307900350637) (lf 8707556834106585333772) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10109185075051814371347) (lf 3539315) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 35737416622125) (lf 900814493674995736) (lf 35737416622125) (lf 35737416622125)) (node (lf 118211661586583) (lf 1153057303689166860) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 108862389141536) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506840682651) (lf 774711504212951080) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526453) (lf 9150368779262130241576) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763703452) (lf 1112503468981616688) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224719069) (lf 8707601877799440515098) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1008911880453079192) (lf 123155772080156) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523358271) (lf 1117024660661141550) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 6493974564656153624584) (lf 6913040483) (lf 6913040483)) (node (lf 9482770506747171700960) (lf 8117360116132747804708) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 319495) (lf 3342663) (lf 319495) (lf 319495)) (node (lf 7315234853) (lf 15302459492) (lf 7315234853) (lf 7315234853)) (node (lf 1486246157188972610) (lf 806241099449761800) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13503584176538181550126) (lf 8117306059743079727116) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429642887) (lf 3277185) (lf 14429642887) (lf 14429642887)) (node (lf 864788446912544936) (lf 8265096191712208519192) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1549291054145634328) (lf 16577593424) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1040503) (lf 103365904662576) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165851) (lf 1116991671687995444) (lf 52229017165851) (lf 52229017165851)) (node (lf 855787295844221082) (lf 1144024267790204968) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195679) (lf 999913478498795600) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023726687) (lf 8117504225823265783834) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 95119098552483) (lf 136350046027806) (lf 95119098552483) (lf 95119098552483)) (node (lf 1581121) (lf 9298276008120105762874) (lf 1581121) (lf 1581121)) (node (lf 134706081079461) (lf 9445471630853560107016) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178765) (lf 8707800041680603316260) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187370119) (lf 3490139) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577765) (lf 125359358771296) (lf 130304007577765) (lf 130304007577765)) (node (lf 184724396580942) (lf 12013633548) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107185) (lf 8191246158425383026700) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50029859676187) (lf 15033172035) (lf 50029859676187) (lf 50029859676187)) (node (lf 93091568025198314593337380) (lf 900814493943431196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 999897533902471194) (lf 16846151899) (lf 16846151899)) (node (lf 8389615707) (lf 120959567364166) (lf 8389615707) (lf 8389615707))) (node (node (lf 999903581619609754) (lf 131956428857440) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 35738221977645) (lf 8486285994806401679404) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329693) (lf 6936606350433440595976) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841401) (lf 8707601881097975398432) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8412526037914533249156) (lf 95669054717996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171361) (lf 1117015866312949856) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121016421) (lf 8707800026287440527368) (lf 8121016421) (lf 8121016421)) (node (lf 3293467) (lf 8191246178216592326704) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548883) (lf 3244337) (lf 8781641079862801956934) (lf 548883)) (node (lf 92919941079177) (lf 16107552814) (lf 92919941079177) (lf 92919941079177)) (node (lf 14228717700) (lf 9150621011627589025888) (lf 14228717700) (lf 14228717700)) (node (lf 1126030764565946594) (lf 120955675049996) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 94567463469188) (lf 3260781) (lf 94567463469188) (lf 94567463469188)) (node (lf 516143) (lf 7084252369413516525592) (lf 516143) (lf 516143)) (node (lf 1744981) (lf 891789700019830796) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 96767358402586) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477275) (lf 1116978478823964700) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023615) (lf 1080959578684112926) (lf 2023615) (lf 2023615)) (node (lf 139103322218715) (lf 990890335318802468) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 6493974574551758274586) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123705863954589) (lf 16107372568) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472861) (lf 9298023799943902789678) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345490641) (lf 5903651732698609958920) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358904033) (lf 8191291205416773091360) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483101701) (lf 3277117) (lf 8707863122861712195676) (lf 2483101701)) (node (lf 1342104577880981538) (lf 136351925076026) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1035945575462789254) (lf 806221308240166920) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104396091565) (lf 6936696424625011425292) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 945853788618670227) (lf 3219847) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1369121227842879528) (lf 9150359763266782461976) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1108003719927611542) (lf 16577200160) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566517) (lf 129753110380576) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914654638221) (lf 1116985075893731368) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526441) (lf 7822257249148155150376) (lf 12953526441) (lf 12953526441)) (node (lf 53332690034719) (lf 1071955129416925232) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224522429) (lf 8117360110635189665818) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11208532131) (lf 138548935098396) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 1080966177230372916) (lf 8523341871) (lf 8523341871)) (node (lf 15772475619) (lf 8117288043145546956808) (lf 15772475619) (lf 15772475619)) (node (lf 9482770504547611443392) (lf 7305757420083579682852) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350181) (lf 16913072252) (lf 33538393350181) (lf 33538393350181)) (node (lf 15705260170) (lf 936823494652878856) (lf 15705260170) (lf 15705260170)) (node (lf 140203907735783) (lf 9445471633052583362572) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 31338296188937) (lf 10604339230) (lf 31338296188937) (lf 31338296188937)) (node (lf 1080969475564880040) (lf 9150548914451132366872) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1794139) (lf 14899634270) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 122057602613296) (lf 2089207) (lf 2089207))) (node (node (lf 2080595991) (lf 131954281373760) (lf 2080595991) (lf 2080595991)) (node (lf 1126004372998078618) (lf 8265105207707556298792) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699612375) (lf 999920075568562268) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358985951) (lf 9445669799132769419290) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125906229436579) (lf 95668786282536) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567457) (lf 9150593972437638709312) (lf 70922862567457) (lf 70922862567457)) (node (lf 1892455) (lf 8191147077034557440008) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 8707854084876131860516) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110512261243017) (lf 3277149) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460010125) (lf 138553498501216) (lf 103915460010125) (lf 103915460010125)) (node (lf 184724396580942) (lf 806229005090111500) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419347153) (lf 8117504218126684389388) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10404368998033204142098) (lf 1966147) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 134702859460773) (lf 1035937875927810076) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956933029675162) (lf 806234503990509600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114833147) (lf 140750776959046) (lf 17114833147) (lf 17114833147))) (node (node (lf 18144022470681) (lf 136355549110392) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810925) (lf 8265006130714777223212) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338081) (lf 8190984947447971807240) (lf 6510338081) (lf 6510338081)) (node (lf 70927023808577) (lf 7305703374689027883040) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11745435815) (lf 116559775957036) (lf 11745435815) (lf 11745435815)) (node (lf 106115288670369) (lf 131956697792612) (lf 106115288670369) (lf 106115288670369)) (node (lf 197920146899044) (lf 8707854069482969071624) (lf 197920146899044) (lf 197920146899044)) (node (lf 3490079) (lf 8191291214212866113584) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 9445732873716808532038) (lf 1138821)) (node (lf 101716168319113) (lf 102266661453876) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 1144046261780856928) (lf 1630279) (lf 1630279)) (node (lf 1639370194860933164) (lf 140746884644876) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 148437157003270) (lf 3211631) (lf 148437157003270) (lf 148437157003270)) (node (lf 104465417232550) (lf 6862900447727854010392) (lf 104465417232550) (lf 104465417232550)) (node (lf 16443482325) (lf 990890333708189708) (lf 16443482325) (lf 16443482325)) (node (lf 2056419) (lf 120956614574106) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569883) (lf 837756401438113822) (lf 51131384569883) (lf 51131384569883)) (node (lf 9076653869361316282518) (lf 8412724190796216795166) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053766813) (lf 1071955128611618852) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 8117288053041151606810) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 106113677893785) (lf 92369446043676) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697964) (lf 1117002670428586030) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123709890896033) (lf 7305604282303086018568) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304224751809) (lf 8707854082677108604960) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1122437) (lf 3408193) (lf 9445795936206219739228) (lf 1122437)) (node (lf 1342130966965370914) (lf 123158187999296) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 114912455614601) (lf 9127780360) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135039063399415980) (lf 8191075021639542636556) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10268893331) (lf 3441021) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849709) (lf 7822257240352062128152) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167513) (lf 12616958003) (lf 5839167513) (lf 5839167513)) (node (lf 16712114357) (lf 103365099356196) (lf 16712114357) (lf 16712114357))) (node (node (lf 846764701413228684) (lf 109962706640940) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711622825) (lf 8412580081105698816040) (lf 16711622825) (lf 16711622825)) (node (lf 52232909938719) (lf 990900781685899334) (lf 52232909938719) (lf 52232909938719)) (node (lf 139104127525053) (lf 7305757414586021543962) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 55528357437477) (lf 95668115193886) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575583) (lf 1135039059573309492) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 6493992579054663139336) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 7674737337554715590692) (lf 3227907) (lf 3227907)))) (node (node (node (lf 891803995751907463) (lf 3211601) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 59927477755949) (lf 125358553464916) (lf 59927477755949) (lf 59927477755949)) (node (lf 663631) (lf 990890333439754248) (lf 663631) (lf 663631)) (node (lf 131407411994799) (lf 8707655913298387664908) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 101715631349897) (lf 12080734260) (lf 101715631349897) (lf 101715631349897)) (node (lf 417827) (lf 9298275989428408090648) (lf 417827) (lf 417827)) (node (lf 6241869851) (lf 16577839214) (lf 6241869851) (lf 6241869851)) (node (lf 1056889) (lf 108864268189756) (lf 1056889) (lf 1056889))) (node (node (lf 88521357615255) (lf 1144019867797536832) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026781) (lf 9150593959243499175976) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144037465621479638) (lf 1112519964743286878) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 140204578824415) (lf 8707863086577828479002) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125906229469349) (lf 13423149096) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241712) (lf 1117024661869101120) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6912794663) (lf 7674737322161552801800) (lf 6912794663) (lf 6912794663)) (node (lf 3244303) (lf 9445732855025110859812) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7379454317793297612932) (lf 3211615) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 846773498580074636) (lf 136354743648356) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15034097864) (lf 720652914179440652) (lf 15034097864) (lf 15034097864)) (node (lf 1153054011731837136) (lf 8191345237617185357836) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 120407194837147) (lf 702645114081869848) (lf 120407194837147) (lf 120407194837147)) (node (lf 1098981675319574692) (lf 9150593952646429409308) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68725718605853) (lf 891811143248035872) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114816747) (lf 130855843250256) (lf 17114816747) (lf 17114816747))) (node (node (lf 53328528793625) (lf 1144052853146370172) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187757) (lf 1117002670294368300) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838173) (lf 84671522357256) (lf 8657838173) (lf 8657838173)) (node (lf 70926889394241) (lf 8707655924293503942688) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15503515811) (lf 16107536428) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 136355549610104) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925227) (lf 8781650052977196253192) (lf 1925227) (lf 1925227)) (node (lf 3326241) (lf 8781641067768174051376) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 8117504250012521594950) (lf 155653)) (node (lf 2751782921) (lf 102266258800686) (lf 2751782921) (lf 2751782921)) (node (lf 9445602263833815416992) (lf 8412679184486756958292) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 876643) (lf 84671790792716) (lf 876643) (lf 876643))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 16913399932) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 792710508217499660) (lf 14430150867) (lf 14430150867)) (node (lf 1007733) (lf 8781650055176219508748) (lf 1007733) (lf 1007733))) (node (node (lf 6862900449933387776138) (lf 1008889888743620632) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515671) (lf 9150620974244193681436) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861204) (lf 1062947929088426016) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9372081034554964132026) (lf 140752253354076) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10625612834976808796184) (lf 95667712540696) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100906021037) (lf 9298167914032467279916) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838161) (lf 108860778528776) (lf 8657838161) (lf 8657838161)) (node (lf 14167680481138641207360) (lf 7674737335355692335136) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1335431) (lf 3424567) (lf 8781641085360360095824) (lf 1335431)) (node (lf 828755251310133384) (lf 136351522422836) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127008023060679) (lf 1117024664285020260) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091627) (lf 7674539165976971395084) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (node (lf 130854635823270) (lf 8264852997332330070040) (lf 130854635823270) (lf 130854635823270)) (node (lf 5839052823) (lf 1071955127001006092) (lf 5839052823) (lf 5839052823)) (node (lf 1728691) (lf 90170691190816) (lf 1728691) (lf 1728691))) (node (node (lf 10478164998020239958042) (lf 1116979578335592478) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4362543129) (lf 6641611585233067819048) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232520916) (lf 936845484885434416) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067180221) (lf 7305649328194964455450) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1008894837821505688) (lf 105563585773596) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592315) (lf 9150611976940543574062) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564941984) (lf 8781343808202534502408) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141303956250817) (lf 9445795903220870905888) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 73735) (lf 3227975) (lf 73735) (lf 73735)) (node (lf 7315267629) (lf 139650862661696) (lf 7315267629) (lf 7315267629)) (node (lf 745539) (lf 720650715156185096) (lf 745539) (lf 745539)) (node (lf 13503584176538450182222) (lf 6936714439023520940044) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14429642899) (lf 3441023) (lf 14429642899) (lf 14429642899)) (node (lf 132503030833321) (lf 1008916277895102488) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510256153) (lf 13959299123) (lf 6510256153) (lf 6510256153)) (node (lf 16443547829) (lf 129753378816036) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282853224588) (lf 963865987097739310) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 94905178124558541550665754) (lf 131954818482216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664121374) (lf 1153057307581481030) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9335178535360133824700) (lf 8707755000186771390490) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274378863047984037892) (lf 117658348077086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 9150539925943575281722) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681061) (lf 8191093033839028895752) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227913) (lf 9445624768634053771300) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061028098481635332) (lf 3227993) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59927477723149) (lf 16107880534) (lf 59927477723149) (lf 59927477723149)) (node (lf 778319) (lf 1112519958971924488) (lf 778319) (lf 778319)) (node (lf 1144045712696983726) (lf 8781496932788888633356) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101165808427144) (lf 14228217940) (lf 101165808427144) (lf 101165808427144)) (node (lf 1466515) (lf 8486258964412544385052) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 891811142845382682) (lf 16846135515) (lf 16846135515)) (node (lf 136905708437688) (lf 130854501072956) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 855771900802187414) (lf 136352864755832) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 33539064438813) (lf 1117024660258488360) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 5682227753418909384712) (lf 1843297) (lf 1843297)) (node (lf 9445881518900173848766) (lf 7674584212968361459744) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6641602578041397330052) (lf 16107503656) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744817) (lf 1035945575461994582) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720846502) (lf 9445624753240890982408) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162395) (lf 8707709976285125509168) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286727) (lf 3326251) (lf 9445669823322025230406) (lf 286727)) (node (lf 2751766537) (lf 123156980039726) (lf 2751766537) (lf 2751766537)) (node (lf 15369576581) (lf 9150593984532266614870) (lf 15369576581) (lf 15369576581)) (node (lf 16846266603) (lf 103363488743436) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206988891270258692) (lf 3178861) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7449485359) (lf 139654889193596) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 846753703746043916) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 9445804899425009385484) (lf 2007267) (lf 2007267))) (node (node (lf 8043618172539877081226) (lf 864776899690758172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1466519) (lf 7822176178857304195102) (lf 1466519) (lf 1466519)) (node (lf 12839492372788973043740) (lf 891811143516471332) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889492573) (lf 130857722298476) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10625756967207516209176) (lf 13423018008) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472885) (lf 7084387489496965791790) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025212113) (lf 129751499767816) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304359002305) (lf 8781541979780278698016) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 729663413244969092) (lf 3522875) (lf 8781713142954398154832) (lf 729663413244969092)) (node (lf 3959808045) (lf 123157785346106) (lf 3959808045) (lf 3959808045)) (node (lf 126458200129735) (lf 1144050660901109880) (lf 126458200129735) (lf 126458200129735)) (node (lf 139104127639725) (lf 9445426597056309575692) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 7822194189957278826520) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976533143) (lf 12013748250) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 114359947362336) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914386186381) (lf 109962437615656) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622761) (lf 9297942731852075089960) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232471708) (lf 990890336124108848) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224719037) (lf 6936768489915630878746) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1008911880453062808) (lf 125354795368476) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341791) (lf 1135039059170656302) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 6936696422425988169736) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506747171700928) (lf 8191147092427720228900) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 581639) (lf 3162443) (lf 581639) (lf 581639)) (node (lf 4094009357) (lf 15436677222) (lf 4094009357) (lf 4094009357)) (node (lf 1925339) (lf 1112485874110955528) (lf 1925339) (lf 1925339)) (node (lf 132507192090855) (lf 8191093036038052151308) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7895918115861830975622) (lf 3309953) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320616) (lf 8412670144302153367576) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12691900407449786155032) (lf 14764703795) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 974951) (lf 108863462883376) (lf 974951) (lf 974951))) (node (node (lf 2214846487) (lf 131953878720570) (lf 2214846487) (lf 2214846487)) (node (lf 1126004373065261234) (lf 7896161319033439420456) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862871) (lf 1062963873282097232) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457138711704186634747966) (lf 8191291202118238208026) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125905424130211) (lf 138549069316126) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738222010401) (lf 131954818678848) (lf 35738222010401) (lf 35738222010401)) (node (lf 15906676901) (lf 7305703361494888349704) (lf 15906676901) (lf 15906676901)) (node (lf 3195149) (lf 8781587017975575740452) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110512261111943) (lf 3178845) (lf 110512261111943) (lf 110512261111943)) (node (lf 103915728511117) (lf 126458870415456) (lf 103915728511117) (lf 103915728511117)) (node (lf 184724396580942) (lf 9396215820) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363537) (lf 8707754992490189996044) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 50031738724379) (lf 15301959780) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363716799950966136882) (lf 9150359765465805717532) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967070875) (lf 1112511164086730778) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 122059079008326) (lf 8389615675) (lf 8389615675))) (node (node (lf 999903581619609750) (lf 1117015862219309152) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 68723839311925) (lf 9150368781461153497132) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690051105) (lf 7305541231908302716936) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841377) (lf 8781388857392947822624) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8412526040113556504708) (lf 102266124582956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557105825) (lf 1135030264822464608) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913040425) (lf 8781587002582412951560) (lf 6913040425) (lf 6913040425)) (node (lf 3326235) (lf 8707755012281399296048) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548899) (lf 3260721) (lf 9445723866517553774662) (lf 548899)) (node (lf 97318121824393) (lf 136351119769646) (lf 97318121824393) (lf 97318121824393)) (node (lf 15302459524) (lf 9298194964217533874272) (lf 15302459524) (lf 15302459524)) (node (lf 1941613) (lf 122055186694156) (lf 1941613) (lf 1941613))) (node (node (lf 94568470126730) (lf 3309933) (lf 94568470126730) (lf 94568470126730)) (node (lf 909359) (lf 900805697581842456) (lf 909359) (lf 909359)) (node (lf 6241820755) (lf 1112497969007476748) (lf 6241820755) (lf 6241820755)) (node (lf 2023651) (lf 103364428267546) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521691) (lf 1134992877333479452) (lf 51129505521691) (lf 51129505521691)) (node (lf 1368215) (lf 963880282023968798) (lf 1368215) (lf 1368215)) (node (lf 123709890977949) (lf 1112510065246175268) (lf 123709890977949) (lf 123709890977949)) (node (lf 68726792364093) (lf 6936696432321592819738) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 106113677910169) (lf 136349643374616) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971869) (lf 1026930677881012270) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025113761) (lf 6051225685288554807304) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358904001) (lf 8707800039481580060704) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2483134469) (lf 3309885) (lf 8781650099156684619868) (lf 2483134469)) (node (lf 1342130966160048162) (lf 138550948364346) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 126458200121478) (lf 630578722608611336) (lf 126458200121478) (lf 126458200121478)) (node (lf 139104127590573) (lf 7305631306099873546252) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080579607) (lf 3375485) (lf 2080579607) (lf 2080579607)) (node (lf 1369129474381430828) (lf 9297933715856727310360) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108007568553853078) (lf 12013830180) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980582645) (lf 130852622024736) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506840682637) (lf 783720902490964012) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526425) (lf 9150422822457658785832) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 891816092325429308) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527069) (lf 8191147086930162090010) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15235063971) (lf 139648446742556) (lf 15235063971) (lf 15235063971)) (node (lf 8523341855) (lf 8265006135112823734324) (lf 8523341855) (lf 8523341855)) (node (lf 15504007331) (lf 8191075019440519381000) (lf 15504007331) (lf 15504007331)) (node (lf 9482761497348356702400) (lf 8117414159328276348964) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 13355786375) (lf 13355786375)) (node (lf 26941055082509) (lf 17047289982) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 936847137911209992) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 7305703363693911605260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214797321) (lf 11275427880) (lf 2214797321) (lf 2214797321)) (node (lf 1080969475564863656) (lf 9150593950447406153752) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6376104027) (lf 15839158380) (lf 6376104027) (lf 6376104027)) (node (lf 2023655) (lf 129754184122416) (lf 2023655) (lf 2023655))) (node (node (lf 6375596059) (lf 131954280783936) (lf 6375596059) (lf 6375596059)) (node (lf 1548349) (lf 9150548923247225389096) (lf 1548349) (lf 1548349)) (node (lf 122610245099679) (lf 1153042462899437660) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358887647) (lf 8191345245313766752282) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 99517413531813) (lf 98967321215016) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862534689) (lf 9298167925027583557696) (lf 70922862534689) (lf 70922862534689)) (node (lf 7449927779) (lf 8707655911099364409352) (lf 7449927779) (lf 7449927779)) (node (lf 3326221) (lf 8781641061171104284708) (lf 3326221) (lf 3326221)))) (node (node (node (lf 756688309476966532) (lf 3293533) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304812884133) (lf 139653010145376) (lf 130304812884133) (lf 130304812884133)) (node (lf 22549364817) (lf 1112473779751305228) (lf 22549364817) (lf 22549364817)) (node (lf 141303419347121) (lf 8707800028486463782924) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10404369013426501156891) (lf 16644137080) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 846777897163571364) (lf 131954818383900) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1810525) (lf 1112479278651703328) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 120960238452816) (lf 16980599019) (lf 16980599019))) (node (node (lf 35736342749213) (lf 1135043454868357240) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714830349899919622172) (lf 954873083708735532) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329681) (lf 8707493781512778776584) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023611969) (lf 7674638256163890004000) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 11342766215) (lf 123156845821996) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695665) (lf 1117018065336205412) (lf 141300197695665) (lf 141300197695665)) (node (lf 197918938923048) (lf 8781641045777941495816) (lf 197918938923048) (lf 197918938923048)) (node (lf 3178785) (lf 8707800048277673082928) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 8781713137456840015942) (lf 1204357)) (node (lf 101716705222793) (lf 105565196386356) (lf 101716705222793) (lf 101716705222793)) (node (lf 12027736550504854511682) (lf 9298276029010826690656) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441399517228) (lf 5903651734897633214476) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 148439304486918) (lf 3260783) (lf 148439304486918) (lf 148439304486918)) (node (lf 1071961176731410598) (lf 7084261376612771282968) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 134155184283858) (lf 999897532962947084) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056403) (lf 122056126218266) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477261) (lf 864777999202385950) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543157) (lf 1080987066475216926) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218709) (lf 1153019921904435236) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792886373586534460) (lf 8191075029336124031002) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 123705863938201) (lf 94568469331996) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697948) (lf 1080987067548958766) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345474209) (lf 7674539163777948139528) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224686305) (lf 8781641058972081029152) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 9445804943405474496604) (lf 11074117765)) (node (lf 1417261) (lf 125357211287616) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 16577003528) (lf 14027399305) (lf 14027399305)) (node (lf 1135037413930598572) (lf 8707583855704349605900) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671562903) (lf 3539325) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783081) (lf 7896044216647034552344) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120967255) (lf 12617932860) (lf 8120967255) (lf 8120967255)) (node (lf 16980549861) (lf 108862657576996) (lf 16980549861) (lf 16980549861))) (node (node (lf 990879889489084556) (lf 1008900883859898412) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16711622809) (lf 1080969474959999016) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451359) (lf 999907980940656710) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445872513900345131228) (lf 8117414153830718210074) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 55528894308389) (lf 102265185058846) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114341567) (lf 9298276004821570879540) (lf 17114341567) (lf 17114341567)) (node (lf 7315693667) (lf 6936714436824497684488) (lf 7315693667) (lf 7315693667)) (node (lf 3318163) (lf 8117459195324550135844) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 16107864148) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989319) (lf 1112510063367127048) (lf 6375989319) (lf 6375989319)) (node (lf 1144046262788374758) (lf 8781442889593360089100) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 87971199107208) (lf 12483387450) (lf 87971199107208) (lf 87971199107208)) (node (lf 417811) (lf 900806797361922076) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 17181335680) (lf 6376087579) (lf 6376087579)) (node (lf 991289) (lf 114361826410556) (lf 991289) (lf 991289))) (node (node (lf 105014166282395) (lf 123158725222496) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311931) (lf 9298167911833444024360) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008928926708973726) (lf 1153057309192093790) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 140203773386943) (lf 8781650062872800903194) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125905424130181) (lf 117659019165736) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241696) (lf 1135039060378615872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407143526599) (lf 8117459179931387346952) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260687) (lf 8781713118765142343716) (lf 3260687) (lf 3260687)))) (node (node (node (lf 900812294652502150) (lf 3244383) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1062952877965025444) (lf 138553766936676) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16107839688) (lf 1112477078286237708) (lf 16107839688) (lf 16107839688)) (node (lf 1153054011731837104) (lf 8707854071681992327180) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 120407060603027) (lf 711652313336627224) (lf 120407060603027) (lf 120407060603027)) (node (lf 93696104730989123072213014) (lf 9298167905236374257692) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 1112497970349654048) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816731) (lf 140751448047696) (lf 17114816731) (lf 17114816731))) (node (node (lf 53330676293663) (lf 85772107743256) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187741) (lf 8265096202707324796972) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510321697) (lf 87970057289736) (lf 6510321697) (lf 6510321697)) (node (lf 70926620958785) (lf 8781442900588476366880) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15503581351) (lf 136350985551916) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 139654084493438) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976939) (lf 9445732839631948070920) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 8707863098672456384560) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 8191291226307494019142) (lf 286725)) (node (lf 26940786647049) (lf 105564793733166) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 9150548947436481200212) (lf 581699) (lf 581699)) (node (lf 1007723) (lf 87970325725196) (lf 1007723) (lf 1007723))) (node (node (lf 147336437276676) (lf 3211625) (lf 147336437276676) (lf 147336437276676)) (node (lf 3288719399) (lf 17047617662) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 1112485874379390988) (lf 14698586323) (lf 14698586323)) (node (lf 111830139851395718072385586) (lf 9445732841830971326476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043492070650799079562) (lf 131951597019160) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023609) (lf 1117024659453181980) (lf 2023609) (lf 2023609)) (node (lf 12839366271999406669852) (lf 1112518861070893088) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2072701) (lf 129757271130206) (lf 2072701) (lf 2072701))) (node (node (lf 10625756950164884652056) (lf 98966247473176) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021021) (lf 1117024660526923820) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510223393) (lf 114358336749576) (lf 6510223393) (lf 6510223393)) (node (lf 141304359002361) (lf 8117459193125526880288) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1204363) (lf 3359035) (lf 9445723872015111913552) (lf 1204363)) (node (lf 828759099802173576) (lf 138550545711156) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 118210990497927) (lf 1135039062794535012) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057873069) (lf 8117261023746805940236) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1812127763) (lf 3424627) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 1080950782188306456) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 1112519959240359948) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 96767761055776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521223397517) (lf 1134993976845107230) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120705081) (lf 8264925063722461151272) (lf 8120705081) (lf 8120705081)) (node (lf 1008927827197329564) (lf 936847140595564592) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067049149) (lf 7674584209669826576410) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8265006124671624773784) (lf 116558702215196) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592303) (lf 9150620984139798331438) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564843680) (lf 9445426594857286320136) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141303956119745) (lf 7305703376888051138596) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 4764803079) (lf 4764803079)) (node (lf 4094009381) (lf 14362935382) (lf 4094009381) (lf 4094009381)) (node (lf 876611) (lf 1112477078017802248) (lf 876611) (lf 876611)) (node (lf 13503516619794991923246) (lf 7305649320498383061004) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671546503) (lf 3506559) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607917) (lf 1117002668952191000) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120868889) (lf 13960110160) (lf 8120868889) (lf 8120868889)) (node (lf 16443416757) (lf 130852890460196) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302559) (lf 1008901983371526190) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 1117002670025932840) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195735) (lf 990906279244038224) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872510601273245884) (lf 8781541976481743814682) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 88255274414894044026257412) (lf 123155906297886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 9298167921729048674362) (lf 17114325167) (lf 17114325167)) (node (lf 15369789605) (lf 8707601867903835865096) (lf 15369789605) (lf 15369789605)) (node (lf 3260681) (lf 8117504231320823922724) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1188972293469052934) (lf 3277145) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 103915728511141) (lf 136353804124246) (lf 103915728511141) (lf 103915728511141)) (node (lf 909391) (lf 1153019920025387016) (lf 909391) (lf 909391)) (node (lf 141303419363565) (lf 7674737324360576057356) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1269787) (lf 14362435670) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 1080956280014962716) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832853147) (lf 936847139119169562) (lf 14832853147) (lf 14832853147)) (node (lf 140754200477880) (lf 140750105870396) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 999887088878043286) (lf 1008923973604081750) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 68723570860077) (lf 7084333445201925619756) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338141) (lf 6051162634893771505672) (lf 6510338141) (lf 6510338141)) (node (lf 9408965512754617893054) (lf 8117306070738196004896) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113757855906) (lf 136350717116456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744801) (lf 131955758268502) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108012517094375590) (lf 8117504215927661133832) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3195163) (lf 7674737344151785357360) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548871) (lf 3178801) (lf 8191345269503022563398) (lf 548871)) (node (lf 3288670217) (lf 125356003328046) (lf 3288670217) (lf 3288670217)) (node (lf 15369674885) (lf 1135039061855010902) (lf 15369674885) (lf 15369674885)) (node (lf 16040943843) (lf 108861046964236) (lf 16040943843) (lf 16040943843))) (node (node (lf 774704907278172292) (lf 3195245) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449485359) (lf 5829873772398985314328) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 891789696731340812) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 87971265249306) (lf 2007251) (lf 2007251))) (node (node (lf 1286173) (lf 109961632899100) (lf 1286173) (lf 1286173)) (node (lf 1564839) (lf 8264898036627138740254) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441811996) (lf 1112497970618089508) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889492541) (lf 140753327095916) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88521357631641) (lf 123155503644696) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557073053) (lf 9297996778346138517550) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345490653) (lf 130851011411976) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358969585) (lf 9445624766435030515744) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1089541) (lf 3178813) (lf 9445795929609149972560) (lf 1089541)) (node (lf 7181033517) (lf 125356808634426) (lf 7181033517) (lf 7181033517)) (node (lf 117661167575174) (lf 1144052859924365436) (lf 117661167575174) (lf 117661167575174)) (node (lf 139104396091621) (lf 6051252709085342334988) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 8264916047727113371672) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568553951430) (lf 16577151002) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566565) (lf 120957017227296) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506572230797) (lf 1008898684836642856) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622745) (lf 9371729708147047514152) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 999897535378866224) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 7305703371390492999706) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1335331) (lf 16107405340) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 9298276001523035996206) (lf 8523341883) (lf 8523341883)) (node (lf 15772459235) (lf 7305631303900850290696) (lf 15772459235) (lf 15772459235)) (node (lf 9482770506747171569856) (lf 8707655926492527198244) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 4764917767) (lf 3195211) (lf 4764917767) (lf 4764917767)) (node (lf 7315365933) (lf 1966280) (lf 7315365933) (lf 7315365933)) (node (lf 1794187) (lf 846775145363636232) (lf 1794187) (lf 1794187)) (node (lf 140203907735787) (lf 8707601870102859120652) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1253401) (lf 10201686040) (lf 1253401) (lf 1253401)) (node (lf 1080961229026328744) (lf 9150539907251877609496) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1549304248956272664) (lf 14765416540) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 974935) (lf 114361021104176) (lf 974935) (lf 974935))) (node (node (lf 4228128799) (lf 1116994970222878778) (lf 4228128799) (lf 4228128799)) (node (lf 9224227824150620029082) (lf 8265096200508301541416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025162911) (lf 1153035865829670992) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634616894) (lf 8707800036183045177370) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517413499043) (lf 139648580960286) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221944865) (lf 1117002671636545600) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443547813) (lf 7674638242969750470664) (lf 16443547813) (lf 16443547813)) (node (lf 3244301) (lf 9445669804630327558180) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92919001325701) (lf 3195229) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304812916909) (lf 16107962464) (lf 130304812916909) (lf 130304812916909)) (node (lf 22549241934) (lf 16577036300) (lf 22549241934) (lf 22549241934)) (node (lf 141303419363505) (lf 8781541968785162420236) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 50031738707987) (lf 15436177510) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363716797751741530148) (lf 7084333436405832597532) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698569883) (lf 1062947928685772826) (lf 14698569883) (lf 14698569883)) (node (lf 8523833435) (lf 129755660517446) (lf 8523833435) (lf 8523833435))) (node (node (lf 999903581552459926) (lf 1135030260728823904) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738221912093) (lf 9371729710346070769708) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510338129) (lf 7674476113383164837896) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841345) (lf 9445471644047699640352) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8412526040113757855876) (lf 105564659515436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197728433) (lf 1144037464077221984) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121016361) (lf 9445669789237164769288) (lf 8121016361) (lf 8121016361)) (node (lf 3375389) (lf 8781541988576371720240) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 9518817198302440767492) (lf 3309873) (lf 8707863110767084290118) (lf 9518817198302440767492)) (node (lf 101716705222821) (lf 138550143057966) (lf 101716705222821) (lf 101716705222821)) (node (lf 125358554284164) (lf 1117024664016584800) (lf 125358554284164) (lf 125358554284164)) (node (lf 68726792429613) (lf 129751768203276) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 774704907278172292) (lf 3342701) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403519221927) (lf 8264843990133075312664) (lf 131403519221927) (lf 131403519221927)) (node (lf 7852499029) (lf 936847138179645452) (lf 7852499029) (lf 7852499029)) (node (lf 2023635) (lf 108861986488346) (lf 2023635) (lf 2023635))) (node (node (lf 33537051025421) (lf 774706006654812190) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023591) (lf 131954818400286) (lf 2023591) (lf 2023591)) (node (lf 139103053766869) (lf 999897534573559844) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658419772) (lf 7305631313796454940698) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123705863954585) (lf 138548666662936) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905906333) (lf 1035937877135769646) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345490593) (lf 6493947543058389352456) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358772929) (lf 9445669802431304302624) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9445732885811436437596) (lf 9463472261)) (node (lf 1342130966965370924) (lf 13423345728) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14027399367) (lf 1112466082901360648) (lf 14027399367) (lf 14027399367)) (node (lf 1135039063399416036) (lf 7674566187574735667212) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5838675991) (lf 3391869) (lf 5838675991) (lf 5838675991)) (node (lf 1369129474381414440) (lf 7084333434206809341976) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6510272597) (lf 12013928496) (lf 6510272597) (lf 6510272597)) (node (lf 16712114405) (lf 140748226822176) (lf 16712114405) (lf 16712114405))) (node (node (lf 121508719763613) (lf 864785695783780396) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711688377) (lf 9371783751342576058408) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 936857586157355078) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664527037) (lf 8707655920994969059354) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1017911383462019235) (lf 92369580261406) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575611) (lf 1080969475765305396) (lf 12953575611) (lf 12953575611)) (node (lf 15772442787) (lf 8707583853505326350344) (lf 15772442787) (lf 15772442787)) (node (lf 3162371) (lf 8707709969688055742500) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416805) (lf 117661971955796) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376005711) (lf 936823497270362120) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735727) (lf 8117360102938608271372) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3825410057) (lf 11543863340) (lf 3825410057) (lf 3825410057)) (node (lf 434227) (lf 1135039057694261272) (lf 434227) (lf 434227)) (node (lf 6241869907) (lf 16577822828) (lf 6241869907) (lf 6241869907)) (node (lf 2023639) (lf 130853695766576) (lf 2023639) (lf 2023639))) (node (node (lf 6375596055) (lf 1116998270033264704) (lf 6375596055) (lf 6375596055)) (node (lf 35738222026805) (lf 8412724196293774934056) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699612319) (lf 1062971569863491678) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358887615) (lf 8707854079378573721626) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 95119098552453) (lf 102265856147496) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862469153) (lf 9371954901322555981888) (lf 70922862469153) (lf 70922862469153)) (node (lf 6913024071) (lf 7305757404690416893960) (lf 6913024071) (lf 6913024071)) (node (lf 3162383) (lf 9445723847825856102436) (lf 3162383) (lf 3162383)))) (node (node (node (lf 900803497552822404) (lf 3342685) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739076749) (lf 126459138850916) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353737) (lf 720652909616037900) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 8781587004781436207116) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10404369013426366930962) (lf 16912572540) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1098981675520925874) (lf 1117002669220626460) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725987057755) (lf 1112485875721568288) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 122059750096976) (lf 16980599003) (lf 16980599003))) (node (node (lf 53328528793629) (lf 1135043453861691459) (lf 53328528793629) (lf 53328528793629)) (node (lf 95509714816837451367415836) (lf 1035937877001551916) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332689952801) (lf 8781280757807751200776) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889590881) (lf 8117360113933724549152) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 15503532199) (lf 125355869110316) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695649) (lf 131956832010342) (lf 141300197695649) (lf 141300197695649)) (node (lf 197920146898984) (lf 9445723832432693313544) (lf 197920146898984) (lf 197920146898984)) (node (lf 3211553) (lf 8191345257408394657840) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 9445795924111591833670) (lf 1335429)) (node (lf 6789194545579406164104) (lf 123157382692916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12027664488512300269574) (lf 9372063005305799114848) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788191944845590572) (lf 6493947545257412608012) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 148439304617990) (lf 3285391) (lf 148439304617990) (lf 148439304617990)) (node (lf 130853696299174) (lf 900806797093486616) (lf 130853696299174) (lf 130853696299174)) (node (lf 1761367) (lf 1112511163147206668) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 129752707727386) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521677) (lf 109961767116830) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825639465) (lf 9150593953745941037086) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928797) (lf 846775148047990832) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768237) (lf 8707583863400931000346) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123708011454621) (lf 95667980976156) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 9150593962542034059310) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345375905) (lf 8117261021547782684680) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304224686273) (lf 9445723845626832846880) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1155205) (lf 3547567) (lf 8781713150650979549278) (lf 1155205)) (node (lf 3288703013) (lf 16107700288) (lf 3288703013) (lf 3288703013)) (node (lf 114362699792520) (lf 806229004821676040) (lf 114362699792520) (lf 114362699792520)) (node (lf 1135039063399366828) (lf 8781370831999322030092) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10268893319) (lf 3359103) (lf 10268893319) (lf 10268893319)) (node (lf 132503030849705) (lf 9150422813661565763608) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510272537) (lf 12617441340) (lf 6510272537) (lf 6510272537)) (node (lf 16980549845) (lf 114360215797796) (lf 16980549845) (lf 16980549845))) (node (node (lf 990895282853224602) (lf 131952939196460) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9150449853405299277976) (lf 1008916278968844328) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825364418591) (lf 1112511167039520838) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345131196) (lf 7674737332057157451802) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 55528894341157) (lf 105563719991326) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 8265006138411358617658) (lf 12819325103) (lf 12819325103)) (node (lf 7852630117) (lf 7305649318299359805448) (lf 7852630117) (lf 7852630117)) (node (lf 3383707) (lf 8191246171619522560036) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740061028098481635332) (lf 3260753) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538124849165) (lf 136353669906516) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731143) (lf 999897532694511624) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317913796782) (lf 9445525676248111906828) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 101165808427158) (lf 12886040640) (lf 101165808427158) (lf 101165808427158)) (node (lf 1482931) (lf 8264852999531353325596) (lf 1482931) (lf 1482931)) (node (lf 104576584825608357357961242) (lf 806234503587856410) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754200477940) (lf 120958896275516) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 122606352326811) (lf 123158724870211) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064504365) (lf 9371954888128416448552) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144037465621479582) (lf 1153051258992459884) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445881521099734106334) (lf 6493992592248802672672) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517413499013) (lf 123156577386536) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268019740704) (lf 1144046259633373248) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143526567) (lf 8191246156226359771144) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293455) (lf 9445804912619148918820) (lf 3293455) (lf 3293455)))) (node (node (node (lf 900812294652502148) (lf 3277151) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1062946280693858444) (lf 16108011622) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16107962577) (lf 806234502648332300) (lf 16107962577) (lf 16107962577)) (node (lf 1085498367919390896) (lf 8781641047976964751372) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120409073885339) (lf 783709907374686232) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515699) (lf 8486529180390187106332) (lf 1515699) (lf 1515699)) (node (lf 53332555767837) (lf 936847139521822752) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816699) (lf 122060555403356) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342732825) (lf 86871619387416) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472891) (lf 9150539918246993887276) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313297) (lf 90169080578056) (lf 70925010313297) (lf 70925010313297)) (node (lf 14167680482238421467232) (lf 7305757417884556427296) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 8486285992611741450374) (lf 138550008840236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545760) (lf 1135043458961997944) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8255283307) (lf 8781713103371979554824) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 8781713125362212110384) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 548869) (lf 3244331) (lf 8707800060372300988486) (lf 548869)) (node (lf 3288670245) (lf 13423198254) (lf 3288670245) (lf 3288670245)) (node (lf 15369674953) (lf 9150593983432754987092) (lf 15369674953) (lf 15369674953)) (node (lf 16040960235) (lf 90169349013516) (lf 16040960235) (lf 16040960235))) (node (node (lf 147337511018500) (lf 3228009) (lf 147337511018500) (lf 147337511018500)) (node (lf 4228259887) (lf 138555109113976) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 846753699786547212) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 8781713105571002810380) (lf 2023669) (lf 2023669))) (node (node (lf 8043618172539944263818) (lf 1134990678310223896) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564851) (lf 9372062967922403770396) (lf 1564851) (lf 1564851)) (node (lf 105181121531399715726983196) (lf 806241101328810020) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 70926889607277) (lf 130856782774366) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10625756967207516225564) (lf 102264782405656) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138605) (lf 7084360467899201519662) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838113) (lf 120955406614536) (lf 8657838113) (lf 8657838113)) (node (lf 141304359002353) (lf 8191246169420499304480) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1335435) (lf 3391803) (lf 8781650092559614853200) (lf 1335435)) (node (lf 828759099802157192) (lf 105565599039546) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 127007083520135) (lf 1117024664419237990) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127639781) (lf 8191048000041778364428) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5570256915) (lf 3506547) (lf 5570256915) (lf 5570256915)) (node (lf 26941189365801) (lf 9150296712871999160344) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631447) (lf 1153019920293822476) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 103364830920736) (lf 2007157) (lf 2007157))) (node (node (lf 103914654638235) (lf 1144001176099864606) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825541145) (lf 8412499016312405999656) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520860) (lf 936845487502917680) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719085) (lf 8191093043734633545754) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1008911880453079196) (lf 117658213859356) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592287) (lf 9371981913024715604014) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214430625952) (lf 6051252706886319079432) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141303419248833) (lf 7674638258362913259556) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 188423) (lf 3293511) (lf 188423) (lf 188423)) (node (lf 3020201997) (lf 15034024032) (lf 3020201997) (lf 3020201997)) (node (lf 876635) (lf 806234502379896840) (lf 876635) (lf 876635)) (node (lf 13503584176538449985582) (lf 7674584201973245181964) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429708439) (lf 3211649) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607913) (lf 7896161310237346398232) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120967193) (lf 13959618640) (lf 8120967193) (lf 8120967193)) (node (lf 9298276040562678857908) (lf 140748495257636) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2214846491) (lf 131953073414190) (lf 2214846491) (lf 2214846491)) (node (lf 138001394393243) (lf 1135017068535447592) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862875) (lf 1112510068198965328) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089087) (lf 9445624763136495632410) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044227608580) (lf 16107421726) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 1135039059975962682) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 8781388844198808289288) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 8191291207615796346916) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188972293469052932) (lf 3440987) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 97318390243469) (lf 139652339056726) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1153057303420731400) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 8117459182130410602508) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 32437673631771) (lf 15033524320) (lf 32437673631771) (lf 32437673631771)) (node (lf 64325524299813) (lf 9150341751067296202780) (lf 64325524299813) (lf 64325524299813)) (node (lf 14967070931) (lf 990890334647713818) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 114362497499206) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104918) (lf 1144031962425442390) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860061) (lf 900815594528817196) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051153) (lf 6493884492663606050824) (lf 53332690051153) (lf 53332690051153)) (node (lf 2105473) (lf 8191093047033168429088) (lf 2105473) (lf 2105473))) (node (node (lf 8412490009117514285188) (lf 138549740404776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557171377) (lf 1117010368754810966) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365720617126) (lf 8191291192222633558024) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277083) (lf 8117459201921619902512) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 8707854103567829532742) (lf 286739)) (node (lf 97318121824421) (lf 126455514972206) (lf 97318121824421) (lf 97318121824421)) (node (lf 15302557896) (lf 9298185957018279116896) (lf 15302557896) (lf 15302557896)) (node (lf 16846282987) (lf 114358605185036) (lf 16846282987) (lf 16846282987))) (node (node (lf 85771370446980) (lf 3244397) (lf 85771370446980) (lf 85771370446980)) (node (lf 385063) (lf 6346382606463792283672) (lf 385063) (lf 385063)) (node (lf 981902380739747986) (lf 891811141905858572) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007219) (lf 90170288537626) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 963856091493089308) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564823) (lf 6862963501421172195358) (lf 1564823) (lf 1564823)) (node (lf 123709890978005) (lf 936847139790258212) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889361469) (lf 140753461313646) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 106113677910173) (lf 125354526933016) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472877) (lf 8486367060699206123566) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025212065) (lf 140746616209416) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358969537) (lf 8117504229121800667168) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 872488965) (lf 3195197) (lf 9445804936808404729936) (lf 872488965)) (node (lf 7181131821) (lf 16107651130) (lf 7181131821) (lf 7181131821)) (node (lf 126457260597382) (lf 630578718045208584) (lf 126457260597382) (lf 126457260597382)) (node (lf 132507057823917) (lf 6493974566855176880140) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132681343016) (lf 1080958478769815576) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1108007568553951382) (lf 12013797408) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566549) (lf 122056528871456) (lf 8389566549) (lf 8389566549))) (node (node (lf 121508719730843) (lf 131952670761000) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622837) (lf 7084387486198430908456) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 1062947930162167856) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224653501) (lf 7674638252865355120666) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 303139) (lf 136349911810076) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 8264979113515059462196) (lf 4228243487) (lf 4228243487)) (node (lf 15369789603) (lf 7674566185375712411656) (lf 15369789603) (lf 15369789603)) (node (lf 9482770506746634698944) (lf 8781442902787499622436) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 10134560903) (lf 10134560903)) (node (lf 7315234829) (lf 16644636792) (lf 7315234829) (lf 7315234829)) (node (lf 1925259) (lf 1112497968739041288) (lf 1925259) (lf 1925259)) (node (lf 132507192090799) (lf 8781388846397831544844) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1677910025) (lf 10470121500) (lf 1677910025) (lf 1677910025)) (node (lf 1080969475564880044) (lf 8265105198911463276568) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1549304248956256280) (lf 14764925020) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2040055) (lf 120958090969136) (lf 2040055) (lf 2040055))) (node (node (lf 6375612447) (lf 1008911878976176192) (lf 6375612447) (lf 6375612447)) (node (lf 1126003273486450842) (lf 9150539916047970631720) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862815) (lf 1153057308252569680) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358985967) (lf 8781587012478017601562) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 125905692565667) (lf 94569274638376) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567473) (lf 1080987068756918336) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008066820260004) (lf 8117360100739585015816) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260685) (lf 8191345250811324891172) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110511187370117) (lf 3244381) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577741) (lf 136354475212896) (lf 130304007577741) (lf 130304007577741)) (node (lf 184724396580942) (lf 693631311851765772) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507191877809) (lf 9445624755439914237964) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404224882845128286226) (lf 1966219) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447589) (lf 8265006121918684200988) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846119067) (lf 1071955127940530202) (lf 16846119067) (lf 16846119067)) (node (lf 8523833403) (lf 130855172161606) (lf 8523833403) (lf 8523833403))) (node (node (lf 1318945) (lf 1144037459983581280) (lf 1318945) (lf 1318945)) (node (lf 68723839311917) (lf 8264952087519248678956) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838175) (lf 8117197971152999383048) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808609) (lf 6936768493214165762080) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 3154452519) (lf 13423181868) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728417) (lf 1035953272043389028) (lf 141300197728417) (lf 141300197728417)) (node (lf 8120999977) (lf 8191345235418162102280) (lf 8120999977) (lf 8120999977)) (node (lf 3440927) (lf 8117504237917893689392) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 8781650087062056714310) (lf 1106053)) (node (lf 97318121808009) (lf 139649654702126) (lf 97318121808009) (lf 97318121808009)) (node (lf 15302557828) (lf 1135039062526099552) (lf 15302557828) (lf 15302557828)) (node (lf 1639378441399517284) (lf 130851279847436) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 3154370567) (lf 3162479) (lf 3154370567) (lf 3154370567)) (node (lf 131404458762415) (lf 6346391613663047041048) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832804051) (lf 1112503466565697548) (lf 14832804051) (lf 14832804051)) (node (lf 2023603) (lf 114359544709146) (lf 2023603) (lf 2023603))) (node (node (lf 51129237069837) (lf 783713205909569566) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023575) (lf 9150539910550412492830) (lf 2023575) (lf 2023575)) (node (lf 121510733455517) (lf 1062947929356861476) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658288700) (lf 7674566195271317061658) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123708011454623) (lf 86871887822876) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084401006900703232156) (lf 131954818531374) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345474257) (lf 6936669400828223897608) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224751841) (lf 8191345248612301635616) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 8781713149551467921500) (lf 11074084997)) (node (lf 1342130966965354530) (lf 117660629778496) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 13490512009) (lf 12013600776) (lf 13490512009) (lf 13490512009)) (node (lf 1080994218402152620) (lf 8117288045344570212364) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783085) (lf 900815593186639896) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120885333) (lf 16577331248) (lf 8120885333) (lf 8120885333)) (node (lf 16712114389) (lf 96768029491236) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730829) (lf 864785690951942188) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416524441) (lf 8265006128515753967656) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 1112503470458011718) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664395965) (lf 8781442897289941483546) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351717) (lf 94568603549726) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 9298167918430513791028) (lf 12953575599) (lf 12953575599)) (node (lf 1053968771944571042) (lf 9445453616455050592264) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3195139) (lf 8781496945983028166692) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3178833) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350157) (lf 123159530176596) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449747535) (lf 1112503466297262088) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485287) (lf 8191147079233580695564) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 88520954929289) (lf 11678081070) (lf 88520954929289) (lf 88520954929289)) (node (lf 483379) (lf 1144046256949018648) (lf 483379) (lf 483379)) (node (lf 8255152219) (lf 15973376110) (lf 8255152219) (lf 8255152219)) (node (lf 2039929) (lf 140749300564016) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550798358) (lf 1135012668542779456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026797) (lf 1080987067146305576) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699579551) (lf 1112518865231642718) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358756543) (lf 9445723842328297963546) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 125905692598437) (lf 105564391079976) (lf 125905692598437) (lf 125905692598437)) (node (lf 96716463925156082222497824) (lf 1080989267780206656) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449927751) (lf 8117414143935113560072) (lf 7449927751) (lf 7449927751)) (node (lf 3211535) (lf 8707863092075386617892) (lf 3211535) (lf 3211535)))) (node (node (node (lf 900812293645844612) (lf 3162463) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304812884109) (lf 16107995236) (lf 130304812884109) (lf 130304812884109)) (node (lf 131956429430984) (lf 806232303625043980) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419117745) (lf 9445669791436188024844) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10404369013426501148690) (lf 17046790270) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1098979476296319140) (lf 1080987066340999196) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605909) (lf 891800691847618592) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980598971) (lf 129756331606096) (lf 16980598971) (lf 16980598971))) (node (node (lf 35736342749209) (lf 1144050654123114616) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187765) (lf 131954818514988) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510321745) (lf 9445363544462503018504) (lf 6510321745) (lf 6510321745)) (node (lf 70926889590849) (lf 8191147090228696973344) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11745419427) (lf 126455380754476) (lf 11745419427) (lf 11745419427)) (node (lf 141300197630113) (lf 1117019164847833190) (lf 141300197630113) (lf 141300197630113)) (node (lf 197920146882600) (lf 8707863076682223829000) (lf 197920146882600) (lf 197920146882600)) (node (lf 3277089) (lf 8707854091473201627184) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 8191345275000580702288) (lf 1138823)) (node (lf 828759099802173604) (lf 125356405981236) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12027736546106338197510) (lf 9372081019704308629600) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441399468076) (lf 6936669403027247153164) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 148439304618014) (lf 3309935) (lf 148439304618014) (lf 148439304618014)) (node (lf 130854635831471) (lf 7822131139562495524888) (lf 130854635831471) (lf 130854635831471)) (node (lf 5839151175) (lf 1062947927746248716) (lf 5839151175) (lf 5839151175)) (node (lf 1859795) (lf 130852219371546) (lf 1859795) (lf 1859795))) (node (node (lf 51131384602653) (lf 963857191004717086) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120639541) (lf 7084324435803647606824) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 891811144321777712) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768221) (lf 6493992588950267789338) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123708011454617) (lf 98966515908636) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298010295745849426076) (lf 9298167915131978907694) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1153045214564942032) (lf 8191047997842755108872) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224555201) (lf 8707863089876363362336) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1351813) (lf 3162439) (lf 9445795937305731367006) (lf 1351813)) (node (lf 4094042157) (lf 136352327729216) (lf 4094042157) (lf 4094042157)) (node (lf 745551) (lf 720650710592782344) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 9445453618654073847820) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 3383707) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607919) (lf 8265006119719660945432) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120885273) (lf 16577429564) (lf 8120885273) (lf 8120885273)) (node (lf 16980549813) (lf 120957285662756) (lf 16980549813) (lf 16980549813))) (node (node (lf 8117414157133615939724) (lf 1116987274916986924) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1531963) (lf 1026930677478359080) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664186958) (lf 1062958375723958342) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513900345000124) (lf 8117459189826991996954) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88253503491431971867082756) (lf 13423067166) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 1080969476167958586) (lf 12819325087) (lf 12819325087)) (node (lf 7315693605) (lf 7674584199774221926408) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 8707755005684329529380) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188963496369373188) (lf 3293521) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59927477723173) (lf 138552693194836) (lf 59927477723173) (lf 59927477723173)) (node (lf 647239) (lf 1062947927477813256) (lf 647239) (lf 647239)) (node (lf 1144046262788374702) (lf 7305757406889440149516) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 101165338640520) (lf 12885450816) (lf 101165338640520) (lf 101165338640520)) (node (lf 1532083) (lf 900812294920142876) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 806241100657721370) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284664) (lf 122058407919676) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606352326807) (lf 16107765899) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064504349) (lf 1080989266169593896) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144037465621446814) (lf 1153057310265835630) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881521099734106302) (lf 6936714450018637217824) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229502117) (lf 125355600674856) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421857) (lf 9298276011418640646208) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143297191) (lf 8707754990291166740488) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326223) (lf 8117414165925346115632) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 1062952877965025420) (lf 136354877866086) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131956429430984) (lf 792710503654096908) (lf 131956429430984) (lf 131956429430984)) (node (lf 1153054011731607728) (lf 9445723834631716569100) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 120407194820755) (lf 864774700667502616) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564857) (lf 1080989265364287516) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 1112503467907874848) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 129757136912476) (lf 16846250171) (lf 16846250171))) (node (node (lf 53330676293661) (lf 92369177608216) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399665309) (lf 1080987067414741036) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332555735073) (lf 96766150443016) (lf 53332555735073) (lf 53332555735073)) (node (lf 14167680482238421270592) (lf 8117414157129253093408) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1384489) (lf 139649520484396) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595480224) (lf 1144050658216755320) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 893035) (lf 9445795890026731372552) (lf 893035) (lf 893035)) (node (lf 3309861) (lf 8117459208518689669180) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p38705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc3c06e516391e61da447b454ba2a63b5c19a83330f4a455447988cd0ed223dc2a5915d897e23923d2c7a511a144161db9104a2a705f48a988dca2b7020403f915d1c3a047479851538f4e23ba8a4c2d701ce0d0a45ec2d706851e960be816f010205942a688bd11ca23741dc87a502c623cc05d84bf119922f60b7817d0646237241bc08107b30c0c17f8162864702048a4417d82de05f476b876d0646440c47b4323a2b623420bec76722b6454c0b7808100fe234488181650a5a23dc36486e722c20ea43a688cd117a05f419188bf119e20dc09f835307b14586040816f22bf02ec0b182ff01b9457608781131ca9456e8a983c902de020403f81450276444a8acc47511c1454e8a991590b1a3b5c89a876d0eee23dc47986d1169945668a9915791a24556040814f028e3cca8a9c16f0102440c0b2858d1dae1db447b46df8d9e0ce436f515189b6054c078514f861e10028a6c19d07fd452e41f888aa2930ee4200830302c5451e82a87c8a28b131c4665143818e450624184b0a27f0f0c14c831302c544f642188ab0fb144ee43b88af10ad20ee41d883d117544e60b78081004e006400f913702ca155c1e3816315a2239c0c088cca26f23440bd88e6a26b23440bb88cc903b22b440e5133917e209247dc17b11f544c60bb81811241241e4b68181120d44be0f8829905fe087a896c3c3053144ae28f9113919e444c4685129810201fc71c81531c35364608b8d90a24f2374479877111ed44961db911ca0d741ac46751239c2e44860878e9ea23f1b3c19c9076a23b07c415d8298a2371b3c36f51198d9e41da88bc6bb0c5a1cea4b4c3c50cb925464b489710ef62542874c6bb21d143ee3bd88dca1eb0cc41dd82c707f542ae85590f521f544061e0910085d70b5417551158da21bc43ae511382e62372885c08100fe442c0a78e13021e3a6a888c08102ca01fc70d8e27029e234286dc51f033a436a887c2dd07160ca435f82f4a1b7020403f90daa21b0fac3a0510b81023abc884c1531d19441e47a877711b9441620083010531440e040854f02c9440604082df0dfa0d4287fc07f058a09fc03f802700320b1431781e904f143f63188740a1f725643bd896ea1f31aec39f50f782f2246a17cc2dd05f143d63b78771129d43ce32a829c9073020416f8838a1e31bc439e50ef85ba0ca417a50ed8c5e07a2875c10f1d2543a6316873ca1a70454753416981760f1c0b1416582ca0c3c0b4506b810201fc869906aa1cf0614872c7cb21c722c43fa50e19d26045c76e4f1b86823c6a86ac6bf0e7d41ae040807f20d5434e86990d4a0d7434c74c4839876a0d2240fc6cf0d720cbc36f481b8b56179218ec839116e206a176c6fd0ec1080e18e82d50416080c83582ec8f7b1ef440f82faa1bf07ec32985e6a1bb047474650db872204fa86cc6f10d49435e36182f687af20dc1eb50d59d1a047470150d3a08e38140898e10a08f045c0878eac92ef0b7c82342f785ba0bda4b9c247049239624aac97312ee1db44aa50478dfa411a7d6cfad049e3902558c24f0bfe186a14fc6f10ebd0a7614e830d053d2aae55884c115551d16272810485e70b7417947418e8a1a243a050d185be1bdc1a750cf8daa02fc24184aea19b1b3c35a8b4ea1971aec3a190c98d32173a863c2df0691430e36790c2a0d31af43a143dd874a0f7417d9069106d2d2e3678b4a88071b4c0fc85b30bc5038e344869b0935036e071830301b50ffe20182ff07fd431639687b30a46430e19c86b70dc5430617f830d044542fe5ec8c290eda30aa85ec133007a023a3cac79507761d8285dc337044942e601d9098911303840b083188f771eec444409180fe09d401d8090a16f0cc411290b5861a0fea859c3350dc942c601e8412a15b1b3c85650af80fe00f404850ad86721b92855c97712d61dcc4aa4b5196a20c3c3b150a98bee22344588884a14f1b5432684510912154437d84af061e1d825a9c26701212d4636884af0d361d72113c1f50bcd08861108301044d2d3e19c86e295a302ec05c855b159b11340154ac995922b3456884b515a52d3619d86e496970cec3714acf959e2d4c5ac84b5169d2b3e5678b51096e2d32567c4bb09822d2a564cac7159e12dc5644ac78976130456350a583f616ac2f150a38d6a1b72850c03304a6427e043909d8562426e3e588b1101d426603f8090a12f22bc40150958f9e424e44e8870a12300c4105806090131eec404508f8c0e1142846c67508f91ffe43f87fea117139c35250898cce181c31b508791622012842c04b21070a3404e5081813a41468288804a0ff13ac228507d840a41ee0228060a0f318041458232a0ef1acc3705075866e087a839c8b7114520fe457883ea0e31fec837c8b10f8141b62ff8618a0d70bec40c9069917e207a833c21700ed419640188af0f91418e025809ca0c3199c23d4b758bae2dd2825c3c70de2412a82fc09d20bb1104119505b8f92416645787d4a0af035c18c5055915e1f8a829c7e520a322c43eb504f912621fc3e847fd91561ff2826c5bf0c31412e368854f0f121d82824c6d303ea0c62823c3c106a141161e086fd0699076e0e581db0055410e19b80bf0962037c0298071085d309e199819901b92d8e61385eb16c5300e0fa85e29597130426384bb1596300c0eac0bf095d07260e481d50055) (ReplayFast.packedGroup 6 0x22473551b9888240748c191b90c3546f61a0918306e6200c457882ca37715a428451838882460a8dcd097111546de77784611dd546d62ce8958a367167423e518ba316378a8d8c27f13f146be220901b1cda44748085177a02a39a48bb8ddca31346246f051ad811e024c01d827a9e8b3d143358f46a35710fc335847d0ac6165c2848f84a353256480e51a7a1723efa8d2c59108f9468e706811b1d5120c644e8830a343096412b8e6aa20f45c48838e32a33f20d43e9519d88aa3baa8cdc89d0fed466640188af1019465e458886ca32b186c77651938abe139c8c8c6d50961463e1a08a32a31b0834030518ba03a45dc7375189a03645dc73651878b0a11ca8c2c891212614228c1c3410469460626f855ca2ff137c3a9858d0ab945f62c48472a2f71af439e5179823e14228bbc02f22c545d62c18472a2df046c0445001888240548b79000a2e704cc047517188823e247be916f84b2186a8b6c7cb111a110430d8ddf1cd645ae0178086a2d311cc8b3c2b522cb205442f5163888244c28b0c6d50da215828aec6d50da215628adc3090d42178a8acc1350355455e01780608fcf22743f351558cda197a8a9c7530ab9451601c8078a27f014c21b842ea2730a643315137840e4282898d0f7010d44ae13282c8a23b1c4c13181210c36441e8278088a20b224c439510387ca0fd418c510185c60b8401550f7a09e186a879c20d1685436e10689d89f2f15dc2c28f96a16715dc73c509f805e083484f481590fe205283bd077216615b42bb9034a16741dc8128565205141de2b785830af2407a04ac025003602527f0d049085d3f7e03b8075066e03727b7c03908253cae2bf8472912721fc4494f118896156a568c64d08a125e606184ae85db1b441e082ec8ec31b443b04339867208924b6c2dd065a0bd21a4c08105be0d224acc66b08f9255e09a849a92ab25544b689570ed225624b6c7710eee25e24a7c05f124b1f5445787be92370c0c17f816c9233441c47948f78b1e149a45fc04310ab021c3e588b10f82017a412c85508911fb604386e188d60d963e9883510c10d261df834886870eec1fd43238af23b3a0bec17d01020d9476b88f5123206740cb8323119e23441a983e907be246c279834311b60b7c880835111ee1a4434487690dc223ca1a1c16905ae1bac1d580e70686048e41288bf0fda048a48dc8cf01023b3c28088e31236236c0738e909237020416f80e306a1246647a83651dae113447389130ed60cd447b88ef22020eec87988db07f6235c8b58527119e13fc7674907920e245a48ac8ab0f85244e479877511cd240e36790b291f71b6447946e58682236a1c8c6cf0dc90d960be83ef1072113c03f88f511b60c8c481818f11a2244c1b0836511b2235413c827f03be18d43d188f311f60e42489c8d107de0c8c22680811e5623ec0a988f31fc21e3c2ae490391ce23d42268527119e13fc1b38fde91f70fbc19188e71072236c07388cf033245121c8c8f5010201fc795836106ca236446a827903a6077c46985ef11d50c8e41c88db010206740cb88cf11a20d9c0738f2a82fb113c1c888fb06461e9c0be829d076e0a640fd865a82fb05a4227865f02f90c8e0b480811e223b5c19183ff220a240c20083b511a2235c46d80e722d9240e1c888fb066a458c47a48fba2020eec88188fb11a10e460b480811e220e440a98f7711ca44041dd88fb82d20204788807f1c5e009c00c88db0682039c7b788cf071a0e2446a822b048e235c7ae911d03c50e460b4808111a2059419188fb11ca1d4c0bec8d705263dea0b4c17d11ea240c0b4816f072224641ff4903920605a40b78913122a246648c816902de1e2c4729136922724640be844d15a2244a48cc17d11ea240c0b4816f0f3e245619188d0920f24541158918920705a40b791551206233c0ba817122b6239c466858d06664592481d15502d205f4481816f11ca23d41c8878b07fd240e0b4817d21b623d2472c44d0aba23942ac47878fae0606458888c82d305a43c3890302de020422681650ab2031c41b88e711ba060406e88cc920705f447a89030f0e02040b781650a9a20dc0b489071dae1e5c485c8f322ba2332483c7672232449a481d1610f0d23ee040913e8f0f05a40be816f010201fc47d89071206255c3c3891a92073b5c0be844d121645542b088f70ee21b5489a88f3120623d2485c927124a1dc449186cf120644d2483c8fb1dae05a4226855d22aa248448d8773124d23ee0b4844d11f605bc040807f226e444c2c6813a82d305a44774787a2aa41dc2c5915b0276242a0b4c17d02de02044a787870f22255c4b6817b120e05a4492494f82de253c881817d11ea456483bc16f2256169a4a7ced70b0e44e44a74903867641da47fc5871dad23ee2ae913691cb02041dc80c702c51e963d2894f2262240a3d2c7a511f623fa3d2c18121ed152e1dd8793080105f60be88e70a961e9447288cc8f4b44dc2a5817d02de1e9289bc16f010205948ab48e582de02040bc88d10772058c06384bd11c91e9619987a501b92b46293915a8f4b009c00c801f017e2b422a5c17d02de239c46e9137030220dc46680bb01b905f62a5817d11b9152e3d2915302de152c20083b522ce45a488283ff11ae236c8b6c8cf22d70e3411588d4a2d305c44665167a2a605bc2a591658802)) (q (ReplayFast.packedGroup 6 0x22dc413487f90fe232a419c87f106521de44e88c890cb227443247b991561ee2434c8ab110d218e4558862908722ac42147e1915e1f823dac8af0f69219e457889690a722bc43b468591521a12428c8a70d09213e452868489bb21a426e484d90ce1372224c8510891212e427844890472134224482190a611223f0c84b08910bee41182fa8f6f208417d40a98fc202a200ac7b700291ee63dc80148f6b1ed400a515b8102059287ac125011d418e22f906292f3122c4bc429f8da20a7a86fc6d321bd206e369881a8f271e4c87a47958da21e523a2c0810e892d363678b4ca1471b3c8514b4f8d9e2d3a852c6d32149089e3698226820f020408341038102040a084c0810211042e040810a8ebb1b443ae435185be0d421a7c2df069d1d9636887648ebf1b443af410581020412049c07f0125023603f808c8dc71b3c37146dd8d9e1b723b1c6d10ec502c617180b085eb0b7417a45e58da617922f0c6d30bc1300e3698c028bc71b4c2f145e78da6179a0dac2e10369023e03f808e83ab1b540ea44ad8daa12b2257c6d5095d12ce36a84b28d2f1a5c8ad489b913621f644e887ca45700fc24c92298b9a105a913c7491855480e2719202a44b1b6454052238436084c0ad8159063148862508449083a21344588840913f21fc44f521f887a104a90ec7490c8d48660279218a4370f8414b82d0a433014418c517380fe45ca90bc5fb0c8d48562eb85f0a427137c2c7855a905f01fc099882ea42312e402f47d3805e1f4a3e3c8350f8d483e36c8be8a17b01fc85e47d3810a01f63e9883510c211b203dc07b002e01f2906c6bb0e79482e2cb847ca4131c4c2845207808a455a902c0d30af6062a839c0451e3107b617d868520e620820f2c1ed003a0792901c4e10d4943c6878845b08ba409a8e1c13f13353c5e78b811b23853c5e71a81151e2d46de40487e890071ebc40187b0a1c7169c2ae47e591621f923fbd1b70fed21b6871886c9c3f3cec7188e1f0226398279dd203021e047479d52039efe045c7895201841a01928ffc7c10f9722c43e551fd83ae08828fdc0d301b626428fcc3d51dc947de01f8412a3eb00bc8e7504585be41128f9c4df0a49142e261850aa3e347c473c81191c4d47c608a81211ea547be37d8760a3db1c4c30d509b805e0834043909b056947ae2dc81e8a3d3164c23e51e7841a275a1a6c2df077e0d328f2c7cb11621f0478cc0d300bd386e70d811b0222047c7124e1b9e32048408c8e1a9e3338dc08a8f18a30b110421f87132309478e34c860f0bca198a8f0ca4314721dbc51f51df8b0214224acc59112b1477638687131f39476e0028232a3b3466c0c151d7879a0aca3e1c45f0f8547561e78372902f20d440b51d3834e068c19983faa3a3120c3525185a30a186a8e7c20d20f5228e4518684a39b03d40078236a3970d046cd51c986823d428e3c02303cd471601181e28fe3220c3f851c38222388a8dfc1111d2d46e62dc8618a36f22743e251ab8a0a46868cb88588f871f0c76c488d911a22c442c4067841a019a8a9c3f90fab0c3c06f47c38faa454c8d08eec80cf0f3406982b5102222ac3e1806580ce000403251a3819a06a28a9d1530faa468c8db870d237246aa8dec30f07f146e62cb8463203146de2319014a31b010c8c651a9a352148a8d7c499092e462a8d6c7cf2336062a8d5c70d1de211f433591b6a35312648d3c4972329468e8a987d51dda1c3477887050b16137c29191a3228745fc3a985590daa450a258c5590daa031c25851a388ca3bba1a5c2df06951f8e3f188af0fe546863898ee891ef137c47b47f9906a1fe28cad18b08a1450636a9140a317183c30686a4a3070f340c35177a33a118c80250f1a03a40242309004a03b115c22a90168fab1f5476c487189be45fc878855c8fab21c43ea4f458b3211e2438c23b04a209648d391a08fab118c77587d522a6164c23e87d510e2454c8bb84651dde19ac3a089fd00fe0a94220827b0076023c08681251e8a186c7a1901d05120f3c8de4f4588ca2234458880f05120acc1e791b91e8945de03f82a5026646b2837d06f1119454e22c8ee693ff16548a948718faa1164773887108ca118c8bb918313fd46263ad855ca00300dc06c821900f927fe152827f200223544fc89fd13da1d9c3a0859913e6240c4fd876f13fe1bc456883bb09be1d828c1c4591dce118c1e79000a2ef46bc8b8c59922db10ec23c5001854a09fc46a89f913fa400433590190e820a2426f89e9220f193c2285001854a0a7478ac28913d121c68b688b1101e470422c87d51dce118c8bb859308ca46241e78959231520163a9865e90071acc3a147d5847e1f541e684410512460a37bc6f706951f56402810d220e01fc22c8f8322e2222c44688af11621f54401880f1e2a36b4417c035011d201611f910710e20a241e6807f08b2110421f82b3237a203c40688b1115e2234402882f10da1f5430d8373200e3d0c19f846508c608cc80d9001001613ac04c8145020e04b480785090b02158c8d4487188b23e0c8b88465111a22447c588b1113a203c43891ab1f1a0f3c8e051838566203c458888d23293c568e0804308c63e1c2328f8b079e3e343a9859108c63e1c144918301323c540a284eb0ab9441e8d191a1220e0f348df88b1101e470614482b2a37f110444687cb0c36) (q (ReplayFast.packedGroup 6 0x172c90f53cf835e070a9e6c84310b54f2e8d0850ca793060430c53c790be11b29e2c02f278718648278086a78322949dfc365010d4ef626c8822a7770ac404f93b9a0b220329dbc5ab085d4ed61449059212e420c9d9c00b270d4ec619680dca75f41649c853ad804201e29d5c4eb02d54ea6121845f20394e9e303865ea747082c9d152a1a54203d29d2c43d21614e8e01885bf263a4e8683881c2a73f12842a0539d83fe0b329cdc5ab0d494e6627484e726dd4e5e4498820a72b07dc0da53938bfe1f829c8c04b08be026a425c84310954e3e2b8814f08c6012c250854111024e363ef932ca6c3034c9b0538b8bfe208a9c4c28d013d4e1e2ff824304654e1614493838bfe08ca9c0c33f046d1bde08486f70209420e2329082a6ff04b4047537d8e161604286537b8526418a37ec5270a4a1af437986a487831bf41e0875ea6f30a4c8409252a6ef09bc84c53758906126a9b9c0e30c214dc627784ed26df17042e386a4a6db12749b5c7530ac14da68498448a6cf4a7499687df10e94d96929905120c54d8e0a391e2a6c3010c99b535f83f216cc0da535d818e12ca9adc5fb0c314d6635d85cea6af11843f05355897206129a9c48b23214a762b5929ca4c741cc022845b0942498a9a8c45102121bfc1a5534f89be148a9a6c7c10f9648ba9a5c4a5091d1a1645e882b0d094d260d88318a68f1804119523988ba48e29a2c26903c94d0e98084508fc713640a380f10fc606128f2c04323c94a1e26c8147250e03c29a0c02303d14cfe8c59322a67b15842ad933b8ea6169a99cd051013d4cde0a78571265a4cd60c29333a3361f6a998c05706314cb6231932ca65f036c4bd532d829e026a995c0db13154ca6025845f028e043c993c09b20b60212992c6072647020483f53218a52042437bc3bf0ded4c7e2e592a2a63b082c83d531b865a038298cc0d324614c5e2b48502a0bf0a240d7905ea62b00d4047531384ea00ec046531184de024a987c253010d4c3635c82f4a6171284981530989424c1e2eb8be29fc3118c0a9809e914f3f8445353058b36149a981c45d0bae106a980c60b25ff182435252278db2489a97ec6c305f14bee0f181e70b920bd297cc41f0506174432e52f7848e494a97ac0390b9609a410b841703ca079c362802300e6036417a486f908621ba979c4a10839494e30081af24a54bc6187829ea5df1b643be52ed88c643c2975c1ff00c14ba692c892500b94b4623192d0a5cf00a40f352e58b9647da969c253040a4b4c90352e3865e0bd2970c41f227a418a96fd16b23fe455a96ec62708a14b6e27686a4a5b318d496bc7332406114296ac3bd0ded4a8e303826925454b4e8ff916aa5a3054c04d52cfa0b24ab2966c4a114894b2e42087cb01154a2e01c928aa59322c403952c78e5a18d2454c7d10f92202482c88a8a58b10dc2e58f6e9fc319a43038053007210dc945841100ee10b406c80d7219e3f843ad82970cbd229e0298039086e4a2c7b7841100ee170410985e3114d4b0e95692c18fae1f2c04452bf8f6a4ae295ec32b0d8a0bd295dc26f215d4ae63e4808aa56f00fc2e58416a56b1ecc3d892b38de21d92958c3c10dfa1d92957c5ab0bc54ab61449062a557119414990f0a553419411952a7890612ba952c607254719a431b525988ca4962950c7e708914a7e362896ca53b134c282505781b2415a93cc4d324f14a6e8cf8084914f229c21852998d8a25b403952978a8221f442252958b8e18ec35e84168be317d40dc85f0918b1fc4462874ca5271af439f5291907e1efa947c63b0a42105a946c00b01314a2e21b805300e90d363a98558818b1c041a640c1818203140155289a0b2026a943c7e70fb6026a942c7050c394a0e3fd81c2a5031c2c30f527f804201d293ec1af046549ee2df85f2a4f3159428252778f6a1efc03052758b72104a939c41124e31b042e7526f8922105a936c053005549ae22589fea4d31c2c30d5267a19e10b2932c28924ca1f5c04e5265a10e17fc1448823002608ca931c7bf107e107280ec28921024072930d25d0465497e90c8072a4bb202c412525b807a023a92cc0432105495e2cf81a2a4ab0fdc0d45253852608ca928c6630abe10862e8849d0841493e1fb866d05a149362ed85b6a497186c924c4470a11491e2e285cd0d49491627589fea4871d4c3d7524181ae22c291fc03900a610dc03b523d85f6230a91dd05509b203d400887e0a473175c20f5237883e48d63229233913e211a918c04300bd2bee385857915f548be0178084a45b128445751e38086026a8c0c25b22d543c6021809ca087021c000809ca03b17fc5a9c28904692d4637e83c106952b1e14690629197054c8a888c98012026a45bc5fb051a191a45ac58f230122c6109821b063122be025841c915b010c3e488aba0b20272454c09d001608ca444c0bb11111a4634891e2914f120c82148a588a611b2451c23d12e522763688b50910701fc5a9484f898e2b1a3a6c6c90e991d2e364874a88431014210441b880a106a20fc405083d0ba616a82e8883b101420e46f785be1bda41ed0f108a64072415c83d105520d6456884e85f722b417d480b906a202a400c83510011fae41a87ea8fbf20d43ef48239162208a00ac8b100291fee45887fa89bb220c26e4897916e228a054c8b70151221e45b88b4904f) (ReplayFast.packedGroup 6 0x19c22c8f451df153d6102806080cf116477c80671b1a00e421d84132a0253d4777550188b23be40338d8d08762c8422d9500a9eb014c8a2c42f0b56178c6018313060203748a2406788b23be459080670b1653d2a7cc43508f5458e12d808680cf116477c847d22c6385c02d8eb31642116477c80db215e496c069823b026e263477185871e1e19dc0338ed4a2c73acc22c8ef9005e458c04287cd122a542ca7c8476aa1710d48398eeea9f300bc7599163010a1f3448a805b08b23be406d80d3158601942c3820d29f154262e085c72a0f480c29151639d662c84086810f02363a7c77184e50a4e1c1439c8f0b049e458aa82c7cb2a07090404355019e0e53fe2c5847896432c84a7ec45f1ddd53ee069898aa9f33c3c33b8ed496432c84a7ac4631e0d53c606384ae97ef10d42084b21964253c45fb94f5082153de21c8fdf80ea10b405f8fdea9eb116421a8ef8a537142494d887497ef3c2c01e8bf7007e3b125fbce1704c211045fb54f196423c2c22c8ef9088210d4a78842d094a126c3608413216200fc70b8ec529e709845fb54f188b23be421a801700ae104c360849b0d3e12942f1842aa9df02bc24754eb8b2219c423b4b2188b23be421a847b08b23be421a92e51d8a19d476a8207047a19c47878f0119ae33642bc86d929d653bc3108f6f04422c82a77d4ef08a2006449f92950db953be2739399081e18eca76c6bd093553ae22c8ef9086a4b9476286751daa081c312862f1ede104c1108017003210b42288545167953a62a28478a9a7161406994d308e5539e11d90aea9cb091c76254e38e5e18f2a70c3e7042a0b4a9e8c4df0b1a4f42a2ed45d0111537e01793fea6630154998540d825a5032a6ec8cb0f9111c62c18470a9b7045446554d9807a105a5bdcb81098a2deaa6bc85d08d55356144809ca9a74f5403254d186660ff2a67c30f05fe03824d3c9af134a12dc4d353ff808611649ff805ea683005c9a04855808600bc42a54cd935e13044d454cb883e4f3423654c988a6161423554c7805207a2a62c57508d5530e9a08072a9830d5c50d54bf8072105aa5ec45f115d52ee22c846aa973054c8f154b784ba022aa5ac51b0d7a1ceaa59c137011952c6038843ca95f12bc42754ada48e52ae01f8416a95309a4a1554a780864fec03054a58ada11aaa4dc2df05ba526aa34d4691ca5528e09a839c817b02ec0b640b9817a02e401554a188b202724a7c043129e0272a4fc043188d527609a87310a55526e09a83ef0e620e6aa4cc85708d9232e82a905908c6232aa4bc66528555256021804b1ad5524e025942ca923030c015548f8bda293aa46c5db0865522e36986d10cc52fbe36282f697c3010c04c48c18dce2fbc38b8887910e2302560cac117c22b0c25d8ac497c312fc25e8be895832f8456084c717cd522615581ef07b9521e82c948588b2027aa41c2fd0dc55206025845f014151fe2b6947d88aa11c2a3dc45908d951e610682071b8951de22594758cca18d2a39d133116551c6225946f8da61b4432d546d8096010c6e5546b80860182829c1150111302e02a842e980f010ca164c05889a0c2c600c05922012b268299150909f2b244278c01097a12e46034c01980a130c605484f898a213c25f8c0097e32d0c5f885ef17f151a62508e56a8cf19ac23b54658bf6115c3f0528980864a243e451558ea645529f1d3e308dd518e0a2855aa8c32324078545f822e1364078545da12a1412a2dc85908d9516642c9452a8af134c22a8822a8ab012c20f54538aee11aa946c24305120acc407880d210e41649469386a8831f2c82c94410109514603a807703e241d2a27c03526ed51363a48542a89704dc1358092a1ef43dc045544987d60b3aa23c1290e895116275815d0ab54b2682b92c8a88710e423c54418002026aa1fc5ff046d50f6022841ca8771d8c3ae82ff0d12446aa1cc1fb0bc550de27581068deb1bcc37a8450a86b0ec43a55433802e008c0f55431851608d2a17c1330a49433686690c308294f0e3d887af0d662d3a5fbc0330b7e4f0a5f9c59908f92fbe373874a96832b443af4b3f97de2d145a085e9167d2fbe5f985ef0bda2fba5f9cbf70bd62fca89dc45508d244ec29f542d88b211b49f2809ca857181c31c54298de21d828ddc4d32375509e26f8450a43f00fc90f542580660984043542388ae11b29ecc40527b150863a98660a83f506491c541d8be6506e3dd8846a8334f34452541784ce0232a0ac2930139220e01d8882a8273c442ac83c70ebd4c869908104a823112c31b540f825250362728524a81716341a65409a80a0d949ee5407893a0d32a02c02f28070474042540188a6161483993ffa7aa11aa9fec13326214fee94487bea703421c3e585ff049e208c04384d1000a4e0408440eba10e1f2c2ff824f1046022404380eb000a08da9fcc44927ef424c28152ff8c7a18dc37992fea7eb443c0f253f384d20b4a95fc247035e4afa9f8c12902ba069a9f7c52327db182c304849927d7125c352505ba0b64aaa9f4c3f705a54f9e0a3845927c211aa9f2c7df10c14f8e3f08856a7c3215c82c91e2a7b709249ed53df828e026a9eec57f08d54f6e2ff85bf0c324f3c400c80111294f6691c85fb10954f5e018931d114a4f563e38860815302a43db53d3848e3ae29e8c72d0a454d162e59344a43f)))) (q (q (ReplayFast.packedGroup 6 0x1b8aa4ec59b293949160ae9244acaf00f42084bef865a2fba4bcc6d512f1595635a86de9517180411b4a439512290c3bb8a8aaca70fac169565189ca1142b27c0530872419ab26c5932119592e21c847aac9313940948526ac8f0f5415955ab8db256aab22c859230d590e39c962aaa0b541442c44f789ee185ab20c4d30a8125a64b4865aabc700dcaf1563f894258f636c8be6ac7710e47a25639a43201d2b1bc5ab180558d626f858f0a4958ce21b8f6eac6310ec7b7562f8b2e11dab16c4e326dd53f622994fcac5713940978528ac53049c1a2815b02054906b148075248201dab14c051009e415c458807aac4f057427581270209589613b90989627128458956238ae2128422d8540ac43162c23e561f8cea11eaad6c4f90fc14216025845f2b5a4212833c03720cd587614690a0ac374f741b295a0ac331164a29561784f642baa7bc03500a653da9d9c85720b22164843828927665352908d211083914462888450a98b1154a62561580864cb2b09c2750c754f6e01893daac2300c4102954e931f131c4c7560f931a12fc530560d8d6e1b72b05c8310f7d582624b850f23294e76141939cac0f175c5255605805e47d48ff9162ac071014269845b0fc14f6e10593daac03245442d9452abff137c2c788aeabfb011497954d78a0a115484994d6abf7116408b922f0f965162afcc039086e1042afbc20b006255429f0c45902034f849ee40c582020312afac205047a010c018905f00c155560a784630ad6134caaa55f388c6026a82fc7bf20b21f04843905ea0bb0a2482e94d4abe3012c9ec55ef890612b2af6c66f29a310ec23d52d5832653421c1c38325a94a861a0860125414bce22d92f29f0302fc06e4f1b8ec60bb41dd839c9e27020478d4e1f9e26054c7c047178dd61c5a41dc08100fe1c5670d8e1e87b70c94354835b0dd60f6c41d8714abd70204863834f05fe1a2437155e98d560ba23ccc799066a4462af3c2491c75579609a95ceabc7085c0f355e18d661b72addc0812b75577e37588bcabbb0f143b1431d85d20c741ed55db877a197aaecc0270032207c85681e8abaf1164944d289245d575635a8b4aaba7044c04c55d1a12e415411a8231088e003c07a533988ca4ce4929556388ca558aa9bc46f10b2215c3e590592085451e26c9537228e0222ae7c7310a4d1d3618982a28ddf1bbc3a6534d805e010c9a68060a95319a4a5455cd86561b0c0ec82f6ab970d9404452f98d724be2ae4c04700920bea3d2c16f22b61e9297cc32f0dc520c622f92f886eb04541a0808b06ea20c43e755c78ec2196aae2c66f17e5570e36290eeab8319cc3978638ab7f091c3f655bd911a186aaddc3bd218d56e639c8638ab6f003404e55b5849e022a961c2412585247e2998537123d1e3e473802a86870cd43c78342a2a70ccc0cc9152ab671b6453755b18d6e2d2aad7c1fb05411d5e3ab81610ab956b689e923891370c3c25746498c92226c29f55ab949e56a65a690ad00f55556aaa854091031f7c44055a789b20d04aa091b728610e361c683feab4b465c28455a3813e4ee4159539f89a64e7aad0c11d0111567e01b82ef0432078aacec0352a75566e15883210565566609b957aab2f04b40465595835e41e2987c033261d552e22c8043041a552aac9c7370d49564626f858b0ab9563e128951cab0b49641469584ab1b5354ac5d059293152e623194b8ab130a24ac3d4d52b0b4ee4158557b807655eaac1d18b284d560614482b0aaff00ec1389098aafb0f3408f9204aaf709c40465159879e4562a18c601286155e69ea8472aa9f0114aa755778b2611e2aa7d54f114955d619682f2aac7558c04e5573809648e2ab8c3410c0248eaab7d1a10a1155b6023814b013555ae35c896ca7f74fec02f5569808600bc236885910ae216c3e59059122a48bc04d805f021a559e0a280cd034955963a48a52979b1dcc5e651c7802e471aab1c7dd113e191aab0c023080610ba98ec0312639557e22e94fca46b117491a94fcaabb012c91c88490fbe119404e48a18c8a202c450555b8872014c217555988ea29baaabc5ab0bc1555644087df01352ffe3a486d917fd554e36c8a4ea5234a44031555188b2010c236954fa7aa0182aa6c4590086552e23693d522ad552601a9098aa8f0a4c503507b808a41ec9489238aa8b427404451598e1e0dca3f4c3eb22b1110e2218011088a55041a087e9101208daaa1c13104d60232aa0c341023203d2a9fc12d262902660a381870fea1fcc3f29059013e026421f800901e154f60558159020954ee098808caa7308440d881e2aa6f045c0785095a12a0222a9ac21705a554ce2e485c30d4951f62b3947caa630fbc1f5867eaa5f00e420a50f78e2617ec87b552d865a037aa95c14f294d54a622b846e915f117c45755278b0a034c9ff55258c0e509c8f78450aa47230c3a652f98096416441f92f901390bc60f381e503660bc435255218bfe09341a0844910421f9c40480f5001e50faa8fc277012554761e682b4a71b48b4025938d1091546e02284a1252e1072a8cc4d9022603c2a8bc11f0ad6134c90455158236022aa89c2430bfe5446237950f911a1862a86c435081d22be41f9059009622bc04d849d28c5542e22586230a5153f6022841e80cf116477c8067086a53f2a80c24116430a2484f40679642) (q (ReplayFast.packedGroup 6 0x4f4e12593d2afe31cb42cd967aafcb0c04bf257ef93de0b1451a57ed84963b6abf5c0d31d615e7ebcf922cafd33b840908efeaeff0514bbf57e7822e232abb6c58b2ed95f9617f82a2ad075a0c6f785731be95f8e136863d0e6a4bfabf0c70f23755f7e2c5908cafbb09b4a7157db889614a2becd1e501095f2e22c97caafaf118c9fd51f38b1647cabeac10f1ea93ed61238fb4afa73e6408b8f1cafa3091c7e857cf848e3efa7b4c2471ed15f3639c863aaf9751acbe4d39d21e136466c88db0af8f215c238544d88ca136c0a9944caa171ce4a8557c582363b8abe1c49f09b95f060a79390af7f0eec32f57bda0a208d2bddc109020a0efc0b550dda1ba3b6abd9c2952f6559163e59644af730fb416957b785ba0b840f157b5828a4e42bd9c29706315ec608d8d80af5f04746c357ad821202bc35257ab84164f3ab98c2dd2e615ea63e39230af4f034c9fd57a5810e1f2c42c87c920b2116445f91e302f252eabd1c58d24855e86132812f25ce1d12bcfc83f0f9143968728084af3b0d04a1f800f01dd5e6e1f682caaf331f5c3e5972eaf2f1d1c8f087710ee629babcac5210e855e4e09381a0af2305040d552b5824204547a44b4fa56a4f0c5a786890ec95e3e2788450af1b0fdc33b82ceae8f5d1c045567784ca59dabc5c85f284544ae1f5912aaf1315cc23457878e165b92bc2c26505955e0e0a29436af03014c21855638e92558abbfc28329015df6538819d14815dee2fd8616aef3166429353fb80864feabbbc6d10cc15dd61c08108aee704847815771a2d635f2bb7d05925555db626f88aeaed7224c558576990b20604b72574d87d65d32bb3c423109d5d960299066aec71b3c36887b0aec3440482b575f88b24efabaec24f22d502ee0d580bb034d5d6e33b9754aeb30a4c454c8a9010d5d5e96d810aaeab167423f572b810e1f443e4880920b25caaba9c7d9108648b2b95d72b01395d4609481aaae9f415c92f574d84ca0b4a87bc12121ed5d2e14b87550cc12f860a2828317c15d261a081152ba24ae2ba3c10d034d5d1618080deae87165ca335741823a477e38591deae7f1b243658642ae7b13940978526a4230114908534f8b164d3a9aac4b526a95cee0878184ae730d04ae8569f82525a7a57fc5ef15fd5cde272810aa13b42748b1572588ae5c92b9ac35b05655cce1298fbeaa0b5414452573186520c62b97c24f010d5cb60878eb0aa7700eca9d572b80164e0ab94c58f09be4622a18c34128615c9e382839aae4b17ec3225723a20a187ab90d47f279a4bcab8fc88d08d154ee138953aae3b1b54368855eae370a2c30081af24c15c662eb85f2ae2f1c4c08c8508ae2b1e2c14f571390b651fab88c6c305e95c3e94f82f50d7e14aab38c03701b259c2b86c88d0c3d5c2e1db83faae1320fcafe5707879e3e52b82c34506315c0e2b1855aae0317ec22e87e0adff17ec22e8822adfb1e9c1ff56fb87761d8a428c49d2879137626e8850adf317fcb7bc24d2d615bd63949582ade71bfc1a756f18bbe10cab3ac111068259d2b77c1b30b6d5bb62ff82430c355bae11f9078add30964b73c7132dcb17ec30d524b823e492ab71c7590e055b8626c9464adbf222c00296dda12e4e1a950c4db25415b6e3a9858d0f615b668439382adaf02ac01556d585ba0b840f456d38afe3fd2b68c0032a315b3e09b827aad9b175cb4d56cb88da5b268b282b0ad8f0c4c18080dcad8b08fca8e56c38432084418c56c1850a0a1c3db56bf81760c628ebc25923ad5af62ff824924f95aee26c81192a415ae62ba8f96ad4708fcb51569b8c025a6ab5bc5851c715ad601481e2ad67224c83656b18e1a186a836c24320d95abe2ff93cf10021872b56d60310d6545ab55c0ab02155aa609684e50a515a9e0a484db0a815a960c0880ead470f3408883410566574440656a1825a5a7e2728106ad3b1bf4228569b851619128c1c3b907f121b608f856b2a2e21b48c156998236061a86ec11b1d55411e82390dd1d314b9e00d92e6a5d70b7417081eaa1d7010497591c69e77046c8754e1b8106386c79d569789b2045c284569582365a32b49c3eb07415a462258638aa1718f4a85863aad1f046c76e568d9d5a0484753568b822a35e27dbc24704963edab44c4d909a6367ab43c45708aa40cab42c45708a63782b41c5670afa37ea9dfd3bf08d95a0622b84531f1559fe3698432acfb09b4adc5347835e4d1a94ec11d253959ee31a844b0a454d5e269860126ad59e60229238acef0854b31567589b60524079567385c60b7c0845671843201ca96dc4ef25b559be225863aacdb2164a3e44cf8db2133ab35d4332cd31afc17a56678dc20212b32c45700f9598e17781e4acc31b540638318acbf1ce409a88f6a43b118490e565d8b3e069ab2dd60310ad57c622e95f086eb092c1ba5571823255c287bc26321ed52261909488a57f00cc95f528782264a1a3f1c1130fc54076121901ca0bf08f482f4f1ba22a3c6a821c45920854ce61499338ab4f08fcad35147822e451a1edc77707b5546e22d951aa71b117c9c6552b88c654aa9d4c04b2751550626c9540abb3428caec47578b2a1d5a221c013088548b622f922caa2b00bca8a505384c6414a602c309180957a633b920aa5ab0ee496a5539863e57a2a2ac0372a711bbe22f9454875b0eb437756598d6e) (ReplayFast.packedGroup 6 0x2164a208856812f241c04b804b137626dc6718ce1187926de4dd89072c8a26dc044810d2755338622c93ab021a02243e487cb20b2216404d932d028a33bc9ee98709377241c11d9873049e317cc0f9812812f241c04b89bb30e630f24ddc097120e4eac0868ce10f9241644dd824f186e338e01797a49377317c02195d7265a05144dd4ce1821a48bc61b4097920e025c3e489b701024eac0868085011200b4019823b24da607c68549b799da509466e981f04ca08ec8b78ce0812f025c67189b7195633be16f82e32e6d26de0298307061626dc0b14ce3812e416422c82df05c6338c04084e502160514b39809a812f416422c809701364cb40a289bb30e2241c22c824f2c3526ee16f82e319da618c6aa40978082025c67689b78102609204bc0410016425c4838307061660940408163049e4e0c04b88d0920f241c634807f136e26ec677967300fe00d4936905908b20b7c171809b265a0514c338ce330c634eac33c45920b2026c0a2932d00fe00d4936986d0afe1014c378ced30ce21648cb81810bfe61f2c40c267303d61f684c823b04d63384389982d0c3a61e624885b929b161be16f82e30216134427587e10bfe3552c36cd39009661bc9c84cef93761164c368cef008630da677d05905be0b8c04d932d028a33bac36c907195526ee4db89bab0430c2418382fd06166082c33cf2b19cd5a9e135813c936f31a4c36890788b2241c4db8c991193232442b8f2a99d300d493649b780fe051c22c82e105c626dc01a802b0082026c82c89bb90ae3cac66649b7999a30dc080c459028e0402483c307061603940b18c692896619c0a389b681df32bc65a830706160b7c16e8ce930f203940b180ef08b2051c4dd96a704da1ce41cf8399021a0f241f68ca70b1202640c382830fe6241c82c987cad4f32241a089b69377051c0728c99022604ec4cb49b785be26ea077c10f060e0c2c07281632d4e03bc11d9645011103bec0f814708b2043cc4087c920b2415404f809b001203bc11589b6b10302140198cb2ad4f043c0a395d7060e0c2c072816305be0b744dd8341189a09b4b5389b707920fb41158c650b120262464d05920aa2322c3fc26930e961e66749879195d31c60a282df05c631c40a7810b09d6326ac3ed1e3013630c4b39c04130494eae183830b05be0b8c08193ab2ce561ee134981eb0f361e416f82e318d232ac22c808130b61394086812f021632ec0a2824b01121f2482c809f0526423c66b53afa75e1f22c3ccc69199a3cac08e88590f960214044802d006661de11d8cb330eb0b8416e85cb03d561ce017952699d332bc6748cb4b0df4cb40a29870b0db61946554cef821613ac6684b0f86822c3a674c459289e30dc01e807f22020104137809330da478c9b1932d013a0514c37891510b63cacc38812d19d2137c149908f19dd61c616f82e319ce618c6a8586f807a01fc880804105ba034c78c8065006207fc9a28cb2b0db1f6c82c919b10ae3cac666810d025a034c6558585028e0612c0fc217303d61ae105897eb0d3173c20b5867868232ea936c2e105c649b2c32c12d30b5618e275810ab0c304bcc2d585f8d621c5ac2ec2770119616e2729672b0b34bfc399863ca8cb0034a3252858b724a14291582d823e60b2c2bc24f0111615637c86a4b0a71f2cbae585184760b2ac27c5b10bc56136449885f28a5612e11395570806079a42ec78310ee2172bb4c24d2ed161262dc93a4acdb515cb36584784d642bac22d2bb1b155da62bf87132ed211a2b87c32d2e1d60fe339983eb0871cb413485cb0ce618f2356c3472ead137635684dcb0831cb4b3d562d89c258b2c1fc72d0c7960f6901858d0a461ebc24b87510d4960ee9f68634b073117425095fd0e9214fe422887d0a7d2236122888caef700c4bbd5837a22a2fea446c34111194f6622e93d8aef7082c83d484b880a134c42595fcaabf1c2cbbd541d8bae082c2df941d2abd60d613598338256024a948c04504164a4491c5831a47260be8a58618b05b1c4c286582b800a4e0a8f5d1eb270548f698097cc87970f2c91e45f58f7617d2c14c8010c3154461249510b04f16e49e755118bfe16fca88582580724402a5bc115006652dab89c5ad0c221a242e756a787320e5c39c813aa68f5a9c98548a18c0222849a356a790865c4a979c69b0e792a2e05f84b2911b06bc545487b911a4d6a43cc249279d03c625081492d4e136c088887910f61f9442192f301e15e76126979cb04746dc077582199aa334c18c581f806e5edac0ec2451cbd606e9848e4ab033115c22a8e82afab0474bea576180de5d82c0bc3f70b3606aa870d0e1022a048474c51eb835a47aac0ac10f1d39604e1238d16b01f09b4c07568f823a5a3ac08c10b020a049c1a5580f8ce65ee2c06c5d71d755cf639c973cb0171cc4b9e55938e4a564abe7c24f2f9d6026754810f1d293ed61278fb48c4f189c2915807923606826c8d7b11af534466c8811d021e36725faccf1023a34425a1cbf917ea17b45a1568bad163602079c0ef01e6003c2238236b00b54649735803823a3bfa7dac24b1f69600605d80deafff3ac408d8ee0affb091c761577583ca4b9cbba5519842a083c18c48c9828e2324a8c57fb8872587abfcc053087210b2bfbc45308d54bce00492f2afeb091c0435695ad1a5a54bf9c11d1db9))) (q (ReplayFast.packedGroup 6 0x111cba058878b22519ab23c243051249a4b529646b10b46e4a6c5883ac6649c4afc587f8666037ac3ec66708f961de08b922eb0e3115ca29586f805e022a2d9c12b2af507e60fc85b30bc961b60a39390b0cf02243e887cf1126424cc31d2490c395c6e11e971aa52f118c25092972979617e35b9374b0b71b741c8868b0602178ac10c5cb2c6129063b48a40b0275e5c53957a58c1216daba2c3132e895b66b6c87d6aecb4dbcb19514389be450a2a3c54708a15cde2e5803f03cd5ace3969496abe7045c04254178916030c05851cd8076505a405c0432be51fae3f5880b239953f6019975ea8335064a7e525d886e5d9259cc8870c26025c34e868f05be0b741f58b3904ca04d439d839899cf116407587d70bfe093cb978089000a0004003809b01ce03a492e943e99571164443947b10b2215c67380eb012e354c6554ce783021f2c44382e32d66339cad6c7cb08b2093cb978089000e04349c04ce788b2221c673824f0bfe5cbc044861b000e56b2b59c459110e03ae3e5972f000e03aab39c03304c253cc22093bea77308149dc55d7a84621649df90872b1b001483c553988b243c2461c4eb05be0b8c46153b98086417ca35537b8416081c62451e7841a55428b7d3e526f5410e098951e9aa704a4c2d4c718c0e509a59cc2df05ba0fac132839693730b7c16e826b1371221e4438cd293b728ac50e836114e123b60929314910f221c47689db186e010c1058b39048e4b7a59ccb3918e133e68b587cd122a4242638c9db186e57d465a49db986e010c22c89db18e229fcac68d0698e34aecc3f8c7c93b7276c61b4a7f86120bf4c3a8c7104d208924edd877121700bcbaf48ed910e242c4768cb29217221c67c890b06120bf40db821f196a081c21b86a30616464434782fd0dc60b8417188d313b627940158069097e25fa485ccf9086e1a8c18591910d1e0bf437186a10612179495d8d3b191e242c53f86d9194e19cc53eca7d0bda278a53fca7f0bae328c3348a809a070a8c164490b80d601c4485982499f3221c67c8d031a7700cc123975e9a074aec350830911c249b42f28c8f1496175c6518669149933e60db830905fa087c65a820713b1337631789e291db1a8418485cb256e4b9463892c500d6430c2f2982511e623b42f488ea98e30b8416e85cb03d12fd624d94d896734aec63449b987d60e5a443c03d18d200fc4438cb2918705740854887805a091c04387cd122a221c460c0432121221e01c8c368f2341e41459199056105e612082471a0d025e04b828902f11b9e42c88570f96416482143ada85a0004baf417f828e31c20bccb3902f2025c0bf82430482327a0bfc179012e0a9459c8309060e0a644f4827f14221b9c40a885f02fe1d9c23988c106a6025c15289e905be280c16e8a0105fa15fc2ba8791140a0e3c2a58a15142e617c44383ac8f232304406905902f652120bfc6e71182203c3e58097054a0c24183829905fa1004502817f0f2123064069059101e1f2c0bc904318ed05fe0bc809707aa05fc0448ca68dcf025c1528309060e0a6450886e7012e0a942338b390d011e4659c80970f220f543a58d028f232ce404b8d5d0e9711649d9846e8dcf119c04b82a5167205e4184830705320b7450089e904fe0d4c13e81b714220acc33e863f05be280c1d182b111ae1d9c10689b91182282c3c887a10f36285c5098a150dce1d2ca9c881d118526e66209493006e49b467c48c18ece18fc04b82df14060acc1d1835313d20b745008307061605fc2bf89b9133a05ac1ca8753142a285c35888c09673025c69d93b91aa62ce43e8881505120ac450889e90c5e1a5c50685eb141d26e6159817b13712ce68b791e71a7632bc04b82a501124c3c5fa810d021e618459c827319b9354e04b93b91aa61994a20c2891421354e6a98097054a0c1c17e840105be0b748f387390736043466d8d3b22de02243e5885922fa32ba6a9ccaf17ea1f2c42c94411e56354aa20c7cb10b245f25fad16f23ce34ec5fa8096a79f17943314bf5854a0224987810d17ea09cc59c53c7887e4f729dcc309012e0a941838298855f4ee415751e7812e32bc65d83cd054a479c18382fd07f2286c3188a3ca757010ca6a51e79976025c6578d3b054a0c1c17e83f9079a27b269dcd3b22df05e46344d3b8482025a676c5cb04f133a601a962496730c1c17e82df05ba0e5c1cf872f08012c7e22c93b3114905e60bc957f196605e485782773042025c483804108b20a24a6a8aefa0a25af2548c4532d664f1a28fc20d2a9d0876144942c82f3087465d417582ea05e40b88aee82eb2afc0ba8a90843b025c65783cd043a0a9418382fd07f21a74347851f0e86286e16f82dd1313286c51383611481147e04b83cd060e0bf418582df05ba61940b180dd24b6286c51389bd13120d840bc8a410a3e28e210ec0ef012e32bc152830705fa0fe41848b1f1a122ce4626821d040a0a6414489d0967326ec6718d32963f03bc04b83cd163e2ce44dd8ce31a152ce604b83cd01de0a9418482fd043a479c6234b1f812e03bc152830905fa0b7410f8b1f13ae06ec50d4b1f847e081c59d8b1f0c5e2ce2671c289292533860309071279d2ec61b5835b176103be01e827530e9025e65a8caf01de025a4ddc07f19d1241e03f803d2201025e22c8907012e051c0879187136f) (q (ReplayFast.packedGroup 6 0x14de29e8537139a14cc4e151f1a3e23b7a533cee51dbe15cc76d45378a6a14dc5335949865a6524b98574984965d22ca8c3b902cd5dce1969772b29f0cb4ca656f180ae5bc2ca6c19f01b9652e0d881e6b28f4384ca38e0ab193020403f994721c23982af1c7a3103d43a623285fb31913c5e78b8eda8a7b29cc530853d13892c0e36786d10f5125b697c896c907720ec486496d865a5c444b64af18a5643a4271852495bf2b7c2f68af094fb1b441dd973092db0cb406f832d05ea1a1c4b682c52aea578c0d8973107c203724b6c96d2aea652c1668b0303be29da4b6c96d32960afc53e83b70da607ecb98496d960625b43618a78b29755d40ec82c7160629daca4c68705e9651e8708e0302323842ca2ca4f0bde2762bb9c2f50d1a02c25b1d7731c312c0e2dc9575253e52aa573cb030bd62b9a5afcb5f16c6308aca1c50109fe295aca0c2630e26619ac9fc3b5069564f619683b505ea1a241a544fb89fa26a427d89a489fb26c452f84fd14e164ee2119190b2731b645a259378076023a9e6c8a5279a52f2c9ac4190bae12842f38a8b17c564ce21a8bf70a3a11e2c7ec02f31f964c63858a70b25f053c2b584d3252d64b63078450b257164433d592980661fb2285c4d90a165a5ac93c5790e165a5a8ddc70b237521ee43d94228c4f4fb431394d8b24b62a476f5463a0b21f8404d84d128c55f5e0a797d6b247012ca0f592188be52f4c79849d069b112c1a6591faeda1efa970c04b08be4b82a02c6dd21461acc31a51ada80a04748d640958c0e04b4272826f0cd2025437b8638b23b053c9c4591b9062215c45259198c961142c8bc6f90eb964563338476a797491ca5686a50d8a07aa0e3c57f27964f7202ec03100b907060e380050381644ec888fa9041a3702c88c2070416373a8dbc3412cea06bc8db943e81e3116c078590f852648ca864c689219164362d781b4b2172edc1aa8bd2b0c715349ae57ab8d3e1a64278578fa32e0604c3140638416018a610c0312f55212e22d884a8b6b06d434f86990b6a5e3a5b0d3c305a12c461498b1096bf30845af85e916c130862f785ed184110a64bc802b0852032425958d982a6529a89ec60131b121e689e92ac900321e4400906ca6874e649a147f782261f8e3f18147000606143fb93189193116446459098302187ac83c62308a164160af81612d8551ce32f865b03f61792959c10d0125498e21d90609f5b00bc931497387720fea4b7c87b2a51259e9f694d892cb22bc2258830924f092492949218b1611da38dd47311791c6621185e706264502341c7190d061c6a1e2c3c525651e363c68654923f247c4b789650a7a248248fc91f12ce14d4493494792e63eb2497c93d125e0a9c4a359039dc23ed41248e4281c30c0418980e0b203012ca625277880a011493b54c5a65a4f94a6245f58bea211a83ec03120f963a601c843700a601e2b5cc20d040e36ea7f1c24b1fc52de63a38b7896e71dc45b94a7f807e29fab28c0812ca153860b796b887b70994a7043a387460f6a45bc465116d50be2c7942eab2b08f4aca58758b8663a24dcc13113715f7601f9874995f046c65757298ce65f729a9c1612e51030e061935299fb025c67e4d4b910e352a9a8c08126a14316bb190c48c93118432442f1adaa0bc237ec44b0df949961219264b1ff1be4228529180624a42c7ed1e5280963ee0869360b1f3099cc5658f789224d9ac7ac6c10935529622a8857294950be26f942eb1e7012c3a992e18cbe196c14185d125c162a622c98a8b1e3118c82c87e1001a4cb2c77c5911dbd5c06202970095d71b645754fe3849e09047f1505d8002001482e58ed88de12448d55267a4ce54bac75c1af040e1e42a7ac03129e9534e10694d2b1d306ccc73c5db2f496396339872d2d224c12c71c46d27aa48c2c70c0312a4d4e5e2fd939726b5637e34f85ceb1bb09d431b58db84aa070ac6cc5d7051648d2c6bc47f0c5e42c2c6ac57914e1634e4b48298b1a3196c4b491eea8cf1674a335071851a44da031c031008a034c03190712f55633e34f868b093548064929200b19b10d47a2538988ca4e22bd3c02f2f4d47668ec87dab1971474b2b48bf805e093c45f58c9849e5d62c63c62d26b16316257830f0695630e063810ab18310ac60592a6b0ff068cc3f81a6b17f1c2c3898ee4ae67096cb99527f803649fac5ec6d917f162ee89e94bcb17322bc3e45233aae648ccc5bc5d70bf6117432258b582a64a5a32ac655078a1d7ac59c01b004201da00ec023003a01dac58c25304b63f4285fc3b7078606a2616ca4316f342fc616877116f130b63b48bda96f31ddc6164b738ed21dbc5e94aa996f22dcc2628aa8b15f0c2c35184ae85770aec198970a855f0a2415794d4a6cf4a7408e936710ea00048cf9402b15b58cc21b8053276e620ac55c12d24b562a62b6846b279a48b2982c72d2609629e01c8f6f08221b04c52c5ad0b9d628e331865d0ea61a02b95c25b05125caac50c08108a1627e13b94b2b13b4fb4228589b80a610bcb1b8076b13310ecabb5897802e015c9578412b12b10eca7f58938fd62092c48c15d288d623e01787cb2be5525e33794f8a4871654921539b89ce13a422587530cca525c31b865b0e4e4e6ac46c07f2cae46be8d79426b11709dcc44c72f292d5d0612d95a10fa21f3c449909324d2) (ReplayFast.packedGroup 6 0x297c6234aef8b7216fc52f8b2118f914f617e83090cde089433384671a5e320429e916b0fa2224c2ff94f30c32341c2dc8a5e95cf1f44687870d112600fc76d861904ca16e49754ae38c2619a44438d249597184c4438cc4958b421c93e4a7d8c26221c17082dd03fe081c687803721da078a52fc03f2da927864f289e10bd2277a52ecd4d1a961a7434782df05ba607c13282c50e7a3b6c38686d917762f241aa8bde94ab17fc65385832a2211a463e8a3390b22ce40c096b1191128ae350925d310528a698a916d0876632a512c68f0d462fd24e1c88718a6199c62f49c18b7e33c44d2c13124b525b61068207188d22ce31790ae8f1f00ecb6a46c3958a11d4569453d98a619bc62444ff88b24ecc23644c19216312225ac4050c36222cb0187e11a5a13644618cde891728941aa8a32882b0f3c50d40ed85122bbc9564015802a03b4a1f43898b8e4d0a0f0c55123dd039e5378a710ed229ca036d52d329e01b427f838906ee0e2c19693b103260f7c1f790d72b9a0784073848b00d21052245c52b03c25734203807681cf01b419693b121ae0784ae686c309fe0b74073896d080e06c6028807681cf13fc03688b3329e4ec41f7832d21ae07440f0853d2b9a0f7c0c9838906ee0e2c0d8841501ce269220ac2dd00ee62cc0289219020629f420a40e780d212d44e08a5d14ae28a4073802b0976270c2458a54896b12d4537878f1456271425b80e714c2122c4e144b5896a1304532802b282e122e245943703a914f6ae68025003e01dc203853c94b33ddccaa8f7494a31884c5249fb849e5cb4c0a8f1c93e35f6cadc42bf876e0afc20049cb85263daa4e4c3bb0ec122ee82388bb1c2101b6036952c8a0339743858e5880db13fc1c3806d17de1b14280832d05ba14dc06e896d87be415c4a3c695093514de01b853691c717fcb2348bb9c0a044c701482b8486251a3d3c7a70d011856bea97d280df093c7b4406db29e22cc27f8387105613fc1c4838b036222cc03784ff0716291c528806d0c2a272453c406d8a0201b477f48b38d7213fc19688b280df13fc196806f0d7222ce45d911a89fb1164c71406f80de238c28084ff070e20ac0cf85a708ea27e2037d52d1166653c4b6850100da13fc1c3838900de023427e8ff7049e395227ec32d09f927262608a5892db13fc1c4838b036122ce19680df09fe4ec41ef8193033e238c1c3838906ee0e2c038806f11664b9cca5810314fa1054b9848b389fe0e1c9d8959d033e14040368389071620ac0d898b11165238e27f832d11770fbc06e48b39cf60954724482b93e627ec26089f08eeb579c71646eb966a08ac5964501b29e1402357c241128d1406a9684ff07120e2c2958bef070e00dc28085378422652a280c4ff07120e2c1bb82dd14fa4ec40c983df20ae0fbcb4f8415ae3a1402036c2dd065a13fc1c5837707120e1c0368a7d0a6e0374b37819f03260f7c82b83ef020e1054280453780da29f427f838b070e59bc1c483772636067c0c983df07de041c20a97310a031b3c36a853719d6356c37586ae80db0cb403684fd89fe0fac06e44fb9ace082c72041b189fa13ea036d52d00da13fc1c3850117de06c401b81e68a0313fc1c583870a021c6e303863a8e2f3c0c08b8e188dd71bac38b80e713521dd44d8471794661dd451546eb938a1dd44e546af935e28c407389c88d531dd44d7450189fe0e2c1c3863d065a0c341c486a92bc60374a85830d0c7a064c1f795310c7611e4227844b0c1610e45a0855d0a022a2c4d384fd1fea403484290328d4f15e42b28e84882b59bc2ae406d865a105403680de882b0cb420a86a717dd1056a96807108291aa60cf87a7080113fe1968b0709fe55d4353c21101bd14f63c788f30982238a27fd10f09fd14062968a8b0a6d13fe196930d09fe1404c9e8a31065a25b4583830d07f2067cc9e84c11455140627f832d12da2c1c18683f9033e2b8c1fd8767032614f428086af06ce1bac38b88b322660bd436186a70d52130458685ef16311aa64b6832d160e0c341fc819313911a9e1d591488a7b0cb44b68b07061a0fe40cf8a710a7a13fe94f8a5f065a25b4583830d07f206640cf929f0a56295c571832d12da2c1c18683fb0ece0fe40c9993d253e13fc3548b1717860eac07383670dd622f441588bb05ea1a9c38b46a995c613fc196896d160e0c341fd876707f2064c0cf8315327a4a7c16e86a90e3617bc57383671d92081c1068fb31bae486401b82f531921a34361970f15952b9e94f832d2e222f0238bc3670e2d1c6e5858b310756039c1b386eb0e361c5a571d56b12da2c1c196830d07f206640cf929f134b26944d44ae195c22b9c5804ae195ea2b842f48ae295eb17b42f78afc934b2bd44d249b3936226cc3b489ae960f650c4b6929f32920ffc0cf8199134a207ca664af5898226ba3b5c7750ed62c1a56fcadf15e9652619682dd32920c4488180dcb2af3b8411f8e58b2ab15ac2b38f72b29b139429156fd833e5bf2ca1c32d329a650a7cbc56d1f2d5dce0d986a4ad470a24b51570f821a5c3caba94372ee6651c04681cd0055650e0869949077229f4c9e929f065a0bd4887970f0d1a13f4ca1943703aa14dc77e5943821a5c3caba9937328d13f6086994309f9654e6ce8d6f022a375a4e6cec90242046470e49c38db23d5a29ec4c1150d))))) (q (q (q (ReplayFast.packedGroup 6 0x10c149942c938327044ef8887012e105465589e10b7221ea4f0c9e118fa289601f8a5f05864baa4f0d0bd1449270665581b7110e184c04b86a10d1e27044f04a078b9e28924f0c9e12bee30c24f0c8870c26277c20a89e1140e28ac6558c8f147716fc511d57322964d6a503ccab110e31f492e990f191d278620a9881110e184c53e49df82fe335a3c7c56b2c8114f606f884e882b10540bf89df140e34c44f08a23189228ec29e8c8120b645aa29ec5b90f1e14f251dca0714463124021817f1a62278469785fb08ca279404e93c90fad14f6350868f06120c2c483853d00b1288e0bf89e502fe281c4f08a23082928b62fd8645174e2e9444c87693211288e6988d2f0d2e556c9198d1e93c3281c0bf8309060e0a8420a869d0d1e0bf433886970ebe3b5c88d89e513c1281e0bf841514460a241848307054210ec5034a2393be0c24183817f0542288c10689e513a1288e5168a2306120c1c0bf82a1082a1a7434782fd18c2317c14686710ebe446c63289e193c211d450bca0b14261dbc50b4a2d93be05fc5168a3b18c22bd46188a758bf61864445889520b2467c8418001010d28ee106804313a62c846514a31a2d6413c9ad4a2d82fe277c1848307054228b43c7803b0b722794bdb890704e201045188c61189a11949da901d11162034b9a861e946308345804a2d82fe25b451685bf1a32527c4e94a2d8c261a3c35085cf12da0a245934a2382fe1a5a50fc28d140d286eaca88090fba2b1a4fac69d0d1e0b7c16e8b8717160d841af8b912f2a2bb24f2c289052634c24f0cb9516ce2e6431785e91725277e0bf84150d2e0bf418482252ab6087c18382a113be075c4f08d311a3e175c1498b6893c3075c78a49df882a0bf418496310449274e14684652b0d1bb61ca81aa8753115c2fd888b10ce5cfc44a881720b20a3445b9083013e0accacd83a928ca14ecae486ed2a45270e01b96d4882b33140bf88870c2619f210ec859284505fe20a86670c26221c0bf821d0cd2024468789c300624ee46924415843a1a3c18482fd082a352c4e1866f0cd6089488d8d5d1a5e083436c89e4882b08740bf84150cde274c04b8c531106241c0208d0f0062082c2df8ce093a70bf434784150cda446c10e817f0d421a7418489b911061cf411185cf13be16fc4e98d1b1a121c344f349df85be0b7450f8a2d13ea29ec53c82c506c2278451d49d385be0b742f785bf1462288c54383611a111e1e836878729a9270635185cf29b242f424d4415882a0bf4184821d044a05fc350868f14ea27046298af5012e274c4b685cf13bd274e34e868f05c20b7c16e803b03c609c48b98c4d24b631643a181250e26463c61e49c182fe087420a8a750d020bf4184822505be0b7410689cf13a627544e08a1b04e23b6c1aa836113ae1e744f34a1b8d421a3c2e78a1b1a1d270610686a10d1e025c0b78ae30b9e277c4e0827a95c70b7c4ea82dd13a61a74347803b2a7645cc3a189e706c232ea53ac69d0d1e0b7c692809724b642f409881251a561d0c68e8cdf12831c4c8c74415843a05fc33582fd06120894350868f082a2504abf85cf1a0e4dec50dc5bf13bd250676b869d0d1e0c1c17e82df05ba0fec39e8d1d0e1a122c50d441585fa1a3c88d8309044a1a7418382dd128255fc1fd873d082a08344f289d313ae279c1b589e18eee3b924a0c6a10d1e0c244b685cf13c2179421a89d88a7b173c25ac435216110566328415189908760bf853d043a05fc5718941096a08745718d4b0d420c240bf89bb0bca1a3c17e8d250cda620488d85cf1a1e16fc53a44b588be352c04b882f14fa6204a9d8d2b1a3a17fc38984b494fb025c350868f0b9e2b9a53aca7d14e92b9e4178a2494fb27d453c82c30bda27824a0cae31a9626ec01a86a10d3a1a3c68f8d350cda620404b8d410b9e342c41795430b7e34e439d8d330e1e29ea10ec17f1282087252ac2072b0d08764838041043a33124a0c17f0a7b1a3c351843b2cae28a424d44c181d6516a0bfc17f098214f452a828915ce250469a804b08be4ab4ac387d714fa1f2c8438d4b3056458a4a0c4c102fe14f452a8ae706120c1c152829912812b9e144888708b217fcb958005000208cc52ed0512941250614482df226e343c01b926d010224cc4a08ce506823b6c1398d4b161a16e4b194a55992a13fc443453d898205fc29e8c95186228ce1448c068a7b130458384c102fe14f4144909f18a514f626082fd06120a94112954b15ea2c32260c17f0a7a28cc69284c1190128ce29e817f15c6352c3368a55194e325461893db08b217fc63e8a3308d929566a58cab1a9a314c2ff802f22d653cc57391308a7b05fc5718cb50cda14f46a58c9508b2295229ec17f1a9617fc17e868f0cda446c0bf8d4b195653cc52e8d0e82ff19bc65a853d0cd6199c6698aef165a07fc0bf82890562203c40687cb210e41645854b2d8cce19ac29e8aef19a60b8416e8b2d006e07a42dc8b0d02ff329c63b817f07aa4a32596c6670a7a2c6634786a1162d2bbe350868f15de2c5e2e7963095df00dc34786a3087610447a2849a8a7b199c337853d15de327c583cb2113852bbe17e8309044a2bbc5838c31161b41b4445889520b2425c8cf8b0ba0ba458a583c20d15f92c06ac382b108824f244074afd851241b4b5282b095df2bbc57ac5b90b7e) (ReplayFast.packedGroup 6 0x2e3e26f95e4971b116404d93e51e552e2e0189400971313ac0824b878ace134ca6b4b6d852609249b24b6b8bf611641278293115200140008a5d27052da62f593c496cf17eca794a7584b629d25b2c0393135209e41395de967f4fb49634b39a7224f94452477580de1dd259ac0e329b12cc627487510ab92cb62738450965712942d14b29841a2742593c20d2b0921beafe886f24f1177e02b85df085d2c8e333865e9143175c14588a096431af458cc48509352c5e021946b124a420a2b4c4d325021c2c2b483a9a7ee2242159c28d1116225444983a910ce205c42f88b705661dcca944b0d8aee1fb2585c5772a2102e605c80dc960f17fc12691ec9603147428b852123512bd630386692cf92bbe85796a724b52bb62fd983095cf09848b54ae38932582253ed6310b56620a53dc0452c16018252fc6d9127d28c62be8472945b0904ac69502944b433c2194a07815660124fac6651009279619a911a93bf0eec8f746b187865afa174c6b106d60ba24e1c4e90ab127061c990d48d731ae4971432f8d720cbc17b40c9819252420f9c1f3039126e6c8b91150c7125b698985cb256e4fb42909612920f42bcb67925a91d704dca8f48258c7e1d9c3a49836900710e423b475f8ade60e2375c3f724851a8e26985650a111a86300845d10491a761498033048e22a202cccb500b20e661cc817929a11a5e82c93628a7b0984a2e42238ea6200a02cccb507320c24185817929f2016411188ef220110561238cf887330b7c6558cc484471a8418485e50d1e0bf43718179007e088c5a1843d037b10ec18482fd007e102c11181bc85c31b64069899285bf0b7c634868f0d4600f466292bb1106023c17083990a3a126a1ccc17908f90b86350868f30d10b7e350868f012e221c3098c69217a220c503429ba9ba021a11ac68f290506f60bc86a10d1e0c2417e84350dc606e62f28b5e82ff1c2c76b417982fe08ec20a823503725f740bc41b9837206f416f823502fe08ec18482fd0486320414d8d0685bf08d40bf823b06120bf468b8c9f05370b84aa48224837b06e40de82351902024468341bd83722b2c3338697037a328c14d955b210a323a14dc1b91596199c0de8ca3051631f43388ca705fa1a3c88d83070d3a1d7c11a817f04760c2414d82df05ba089461881e5041a18b43758b290ed22caa0dec2fd0d1e19c488d83070cce08d40bf823b06120a6caa482250122346468d896d05161b6459441b9846a05fc29e8613110e06f40dc823d1a4906f611a817f047a091468e41b98a7a06f482181b8837b08d40bf823d190106e617e853d0ce20c1c333823502fe08ec184829b0d2e06dc10f82df05ba10041cc862d13ca0b744e081b9037a2c8a29ec23502fe14f411e8d2e846b08d433a841599a623ac20a42e185c20b7401f81e291d7539c0bf453d849205fa11acacb046a05fc6a5890711d614f46a54907846a352c0bf8907049e31f2483c17f0492352a475c2491a1d14f629e825f196514f604b89b9197508d611a8d4b11061056634824f02fd08d60bf823b303e29fa0bfc4150d421a3c29e88eb0cea05fcc0f8b1682ff23ac29e817f082a1a5caad82fd0d1e19dc88d83070d3a1d7c33a89df05720b1411a8d5d1a7e175c1498b8f174e1dc45d24235846a0a4c4ef423593be17ec20a82c3058a0ae4475853d02fe1a5caad869d0cee19d434782dd163200dc13289c30e7a16e421d84110c32222c84b8867316e3504699870d046a241c4fa49c185fa1a3c88d8b27174617b45d048eb8a7a27044ef841508ca23ac64a89bb310234d4687891f8526175c450490786aa2e22475c9c10a7a277c20a829311d6343c97b88090fa2241ca128d4a920f241c4e089df05261054183817f06120a8c34782fd0ce6446c6a686d916d5241e4e089df082a14f414988eb1a1e4bdc84b888b10121f4423288a10ba200cc34782fd058a0b0c4838d4b0ce618bc88d85d7167e10dc69a490781060b7c16e86132b6a2ac4140810d2e4d23ae300987b042e607c6a589c304ca16e476d86191116225484b919f046608d4002834121ee022c6728d451aa632ba29ec9c113be241c29e8c53192a23ac68788fba5ee414495548ad915a45aa475c41513be270429e8907192a314c01788eb02fe0c2418382a3052627a2475c46504d2352c2fd97588a7b241c4ef841502fe1a74347830705fa0b7c16e86750cee1d7c88d853d007e23ac51285b9123e23ec6328a2d05720b141328c4d0e7a1c341498b9117120d545c64a2d93be28b420a491f85fa1a3c88d83070d3a05fc3af869713be1054653891f145b5edc15e82c705262d945b6877116d5247e4ef8465194e0c1c34e817f0ebe105434782b90586099439e8c8905261c345168bad0bda2caa47dc4150a7a28942dc89df146223ae29e803f082a0bf4347867722360c1c34e817f0ebe19d46ae88eb06120c2c21a805911f64402475d7ef149e1dc4529453d8612105417e82230cea1a3c35085cf0cee446c183869d02fe1d7c34b88eb167e0bf4351830b08ea10d420491910a7923ae34786a10b9e0c24183830b0826105c23a843522820164602855922020204475816d123e35542df8d14920f1054350868f06120c2c48380591106297c21a90b10cea173a52fc4151106270468789df08ca241c02093789457222c84b925293c3)) (q (ReplayFast.packedGroup 6 0x50a22d4c5a911063a8aa82c66d0b4d0d361a6931aa833138424b94ee8b5316a4752540b89be502a2d4cea92c223aa4a0c85a91c09506601795048b533aa42d49419114a216442f8181210e20547519599041a147c0028eb12b6a3a9aae0c2431d6156d612196ed287e0d6c15a5419a8323a92acec3cf0569506675496111d4a5064ada851f1d515066a0c85a8aa9f172c31e54199d4632c407745a99d4a3aa4ace8453080a553c0028eb1114a506442c86cb0302421c7568243160e4e2cb76906d270650fc26b84d509b21c442d4828705ae1a12aa7d54f114a506442c8eb1030217ac83655b5805e3812acecea927ae016c7518467243d49ce11d8a5ca413048490451678e26186c8c2971e94bb0a4c52e9252946328c41e79166952b06cc0f5487783ce07940d986c50d49204e43b881287e70b6416d87b486571b1419541f583ea206a0bdc5630c26221c339872d0b82171c58192030a46125c9b7817b27da18e411d8527021a1614044856d1d5e0fdc3d7874f2cca3c1a0bdcb03307a0fcc3a886e30f5105de9398f6e82eb05d40bd817702e62a528e8c6c123a1566ebfc955b2c623384b1b90cf31d1337e3898cdea78f1244a9751a18e16566c24893c70c361104223846f2342140a9e3c8911126424c42f93c70a05566ea6c85b92e1a45f2acad0030aca4012ac6cd411c1d55d63b68771150d55ae28e851b07414a1e025845f250e000c994435f86c20d7c4d84765861a177c3b251efa3de63fc3b054cb88a6532aab3ca770bde2a02a96cbf110362d0a910c40509a64882a91c2071b8d547e0a9856f252d4b0608792c0aa1758c46928ce0a5834b04c364c6998d21ecaa81c283292553c621a842d312e10aaa73c20d04163eaaa6bc3ef0f6529ee0178a7aa9a3046c1318088a99b114c4579498a4ef047493b549fafa239eaa48c1f10cb946f618191bca9071364932545b860a0c441fd543182223a7aa09ce911d9204647675401825661729fbce15048638229e4c34127514ee61829668a76f0e5487e4e4f9f6e091472744f589ea208a9d9c6cf0da21eaa9d8d57f02794e66181831304494dee2259412a6f308fca184c81826a3202684c11d1a111bae33686ea971f09b4ae0496d8b1a2e3a350c4050d4103be077896ca6cb014c2164ce1887633822a9c4890aa54d0e1dd9714a67301fc357531b88be63ca98bc0692ec14a8623092a0a61b09bcc7c52f3b1ae42ba8a1c58d22854bae20296fe87af11d42d34377876a0ca41bb83fa874f0e9c1eb432b86560bda971c3b72f7d4b261db8298853f0f1c14f50b5860242d2946c54b06620afc331511b85fa1a3c88d527d848e328a93bc14f264d48de22f8ceaa3db1f94843979ca3b7564cb15494f805e253a89cc6d306220c543689138a34f20c442b5183840a49da58bc20d162d45ee098808ea29f117c993514b89d264b20eec2492d5d07360e681dd00554526181914ea26f0a4ca4251338072139c7b798f5082122c61cc88b085c70b8c2c7913285c70b8c01280d700723dbc20891330932121c26f8451016245742d68129189144ce01c8f6f08221b04880c487093543de04084e5211d43b634692f29387270c0af9140a1430574a1b4b238c0e2c8a078c57101e105660ac96aaa13b4c8c257505bacf239a2828c2410516427a827c4552f1134c61208ecc95572aac698811b023e3842823cd0f1036196a819cee504ae3b5a80ece132972380a7b4c30d0bca25a278ecbc308253c5620192af03d116c62f285e70b621d6c32f4b7d872a2df272ec46309a64992724d5fd2f5221226aec25b13a60a34000909c9ab7117491b4b7d8a424a4a2a5c331058e152a555d68d1c09130e55584c3098e2df26aacf750aee3dca6a6c2431c5d149624b8525091e57e4c314d41849e3bda69fc24f1f2534e617f830105fa0c1418192c89a67086401b807b003a0cb40f14d319a625fcc6848e609a635a347184d2f8102013cb6b4d2d849e476cb974d2b886e17921d3c0b3074e1ef2174c31b03760ba2692d8cf24e1347e29090689a3b0cc416083fa870f0ca41c383f89a37137c293407d80fa0222091c1232bbd346602184592b11345e7088d871d9e58147744b41b1fe2d0268ac3d92305343e32d81fb0cbd342e2e586369a13047c7054d07806609740434cf983f200aa678c6670b9d33ae12d82892e5617fc002800104664144a6a48a3829e4eea415c30d02d51abe41586af11463932670c0390821337e26c811904be5c8c2844cb384e618f2657c2732479329e2bb8ca388b21fb264fc56d3251323e2ff91309913305460b8777179d32062cd95ce98fb29c4537877714711b86370930e889b57e424b84992c66014c21b8039089a138c623926d276e1a92634c6510f593196851960d082d31863e5885928fd2f9e2508be698bf41642fd87e1001a420a5f1d55717c53166b378526989b0a248504c49a4065a72623c6d50da610aa61ed62d2cdd307e12993be983b559c04d4bd5983a307c3bb8bd497eb19a4a154bdfa406469a4f8c73913e12f0e9cc908e9783137c2c691430a452eee194833103d12e9e11d93be974b17fc12486189747111c30b4ba189a61c2c98b4b95840a00c458b48bd8dea45ea414c30d05fe08923f8c2472671154e2a994f087570eac45e81570fe220a25c9c3b902d52e4630386672809) (q (ReplayFast.packedGroup 6 0x97c389811f2f1d4f06b5f8560802b06bc12485ff210e005441153ad8186042a925c7130afe4f7442c91970302492a9c0c85910ae421c82c943f27220cfcbc14ac5847a0a2456287d6a2f304ac92d46858e2645e220dc6cb0d9a106a26ac4d50d094cee16b8236a3f351c48ae516f85164e1a845c60510453db600d93ac838f043424881c69ecf45bca644e3d8c0e20c4a6288571cf25fdcb3285891cfd38c62e38b189ab7215c2394cb18b4e263263cc3cd23f131d6a378b3fa11611420e3c705038d01be0378ea8926319a49e046158072085c58f45a9880e2cfa27ac2652f710c860258d5a856713d430b406fad4a114c20282b3012e16a4037832129324c7c30a922b1262229459c93cd10b2093c075938b00fa3a3429c8cb11d5e04349c080af267d24c6b5282b30b5201bc1908039042e5264452931f0c2a62a47cf84df10be215c43f9059107e22bc8319391297a158c2c68283028a12747d18c650ac21b643a38781079224c4227864d30a2579a498c8f3284d185622984050c2a229442c818112623ab230ac4671f3262a4b0c8f9f10ae416441f9391297a051424e861508964cec7884615907e52f424e905920c60a0c0258453080a119c8aa85a7115e518c275822d0c2a01f258fc269256e172c24b93ed0c761c8443b4931849e4e2c55884f900f91c1e132979a8643085c01c8453080a31e463a8e3d00964c7c71d88a5167217fca4993cd2996216442f814510460a0c1d7828f093a02dc2ea887f09a214e42408e390ab615842b187470ea638fc36c8c650efa1e0438387090e1a0f2444b8e312f0a1edc5688321126101be1598e05163e229442c87cb00de56940434b1f85665a947028b1f0cd23e2c303845331523d9cb3288312f8e3db2b6bc5ff20994f06136872328552c7e71e8b1f00665b5c9e056eb8f96216445256d7848e2c7a71ed9231c793e2e0198f8aadab15b43f656bf8ea6169c45756af96d636d2b52cce31d4949460a2828324a1579e9e080011d6231c4b908eaeab4b00cc751558b8ea616822aac55523dd4e0e84381812dda03ac9c59383287e13e41438122a933648c759436586ca57ca939d42310b228b63e590871459356e14986011ab51bdea0886f6a38709149294f8b848e4f027c3c715238533ee22c891e99e707e43314a5d8b7e2bb2159c2b314ba3aa401e937f1d1a42bc11d937724b6512c4418eb11d4e33ec1a085ff19e606bca1f8f7b9012217c4524cf380fe025c6798b012d7e536267dcb1f16da3aca58fd9231ed5297652e8f7109fe33ea52ec2b324b604dc52e8b1f1f163b2252ed25b026e338c52e8f7899f70acc92d81371ee233ec7c44a5d94ba3b22564cac925a1295614480f685673aa42d482b324e63ab452a8cf788b258b2563c5770a1929562d482b324e6116475690af047609ac2ff840511063ae445296b12a2213d442c42b3a15e08ec92d845905663dc47c28a5504ee55fc0958f891ec23a340d785ff05121364930800d24c929561598f712b160acc7b88a552b4a3e14857823b01224c947b08f870512081cb64947c94ab0accb578f70856742bc15982772d4a3a92159c2b314aa13fc67b4a558566562c7bc42b38566024430394992646295475242b380960acca0f8f7a85672b1c30982b2958f2b1c1598f78a4e700d49bb8eb0958f012c2d480352132184c56395e724e63dea563d679158e3dd2b5fc44511494c8609680af26415ac645285bf2e193e2e52e8f7908a609342ff99231ef6229442c8f8b0302591eb588ed694bb33d40778f5d009601fc1228a5d1ef631c4b5f4f8b880a216442b938b20b220fc9c894bd028a14e48bf8f7699f73df467d807f01de3d8410382512c8e3e2c6388f870ada11ccb67c85f102a5602b23cf7d19f603bc7b0825131d53f8626d98b494ab012c2298a551fc20944103950f8096114cac44fe19ece3d7eba992ac94ab3d7c11e828914a903de1a084db02a63f843eb87e5210e591c07b54578bfe114c202846b10b2215c843938b28ae416441f823709ae4e44a5e80b7075511162dc950e8387633c20b401380261114c1481c2ad4b59e4b524cf79ef23dd467b8ec8ad7f62a47bb558b89fe1164ac58f8899ef114cb1642b3958e59e467b8f8b1efa0acc7c452cfa59e215ab57cac72cf23e2cb538f7cad57216442b908720b241e40059082ad4f508cb40c85910ae421c82c908300165baab3cd2ad20b2215cb0c4ac7ad022b1c7c255a5a9323a34b3c84d919c63df47c481190e261164ad251ab8aee46acb0c5679a93259e2b52cb1f1f315266746846729323dc47ba8ec909b20464b468ed72cca29647bb94bb2d3b232c42b54999d1a5a746718f7d08b20464144823f06825744a4c569d99c63e12ac5d58b255959963039664ad1b1c3c2be956f297559e627f8f98accb199498d42b3add2096415955a588da21642bb95a4ab4f569c26c8443001e4982b23c00f04612b1e7cd958b158d58b6c268b06ac2361e430f56098e020d3ab02c5bf19bd580e22196ba8b5316a46bd47eb90125e2a350c60109b20d043f586a0abcf3de40488f5c8b533aa49eb85a8abcb1cc45e055bd8e1a56f445255e38da65ddaaefc26b2965573e3038669106157261228a5c8b533aa4ae488a510b21f2cbae85a91c095726751805b08ce487c758533ba6761582adac3bb0f16) (ReplayFast.packedGroup 6 0x15fc2358857107e4164ab9971f038e5c4200ac8ed002903460268883016a01342f980d10b66106403782870382024477042878122362a0e0c45327ba217c40a8a91079a083411f82b481a3049404993130476362c16a8ed2816b01344418419009a02d406888a510b2465c0378181038217cc2d9972681a323b411140b5809a220c20c86ab114a21648cb806f0302070402685f30b66039476488a510b6245442b883f10b2421c0c0841900de114c6c08cbd197250f428f820d000a01949c380b501a2090cb76943f2d820a1c41346ab809a220c026953b08a658b4b93460589a6159cab7947c809b01345c58b8d0c0a3c84780977b0d553c865c586051d9e421478046059716088c3028f21264a3bf2790c04d17163bfa302c4190c0a64040374b8d9d7e2e2e02684190c0a01bc025822308a62e349ee94c5283e215c41f94bd1e422e2c79b8f672b4a3c2a7b3c41900de051424e8f211716119c7b3944f264a36227b3d33d1e093cde42b905920c6012ca0f8f3705123b5279bc85720b2418c1448ed31e674c947684f218096507c7628ec3264a3b02026c4190c0a012c9e6849d114a21640c0806f16720514a0f94c50446119c0268f2119ba3f4c99e8fce9e43088cc1a88a510b206048cb8453038215fca888eb8809b181402688a510b2060466e973e809b229442c8181232e10640378223038201340959726809b1064037804b283e3c84799804d1da93cce27f8fae9e4315fc049823b2342012c9e6849d16720514a62822308a654447608ec709d64daa302c22305d7049492d42d5841a543a111c2d504461814452885903023374747422384460b5644182ea84473c8430282231d1e5dec74f42238c0a3a741758f210c0a088c13786690c0e4a94adc85b91d1e3a4c12282d485d718141758e909e433c84799944f0c0a3a72799c6051af13c8611182eb0c0a3c8479a82eb0446181420c806f00fe64047998c711ece3cda790c82f026636549888da099bb17fc124904c999f0514bce4a9181223b4a175c4ff05d50136229846d10ae20fc42f87bb102a21643fd825500990bae54882eb0832534c0374ccb99ba42ba548c6051522181420c82eb00de088c6658da11e52081c8c3885f102a563c77081372629332e20c82eb00de088c03f804b210a531474d8c711d3d2a460488e9c8c0b106417593e500dd0bae85e82238be6181454884190c0a088c4528857107e217c3dd881510b21fec175806f0be64ec4aa48ebf04760132111c22305d50c862eb832085d70bac30285f315232bbc76742eb85d6119c20c8a9085d718142f982eb2afe04f49898efe85d717cc75f84190c0a17cc03782eb1b0e3bfc89e931d1e022454c45885b22fa3c0a175c4190c0a0a942f99913012e01bc233813d012609ec17593a48c0b00542f98605215e3afc13397228c0b0054857823b24b604c42f98e991dba17fc0d783411ef608da301c2a510d10a167fb80911f51005600a822380b617cc3558ce31d9d06fe8a58222802b0a1492d810d215e08ec441803d2a8606fc2f98453080a3a646c38edd1d7e01141a081af006217fca908015287e56f426884db10821fac7818efd287a3c042ca9406850b06fc2f99722837f00f42f981bf26ee3bfa0dfc5f31d3217cc01e8ccb199e3b3c6c38eff1a263b741a0823f24b602440868ebf035e00c4102907d23061f043df80a5014e1fec84395d1037e08dc143828505ca0b9c0f6c6050c0607b22f9c5f315de00f4a8e85f308a642bcaa188830476585c74e85ff114a58b442c8f2103024132b0bc453080a1364b0b938b28b1585e92d810d215e08ec01e954300fe3b843508ee109b23c2c9d0968d1e0a3c342ca914b07ee19b4111551da57617ca9d8d3b12629504e2bf806e9a2704c4c2e42f385fe0bca2f9c453080a17cc6718e91012255fc76996bb1d912a46c248a9090d32694b0b45f388a610642f9886900dd17ce689803519c63adc748925b215e2694086823b1d924e8476885f30e265ac29d0d69d28f9344e6718eb72bee35fa564c607229618ec22883930e6a139cbb981ea90d34f7442b90591192418c1448e90903304f404747bd80962b22355ceff289e361a2f9c4d91da6410c84c8ec9282608ec350968d1daa599476b431f86825afc3eb40f3828e0d0408880f285ab011416a909085d716e403f82eb2d8a3ecc6eb81af008a4244018823d27410bae2dc8811102a2454434885f2e3211cc2ba82eb008a42446898fd317863f3a175cc5b1be62f0c6f742d58f821fec61041c18afe1a12026c5bf08a6081ca8e85f3038217dc15a82b10d96176416a86ab063e0bac1d288190f7a0134251841caebb1614a88573f89fe3ea227bc1810bfe13dc9c55731823246aa92bc14524ad596eb2d947cae5b13a422846a182321a8251ac3ff299228d2b95c8af20c61bbc2d382830ba250863369420a67b13ac99e572789fe3b22b91c4ff1d9d5c7e9568ed2838f181c98985cb256e071cb0946858d0a5c76c3c982cae2b024477f5711a55a3b525d1d57d1dc11a163898ba30d095c3e9c68e12862f0c5c188816322c15c369c68e4aadff16242ba8e84958b2b1495656bf8fca421c07956a5828e3a72af3c607258d4f969f29186ab4b513c6c653e5a7ca61b2abcd15d27d9532663c8ed707a23b22a4cd57929e9477e22391dea8e3)))) (q (q (ReplayFast.packedGroup 6 0x14e473c88a51672215c0a386c91c4914e605b804b002a53147098711016e05bc22993dd10ae20fc37785d1297a127482c90630506012c46480150a72119c20294211d82169c27594630bfe38a2388c0b702de114c9ee88571192012c00a94c508ce338c70e8e570d9313ac7604539809602dc00a85390d923954a628e792cca39fc967917c8d9314e402580b7002a19a471e4539a78e02dc22993dd2b9e215a298c6070cca196a297c43d149911c638885bd0c2d0b6616c933a869b1b24366913a864b09cc7e940b7914a02dcc549250816f2294c5480151c26384442b936b080a02dc022845327d620fca5e849d0bfe518c2b186ef0ba241648318283272205144b287471ab61064037883510be21fc42c8181002a3864385877d0bd2185a05bd3eb1ab60a9402c82d526d61064037801508a602dcc548325006e085c025834d09ba3a142ff847110b250b40c0828322565bdc76f434d9e52166c336924f193a486c14a905724be605c92a812912350c9600a841900de02dcc548d710b1e005405b98a91ae2137ca6642fb85f652ec42b9059107e4e4429c94bc85f714c42978ba4816f62a49f582d51ab61064037801508a6012c05b821705f60c9473f85ff08e22164a168181050644acb7b8e60864b114c00a82d5083201bc6ad936b27d6012c05b821731520bec19296190aee217c42b887f20b220fc8319391297a1bbc1418145093a174489589650e8e0d3438592ee869b4fac229962d1dc90c9673c942d2c5a0a0c8958ede85f7356c9b5841900de114c336924f0506418c3ec90591086215ca5e846b093a158c1a680152c3239e205bd8a927d64dac6ad841900de00542298405186630bc6b78cb90bfe15dcb0c885910be215c41193bd10fe416441f883509a2358c8319391297a35dc0ae828f0522127405b870b0ac2055c3a387ef0efa1dfc19282faa7d7356c9b582d5002a4c7c70a53c18cca579a928c41900de005442b9059107e4e44a5e8145093a484c7094d5ba782106403780153152494427f8d5aa7cb48ac01f84172dde4faa6add3c100964dac20c806f002a221c9f297211d02137c2c78f29115e356c74453e580964f049b5841900de0b5400a92e519c6321489e8ed722ea215cb9095ff1cad44f6332913ca5c31d6497053d78e1e3b829e0c015278e4f0265cc01519714f1e00a96791c114f066718e54a7631364b8b536b802a648c70b533d824e0d1c0835339892e4ada988c615243d49ae16a92f523bf085c8d3d503225541f600d94c6912f182cb9646db8e161df43bf85e902e6477c30b46cb8e5a166c1fb87af0eaa00e489e9240892b1254249889685ab16a436582d48b534f5c22986db0b5215dc235885720fa573c2d484530aee11ac42b883f2ae600543658e16a117135c84551a1a96242b4b078a6ea0fb1b2c00a8ce31c1116a636d86cb002a119c20c85a91ade10f4c918d75315235c46389665003235dc63286d912c516a636d85a90d96005483e8e55324639f4334860700961b2c00a97211cf2599473f88311ab7160c6ad45a9a34216a433486070832184c443804b0d960054b90926b00de16148d38472a4d700e43348a4d11de31c464e913d18ca4894742513d8e5a579c2cd913c8b5346843658015083216a4037858508e6215c41f95731c2d16a60259721007249ac30988870d9600542c785a918ca4c44c918e8aa623160cad945a98ce61cb49e88a4d160616a2935c04b0d960054a0f8e82a343012c365801508325c848d0926b00de4c4472b816918e14c462c292cf08e549ae02597210d96005483e925189ba395a8d0c6cb002a460c72d907d840e41f28c1d0851c1144f62e385c1080e541a83ec23d2a1d3e2e632922492cb15842258662906b19b42ca89648db720d436d4f29a2fe502c0a2849d174b62ec9c846db802a1b2c70a45f784121b6c2fb4835914a16fc42c818117491c2611d80888d9741f436587090cd2181cc8d46cb8d96114c202961910b2215c3e5905920c620d408b93bd045a022241ac6cb2c3221643e58857106a1c242798f8b08ce44f40b795a11d82093c2758f28a27b1b2cb0c88590f9615dc7c584531d865cbc127962d000a515a760c83f297a127482c9391028a4f02365c6cb0e12181c83e8669323520d6c548f8b1d811c26c91913c8d9762a47c582d71d8516ee384883485af114c20288a5049e17fc42c8857277e208c0c0908701d620fc002800115621864a1f841f083a1ba42de85bb05ae1b2cbe1513d9f163b1283ecf8b19c63ada4f8c7390ce60fb45c789f127664fb231cc72d0b365a4458193ef0c711ea624b936f0e9e1ea43d783f50dc541369e193e89fa71994a714faf8c0e5accb3e8ee4983f00cc60f4f7b987a14a27b3c11709b246aa79bc26d28913c862be8ca2997b13946404cb9b15235c25c6d45f028a157a5c5c57f023a599a548c4a114c527d600a8e16904f1b1424d46ab806615dcadf45f3a32e5a5a28fd33904fa24e226ec4df0b1e5332210c04b20b220fc04e93910506051432e842124250b5600a8e06856b0484bf042878c0e27d2111d26b1009071e0259059107e02749289390838316e4a9740d18b724f1a05ac20d2a45013630c86e90902137200ac0153156088a00ac0b5002a5c5402640b5809a220cb918015809a220c20c80b501a20054037804d08a6) (q (ReplayFast.packedGroup 6 0x199416b4b21914a26de00a8ecc914b229400a8ef2914b26dc4528b20967323b499280151d564e3477a4b21802a3af2452c2070096117c45249b78122005411789b71db6048496149b7845e00fc95b85cb0c0e005413992950c7626dc24d84850096117c00a92c30512043408b95871d2e07fcbba4ac7a3fe61ba4dbc2a51a612296144823d2b0d16d69ca8acc891b13c42da848d005520ee0268835a5264ada411c21f2a59204e09f883a8f6b1bc43c4873e8dd31e24a1446cd879e1c3c2bc86d92b3a204c3c146c9840e012c2f9c45f2b1113e6c69865c890313b41f994d908a753b431a404584ea011220dd0470c690fce040937108a10d9eb5c8ec8864f3b6ca6497071ee50bee0f481f916bd0b5616a94d8845b08b46e682071b7d0b5e37a873e85ab2c8431a422f802a383a116c20d04163e9a114c20d09f502ce17e8309044a5eda04bc30d103625a2022c5cb2111005600a96eb08a60114236404d8c0e09cc68540158166013404b801501eb2dac6c6404d914a215c41f94bd093a21643e582d501ea48ac02680971956005422984051876339c9c58d7905f630cc6c440f5845a21643e5804d002a025c22984051b0e03d412785ff2e5e35e4044965b000a04349c08d88809b0b54114931f009908a611488a4845b0054b0c8d868453215c82c8015255a35fa07ac7e50f96045c26c93bd2be60224117800301e902de2e580b683df35e408b995281d3045c6bc40b3802a362c16a92e5002a119c20c843c808b025c8b5922f005e0114229840510b2215c42d9059107e0fcc48a90632722106ca1e915700be07bc05983af064e08b411488230f6a120407480a8809b362c00ac04b009a17cc16b82a500b20b5400a809708a610144528b3932464f34a498859075e1274364824f277e00148438181271603ac558943f09f2048e1b381228d93046cb478f3b298a5f1465f922b18663b7a026c04b0be60b5c00a809705aa114c2028419114a4f34a4994cb10b21b3414185d50302421c358806f023a043ca62824f0bfe0b64558804d27151ac610b912a8d2b093c03e42d78d2a0054309809708ce229442f885710fe416441f90632722648c9e686ef31520a0c0a28ed5093a1744768896531461d1c3a98f111dae158c36c877d0e160b5a34ac5f30d2a22940b78097002a114c202885904b61f2c0438005210e0604b76943f06ce4e0a34ac41900de461c04b801504b621643e58087000217cc04b841900de0474b9082d68be70054b759857012d071e22581c68a4b1c348ea44dd82423b221bfc2412bad0056c9186e9110e00547858419110e1ba400a85f306fe01bc26e883486ff221c37480150be60b5404b837f2456043410b816f302a5ffc66a883509ca4cfc24f80af0a4917ce20c8097110e1ba400a837f300601bc16a91df2fd10dfe44386e9002a3c2c1bf82d50dd2221c00a8217083217cc03786951dc2025c41a824b09be163cc5c80888d2b469c16a45f386fe0b543748887002a085c04b8695230e17cc7704695910e025c16a845319aa461c4db8145028e127c74e437f85aa1ba44438015042e10641bf806f012e0b5477f961910b2215c3e590590112418c125828322563b822f9c24b2b950dfe0258097298a1ba40b78887002a114c2338eff1e0a4a1c9ee8e9d0d92215a00ac2d508ce106498f837f002a043416a8217268a4adc36282690b96471c29b92e7263e00dc04b84191942126c037869525ea34e4039912b07d6415c1de86b12c520e740d388a50e0a158c42c8f010be63a7a00ac2d5263e119c20c801506ff3364988401585aa09a410b9737036600dc98f841930964d1495b86c50b964b9c24d8695002a49ac0374015a5f2025c00a845302de2b840a1813b06fe2294bab8145136d1ba63748ce31da520d6c548f048dd31ba46718ed48dd30b5495b85cb006e025c3038ac719664f0463286e91d923b5c41a81151d2262a47994835812e114c61785210a361b642c18af88dd30b542e593c10096025c20c86e9106a01bc65c825705121b9c4524cb9914a215c82c883f272252f40a2849d24266492659cac7012e338c7648cb30242045479898a9264a3fd2659cac719c63b2404b84530a712b1e303804b05aa4adc2e5803708a609cc388863b252a1c14452885720b24e440a294d50922025c24d8485090e2b1c08681051d22045c7674ac7914a21648cb8ac71d9d328608e8f0098df090403e4c2f8c7608ec03e49f58b3e41dc8d0484d85121b9a41ac16f298a046c63c83ff1dbe237463846e9a586025a2ddc9dd055a28e229cc24b00f9025ec918096816f1ce4659409793ea02dc00a804b012e30ba24fc4e5007e099409797a10e8a041c2e28029015e0d1c9e540978a720b54915804b09e602dc0b78097002a114c202852d09be3ca441a88a5167250b49e694cd2996216442f8145028e0a0c24e86cd0ac617442ea887f22c225943a38c3318de38ac36c849f27161df437485bb109930ce26f8c32906b14e479484df05aa48ac41a80b702de025c00a8ca11d1245f442b9059107e61b4a5e8e29093a30ce040933f235e53ba617d4c51c252e9626f940b0b1a1cc436a91a8906b0b5498f80b70096531400a8e13016e05bc29c82d51e5231c43bf94c90fdf0ffc46e477f8c0e172c388c2732f9914e69b5804b016e05bc00a8467298a) (ReplayFast.packedGroup 6 0x415407948b58222232ca52478f83f601bc07b944f0d96087c75d8e0d1e7602243e5885902720a9402c80390f1e32ac4678c708f1f19a422c878f1c8e114a365c6cb03f603dc75d8ee7289e03dc45a82471c1922d6037826d15ea19a430393230b4253845bf48a5a6aa590210fc21f1c8a092c7d8478fa9c264a472f8e671cd2047cb0c8b87029e215c43088530ff21b369aa878e8d9703dc77380f7289e181c9918ce2843f091cc0e41fb843e20bc0fd89bb1149123624684f109125bc20fdc0f71dce03dc75d81fb01ee087c41780351a26513c7658035213208ec1038ee91de21b3476c41fb81ee087ca2788ed105e4c54086807f0cca07ec3658e231f7507ee30385950ea607ec22880d7031a464a365d44f1d96081c4f1912f28810d9614493ba8693160c781421f86ca1b2c21b80532bf244fc226842d0bbe311c87b8497211e24ec799965f26a609e41a482992eca0bf40bc8cb5043e24ba1a4c7210c0e09e4a1586510e060d2486388b5113524ee1cc88a68d970d9407b86cb12763f947dc8c6f1cc924ee706893b1a1a31bc690493b9c1a24ecb2f8d3d1d7524ee01c8613110e1ea47068ebb048e34f4638858f04f224ec2c18ef09a7b00cc123919d277d32fea3f90188f534f04332913d0b361cb42e387a908211b2e1b280f707323b9c3348e0d0d9623bc63846cba33a1b2c6868d3d0066091cb6a46cb8cd200e43658c65197e48947e14cbf8cd2181cb3e8cbe86cb0d947e6c43700a657e4b19842d0b8e4dd27afc5df1e67433cc74821f060612ba452d6332bf210dc029842d0b82311c07191d086cb0d9407b8ee686cb03dc45283651f76399c7f38c6f840e31321b2c0f7114a3ccc7af932506ca3e947918459022e31ba1b2cf5f264a00cc1b2930f0f962164b0c43659e5a0d94b0c4f5f9c8a394c10384591e22514a799c8a51e6603dc7af8fa51f7a51fc12088590f96215c82c90871f8f41740434f5f81ee46743554f3381ee22947348e451ca6081ca3e8f1190be2054760c23d2b0126f621b928b247e177c83a48a5914a03dc1cc8ee7086e311c45348a58732229499286690c0e00e4229801f1a72391c13689311e6e4a544de92a49c8f0504ca388ce88a7181ca3784511786114a452c3990cd2181c07b946f114e338c1cc8607171e22942cf907711cd388e7de93a11e45356e08c93a099c7383475d8cbf9db2341c3e58859195751fc77548a58cd209b44988f372ca64a9414a821b321a22925b0c2890a630d0465543e3852e1d541f18b6083f716543038665100a1d4c29881fb217e0a62655c23f02324564b9c882c9673181c9cd84509643246c0d448a5852e00e445249bd8b820a5414b86690c0e31d4a378025003e5ecc9b7905702be129c06548a5af664dbc90c80ad0055114e2738453082d1b2617c86c50b8e52fa351c2732cc5108637a90d4845f136ca8f40f781ee08bc03f8669002a181c45293fd2cfa509c04a8edb002a10843eb87e51d563bd4b3a8e96845f03dc98f80f70c0e19a4117967d114910869c889b7002a32ac7c8422f845e229218fc6a31bc908be117831f0102181ca1380150d925fb486e80150842012c00a90591d564cb477a46c9863e106407b84e502524c14a9e86070102509c33480150966501477a86c91df510863e4854101150c7e00a8e97114a181c18f9427002a3b6c07b86691c1e045421087bd8272233a210c0151db60454bf685410842022a2a0c0331d7910863e4845f08410c7e00a8e0f002a3b6c08a97ed1dea1ef44658003257103de07b8091063d0cfe1ff89bc864f0464711431f864e08ba07bc8a5002a3b34193801501ee4c9418f8f5f197d0c7e99280151dea0c7c59c8015271a38d218fc4e508be00544768129260a391c73b84a10ade06bc11e92ad158a0a243eb87db088e421c43e85410462051419f969e81ef0c9c00a860701ee0c7c03f94271dea00544758b211db532fe6f395f51f8d2c8600a8cbf047e2c8265fccbf047a295265fc01519c50c7e00a8e472bea35b207bc327002a08bc4178035313e3b6c18f89b727221f6c43e823f16422b14144844701ee588c746431f802a0c9c1178035313e3b6c303807f284e20bc7e38f4b1f220944655814702220c7a590ca551e4926de0a79108864f26dc19380151ebe3bd251cc1151d2d28de0258cbe864f0c9c4db8d5b114a020c00a84190c0e509c9a9965f2646163c76d8257146e09e495b91432c1a431c76d801f11ce236cb3888f323920fec87d4a378c0e2354a1346c989421b6453243279642229436480150832181c95b85cb2bde4f04388960d0b4a0c9c1ff8a3f146e12ec51c4b21914a1b2400a84190fdf181ca1392b70b96450c38883270fdd1b2600a8ec10d922c847e346c9936e094c3644ec1810626dc45280150832181ca1380190482235413c87391782319447986c90db23f3271ec2792d65356e00a8d5b1d993896aec89628a17045c2854d5b802a361496980150832487c75e4ce782c2462263ad14b18e9338eafa8d9a914b00544528ef2997f5d4c9684cb980664ca2659d5f328063a32590d38d1ec522964528b21136e4c7c33486071966005475e8e97006657cc41887c89967229459089b7264a4c7c00a8ebd1dea00cc123979f010d2c8600a8b212576383a655c04b002a4cb4c368f4a85af181c94a86370c76))) (q (ReplayFast.packedGroup 6 0x3b6c090831e8d57091c35549319eee1f32355c0331e2d123e07b89311d7624c4703893103f635f449886ab21ee07ec303848f044225a4332890b04763cfc62d8c710032234c1068ed7252a1b6436e88f29e7f1154236885720b2552ca5c8f1e92d3184c443860728de242c11d86370b8223bc718448f8c26221c303866928de242c11d96b317ea4a9439987210cba17049b78e312406125c01280190822123c21189692b8d3ce61e7857322d124a66388279125138c6303908f25b2327e2e392028cbb2bd433486070cb924c67188d3b1261197663884df193e197401295bb0b8e170463087212dc538c679c80f71c62383279ccf3908aa1aac87b8e31006207ec7e182291e7e63646394f3f88aa43dc0188613110e3cfc7af85731c12010ca4c4fc39e721aac7188fc28f534f042e385c10f52480c00c908e9f87181c334946f08aa43dc0188613110e082c79f8f5f209e3e8642d8f77922a51aa7afd8d91c553cfe29690f72782171c2e09203211e00643d48165222223440a491289e7338c435581fb1e72088411488d318e257d472b4f398c26221c334820b08b2010c018946b0f7e416404e82830cba384a799c24722d53c5e8b587cd12e324544b84e31848e116401893be8cbb327c63880250c0e51bc9d3865d0eb2176c2e38c60993f31c401380250c0e51bc31a87330e42639c630c4df0d4a129424b848e974f1f3448a88c092e3082ca3546ab83f61aac6be86ab1d7e1aac703802f0d562e9c63084550ace51f4a0487ed10b2215c3e59059245e043409089710482115401787ed047614b47ae94df10166224066925698c3552c62d86072c324c8c42c988f1e3d316eaa58faa974f19a4017857708b258643f6885710b608ec82c89152f9525c6aa58ec88d5707ec63086ab2bee25c41238def08aa327a4b8c03312e2373c129975e92e3184c4438c5b0c0e19a422c8e311bea501436c897117862e9c31b4e318c0e4c8c6ce8287171e0a0cba48dd68d571aac6304e23828a468a70dc03324f931be2ab843298c33844498893b841600c422c960128d524c60fd8d609027318498746cb808649da0fdc6cb126207ec03f844d211d07ee3658c6f00a607ec21b8813085a0bf47c08f329027204c4988f171c36383a498c6cb126226ec71849319c461b2c0298039086e24ec498805907320a24c12945111ad24ee36595f900a610dc2168483188e177cb1981fb0e2a04fc79990cf12760e6446783889e674a2c3654e238c0e388c36546cd8f9e424c8cd87c910a604740a784630d9a4a72711c08100a6609471184509e2f204c0fd8eaa9e231fd43f987e520b25182409c8130c26221c3658e3180fe00d47188437188e3c72718c60700fe1144a2780532bf210dc2428f5f0859388eb198437188e4dc270dd0f703f631c44988f3b0f7934f6004932690271b2c4098d3d18e210dc4704d3d83f61b2c40990f702ca34f470d8613110e24c270dce1b00a657e421b844d092e10b484781d5123a05c44804e1ba1ee1134711908e9a7b386c69e86cb102643dc0fd8e8d0c26221c49890d318e243dc711c4370272243270dc1fb1d4634f4365881321ee07ec7468613110e386c08a89311d4d386e22c8c1f006602143e487cb119621647bb94bb22ea58cc0bd8fa09a7b07ec70248138c26221c49886cb1026184c44381fb0c0e00e421b9323188e1c5409f88cf1e39204e40986cb03f61684a70843712b634f2409c613110e204c498c6cb00a657e4b1984370b8210b42ef8c4723a224c4945893ba0ea48fa409cc6f03f61b2c4098613110e181c01c84372646311c78e8e1b027e233a409c613110e181c63d9633086e24ec4098bc28d5711643554d3d8c0e57e4b198e3108a131be36580532bf210dc21690cf251524ee1f996328b1316242ba9018925f53244d1478f879a5a62365c1fb01ee1b2c3c7892f1f723f947c1828912763cf46378e65006a622cc4f900b20060f542c395d29277081c07b88b5189a3992497c6cb03f603dc037892f12763e94791858508e6051c144948710ad24ee0fd86cb1a7a24ec0374d3d81ee3b2a497c1fb00de1e3c36580f7116a24bc7228fa50b0a11cc671c241109924be07b88b5125e32ae123823d1ca524be037892f1277081c2c28f1108e524be22c806f010203dc2c2892f2e7a31c42d2988b3252394a497c58508e63f9c42c87cb2b42394c45ac03928011e3e07b8ee701ee1b2c5bf81fb00de24ec3c78fa51f625a8c791478f81ee1b2c5bf893b03f601bc497807f195631c42c288b5040e11cc42f88152b1e1e3a45acec91fd222d47964cab970e081c6558fff11923ce2655c4592b1e203c40a87e5210e217c9ee80f31e7d2e1e7f388c91e5924be07b86cb16fe24ec0fd806f04f224bcb5983ff299227b25bfcb7f1f4a08fc7d84b7f848a08f4764493b81ee181c991919d03f601bc365893b1f4a3ec47de83cd0512053cad1493b81ee181c991919d03f61b2c303932300de03dc49d48a3840e228a49dcecb1dd6081c14488a28f1f3b241038ec08d9707ec07b944f0d961e3c57a826d125e3ee47328f3d1f06400c01981170af6136494d870517e924be037892f16fe091c49d4b7f9e4623247dd493b80665914043492f9c422324733478f8d96513c0fd80f7043e1e3c7dc8e651db63cf47c18f170066022c3e887c91012) (q (ReplayFast.packedGroup 6 0x2edc1b48bd284630dc41b78bb283f72dbc5c1836b16e107b637b863c837719a414b93a707760b3a0dad31f0045029605282ff076a435c1d040a5873e0e7419490d6812b0a2402b402383f6008c6c280231d7a07b401195f51d99015e021846328d6249404e402381ee008c75d80a500ae23ac01181fb01ee360c0fd80f7014a015c01180950442082c66593a4812b01fc63893fd012a09bc5fa806f02ca5acc2c481b51bba36640a98230836b00c4105952b0375008e052805711d6181c0fd80a500ae01fcb288613110e06d41288c710046370c6c98db91b760a1e11f8a548047029402b81fb0c26221c0da825104423adc106802284a3029402b88eb014a015c0fd82870c26221c0da822100fe31c430396510c26221c0da8d7f040e423cb048d8104a2278c33282d5063e3ce485e8db685ab367c6fd8341217a0f3c1ff8b2e850f029402b88eb03f60294309888700ae06d4110820b0047029403f908f0c0e015cb288613110e06d4b04913909c2138c638803d26de105c9e0849916022b8c28a920305aa18d42ed97a5004652340ea8553095e429c0d283032e16198a0dac07f211e31c4303866904de2fd4a3796b325ae176cc684057836a015a100c7350c75015e02b80f704023aea104c7010695080605282e70c26221c104805703f608046e08dbb1b724c946c9828716c23722100c0571d7e015c05282e70c26221c104820100fe423c30988870412139c8a5860722720d22100c07f211e4c942688613110e08ec1438201041a3462100cec904023c7a1a4c07f007a4dbc16b42e785ce07ec02b8d7c85cf029485780a500ae07ec11d826f05ce3ea4c898fcf08aa010cac4431f879a15d48b442e7814a09bc11d80571d6e586410696ce836b06d40524057814a06d402b42e58db23b5a0dac277215d015e02b81b501ee07ec6c142319b32375412290d1161d06d60528613110e08c4104807f22964c94018805703f603dc172834f2bea06d2172d1e71d910826303807f08a2452c334826f28de0822118c05701ee07b411895f51fcd08c6018823128fa25c442d4231abea3fa20ddd3e71e8106d679683410442082c4ea4057814a06ec02b81ed03f600f4992807f211e134430988870c0e44e45e182d7047606d4c888dd71b3a373c0d7828906823b048cc8230836b01fc01e82d7047653642488221036a35fc10389e314621994b988da4836b3b240da91652c310a1e332828684033b5c08c968c837707ec0f681bb0442015c10082e5040e278c33296830b3e2772172cdcf1b2a356c6e842019dbe3b246cb836708b2054c11e83648377015c0f680a500fe423c2688613110e07ec10090af0cca18bca6c84912d0611cc42c885f232e20546bf81b50376644476041bb8a061c3c6c741b586ce3b02058cb512bb60d2a02bc0a500fe423c0f681bb00ae184c4438607227200f45e18f1d1032536422998cf05ce5bc40da820b2de2199403f908f09ce00c430382e502c20a6418f855f0cc6030421380b115990c7e32884330082018448a885b08e615dc1a442e7884a108c2a894170b6a198a172c0310ac63e84239416182c21d6c2af42d587fe27544f389d713ba0a6e3bc835b1dc9082659c8208850f181ca37807f211e139c8a582870ea6196c68785db05321a941db87270f561ad431a405783f607b405280570cca082c0dd807f211e088414d80550b3e0b9427884af0d12038c16a42e58d1a122424282d58dba2b3a0e2c1c5166d0a6e05281bb007a015c03f908f0536123202bc1fb014a07b40dd803d0c0e01fc84782d50b8e0884172805709f2109c58c965685cb123437d86f50cb6343c32f935f053210a417f83b7085a1b8c20387ab0b3e30b476b8205159d0a6e4598b34841318dc87c9690837707ec0f6820904421994052807f211e13b427590af0c5e536483b859f09361b140dd4209814a184c44382018c0e51bc03f8481211d06ee50e89dd037629a20f6d2bb0149029e1e39428814b02942478ebc814b123c07b8ee7091e383c052848f03f6029c57a822d15ea313476640a78066029424781fb1db60974053822d044224a40f6811501161f443e488151d9a567471e88cb205107b687b8e96814f123c76d80a521ee07ec30382a50cd20164a37865d014e0974019820b1b36379c08a829a81e7176c32d40a783f60294303866928de0a9402c865d091e3b6c12e803321ee3a5c08a808b0fa21f2440480a72182431c07987a906825ce446d828323de4e9a079d055022a232c0798f90814f181ca3780a711a64f042e08e30814f3b6c12e8033022a022c3e48edb0c0e0d04b9c8283274e3bec5a894050db22cca052c0a5014d07165ad876d16b9029e2478e0e814b07ec052848f045a029c6268dcc814f07ec052848f045a091c0198931010d02962478e0f091e07ec35582471bca00cc303866928de0a9402c80870fa21f243ff880920aa0c7c6f393231b360b942dc8bc3304e080410481af038a029476d826d11a902960d78d9b18a2315401982e723965504ba48237014a029c14881ec85cb045c01980870f9e424c3e490550fa220cc4048c5118aa19a41528607254a18d413687051db65504ba4837506825a5c07980a5051e0b941b9857907b90c7e3e790930f92379418f97e71b350c7e6f286070cd251bc152805907e64a9431a826d0e0a) (ReplayFast.packedGroup 6 0x80640f90ad03c907c60da82010046015413998890c0e2b2c1a4863b0e460e2c4e481e5066207c219cc91311e90806011805504e662242cf81b50402008c02a82730c0e0ce41a4863b0e4620641abc607004609cc31d988908a20064013807f03d607341c988ce8403008c02a827330ea181c040908f227213b42778acb25b654cc1004339836a008c02a82733112181c1a4863b0e6a1c8c19c83571032423a1acd1e12f2e604c3bd8a8886af006401390ab03ce20a4a144339903e1b7c0f242a78d5226c20f9c5671d0907c64149399044a41240f886628397072c4fc41e1a5f21eaa0e6c7171d41072e4f182a71421068e52c85752da506565408a850ed22a0a02ac023012201520c9c05308a600dc03c842d03960324b61418d8f66562c3d5417d91aa05f446982a711ad056651e8a2f06b62a0a02ac0230b96015207fc01b2d6903f607e80ff06da0d8c51340ff93d60d644f640fd9342266c1ab89a281f73b9453386f7182a02f63b48c188163042c0ac815b2d85015605e80230162015432f86f5106903e651e8a810ee22a1202ac65f0c0e03e40a0805501fa114202ac0f9028206d40588055215a20a485b865f0046181c31d860703a64c8c1cf91ef0d563b9207cc1b50162015485690b70cbe008c30980fb0d562d4407c9947125e162207dcee516c603ec4d189b103a60dac4cf40f9a15a20a485b802301f2041ca1b966f23de074c355839f1dc903ee7728b63134626c41b7899a81f3008c303863b105242dc0e9908f073e03fc2aa8ee503e60ce435540c59dca2a0c5408777147901560da865f0162008c0c6837500aa2d3421080c522a6064cb7e91d3061e0ed4036837120fa040a062c0b100aa2d3406281410102063484780fd0c0e4c8c0da8023227201540588375033603e494f92b681f34d0421386c70ca22892062c055004606d4058818d06ea0314b3781e525ce1ae432e9947020a04240ca815d16a20da45b18552818b015401181b5016206341ba816f0c260314ca38b4d119e1624b04908e818b063401181b501620dd430393232cba0634040908f0c0e06d4011913900aa02c41ba8acb02b6031407f855501f20cb499881cc81f3008c0da80b1031a0dd402a8195169a16ea02ac18d004603e402a863127e9015607c8023036a02c40c68375034605040c780fb00aa279435b92b681f759bc0f292e706ee042a02ac1b5004602c407c81a3028202048a68607211e4c8c07e84ed13be078407d95c300aa52ba0f0c0b10b69068e07c8023036a02c40c6837503c2068c3a7890306e11d3e19b84eb0b3d078601181b5016206341ba83b9032e0fec194833503ca4d0487f908f018a07842ddc37102ba16d62da907713b516d67728a6701cd0dc6ca3865c81f3008c0da80b1031a0dd42da80f903520504303837081f30504040860701f1154e7648ee514ce16ec2a9465f8102391a2dac023036a02c40c68375035606842da994702ba167a2dac0b1119e423c2a4859e86eb0ffc5558143134626644d588cf29920dd421089b106d6267c35c85b4884318c421081e486eb3b241068daa831b06340588b4d084506360c680b11206108a19bc105020e0ddc83e418d836a02c43ff8607031a05043cf833703520dc6991859e866f181c1ba815d2852197a0c6c1b50ffe181c0d581a10f3e412c32f40b1816202f6962802281631e2433281b50c0e02c485d833710520c241b840b1836a19943ff860701620f943d4878b077502c601186650f121ffc303946f30ea02c40a0819b031a020456580bd0e4e1daa05ec66528ee1ecc3d786b90eaa1d3c83e98108163008c33287890ffe61d430387a90e4e1e5c0d38375159602c405e8e4718e920662788485256d1e5e3cb84228f3f181c31a40f981f211423c4c7a90f12050404087270c0e1994a37802330ea2b2c3b5478990321ea433281b50c0e1e240d581a30f16197e687912d0cbd1e2640c87a90cca181c3c4879f1a1e197c0d081b52259206633287ff9556050c4d647a98c0e51d21dbc3b7177e2ed41b08bda8e3b006401381e68163181ca3787270e3a4b6c05897ac8ef311cc76d476da5ca008a07dc0810c0e073407d84508d8f02040bc98750c0e1b1c3b5d2db08a11d6ea0b802a8e032d44aed90c68def299c60b46b5a16e235489384808d57290caba8a41147d1a260d18973035519764cc89ab0b6b17bc4d74589934226bc4d883a31345154e5c18b810eee2dc22a8c4a509ce10cc328856089033b5c11f8ee483f712040fd44f99db63b942c18480891f13a4b71448db28a29220f0c65103c210ca245c65118dd109e1cf842686bf26c43b589a882333b9408c835e89032f545b98c1b0eda2f42229c6d52cfd07ee0fd8ee4884f3b941b4d79714850d761b4835d29810da650c8369144d1096212990b17891096212836b06c22ef2212cbaf06b62eca211d56713c50eee68782990cbd0ede5d88bb906aa2f1a1cfc98909160d6c1b58a18864f0c9c76d4371a7320dc4112435f933e0d7c4d04375878e0f0c32f437382323b921b8d049292104661b881191cfd0dc609081151ead0d9635e90d8864f4ad41938e708693172c011431fa5b604120f1c02703c50b9e3a985950f610b5660c8c150ee22f3a08cc1191c5509465728aff160908c6488890f097e23e20ddc02304d206ea0fdc1fb0462)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45040b08563229a26cc1b69169064d084633482690c7906ee85a89e506860cd4345970b279d04fe0da80550c0e04fc3328753083504fe10886690046181c1a49613057e06d402a80f706de1db403893250c7609cc89c90ad027e008c303863b04e64c94b09805501ee06ecc82837103521aac48c8546815b02b4352413f827e31c43f788dd299201ba09fc3d706e204fc38a82a718f90dbe01183490c0e18ec13992b72c1a0afc0da803700aa0dbc00f8027253207a21b8d00b1cde0dcc22c8c2e86df181c31d8273264a4adc01b961318e21144273833706de209c9a0436f99f2651c0a08ae0866f209c83e42118c0e0cda056c21904225b0cc82921920ae129c05680ca86c701bc7c14337869218d20dac1b506921ea216ed0c7073d06d60118091036909d67f285731fd106d6011836304e608ec1b882bf006e06d402a80f70c0e0e4c1c883ff256e172c63282dd0c0e03dc02a802304e63b2c31a83ff047609d48a681970a1e0dbc19b83771366233c568433787fe0cdcb4f83b51a390e4e8058e6f1dae0a243738cbe87230dc430380230b9618d415f8037256e126463286ab0da21944b77891917bd0b762b18a6705ba592408a83910ade40121c8d19d185d0dde08a8e6914aa388208ac1151d2909d6473827501cd0dc6011809106e10dd67f28b871ee10dc6011836304e60d240da805501ee181c95b86352c1a167c83b829b0672039c13a8c7c865341f4194436f9db6397c426877886db394c26e8fe686d3054c710436386921c6a1aec60703d64494679435786ae3b241208e5e86af08fc1258e52867b4b24330429b9cde40cc14d43298206651a16ece690ae6399214dd00b202639bc80c829b1dc90afe02a843d0ed90a6e090845500f90946529825116e62f3213ac9df15a109465f68beb0ed22fa20f1c4ad109d015601192c500a905f69a9965f004652a41fd81ba82cf59c401b92fa82935bfc71c856f1c7d0156309817d00aa0bf41838309110e01646298289044a0a64594405583c601540a48c7102fa007c22980270032009401198750c0e059c3bf8839091e31842e493c117760ffc9a983fa83c701540a48c7103c6059c12886652f45094602a8023245605f416e8055029231c446e94c90046078c0b3801f08a6009c01290f730ea181c630848f218e20a436e82752e6d06ee638965f0b1e4d4c47390c70376236a0f1c17911dd06ee46e88f505361994921416780aa0524638801f08a6009401198750e66059a0bec055029231c400f8453004a008cc3a82a5254652a402c85c902cf1c84630414980aa008c30382510292059c0be82fd060e05e41fc82732b7105f6011805530ea181c0be8665278251bc19e417d80460154128814902ce181c1ff82732b7206ec0be8305057e522a0bec60702ce0ffc38885c904e656e439c98752406078c84782bf02f906ee8a488290662412494641678c0e19a41348af5254651bc97196b30b920ff410a81e28293094402a90f70c2606ec194830b05fa0c1c184888700b2314c6a48ce519fa059c112820d029226d2194c055004661d4194866527821cb49d9833d8b920d5a194c1bb04a2015487b802330ea181c16e8329067a4b5c8ad90d111a2237446d94c91d1a387c0a98f12867b008c02a82dd065206ec12898750c0e0cf4b09836d21ee423c8ad88dd11a2532474691291c3e04543de433d804643dc19498750b92480c847915b11a223d446e94c91c3e0dac1b788d903be235216ec0550efe008a0ddc05521ee008cc3a8607054a19a41348af5254652a402c946f0e025acc0dd85c90e424b5c3b086dd224e0b4c46a8faf03b20d72128c0550046181c1a4871127824a8c12882dd05fa0c1c1fd42dd84a2008c1a4833d00aa181c95193c105ba1c8431889c906ab4b8c1dd42dd80aa008c91583490c0e015431a802325461c449e08251216e0cf41949875240643bc87f908e84a3008c1a4833d00aa43dc303871106524f040b78251060e0b7439990d106c50b7612882ff00aa0d249e0839100464a8c4148307067a181c388816f245609d6011805521ee0ca4c3a920306c6423c82295bb12aa235c46988dd05563b5a128c02306920cf413a805525464f04303871102de43dc309836905ba0bf41848179110e325488d82250c6a3b6c51c83550a3209421b6d22b24050d5687b90c70c26423c47988db11ba23641d1835511ea3b94318942901f10da60118349067a015487b86070e22431c19493c102de48ac1b1c02300aa61d430992030dba423c47988db11ba0e8c477863111e90cf601180550c0e1c4419492a3278261d431b863b040205e496b8019004e079c41494290d690ca6188833c83c761d417e83292406423c00c81e286af480c477908e867b181c18a946f291619a414c405580464b1402a432596f62ab2177c05308a6177c82b807883e3086417783e901b20cf206bc0d700da515482b40bd982a02f460b40558046015413998750c0e07c40da836906920c9410086370c7605e439a872306da0d8c1ab436d86da129427396f108a2089438e43578c0e008c139863b0e461cd431b8179264a61d418282ef0d4a50cc273855108a20d5c2a7912686d306d40f8802300aa09ccc3a8607069218dc31d81790e6a1c8c1b4836da2721a921b4c4a509ce156c2288559003e122a1b1c3310d45) (ReplayFast.packedGroup 6 0x146c95b40c580da02c408c80230189046608c911f0369046601b86332caa446440f811882cf0b540b3877b0ee630aa0b3c2d517ba1dbc5ec40b180da041c39c872100ae008c14e9115007e172c95b8371092e148428d835d1dae059c31580b1221e42d4a2d90b71e2a4f92058c0b103565d1485d4167b0b209d40e541078b3e41dc5364105824e041a02bc06d00ae1ce413485cb256e125c97a9859243e0c14b358452817b2f2c5fc877117f5015e134802300da44542e592b706e2342c379860925260faca9a80bd020a39dc81790291bda00bc0e8829303fe015a082c02300da445495b83710b3e172c1348d0b0de6182494983eb2a6a02f4b3b9411002a0a6c0ff820f1806041494980150d7a1c1410c89c102ce378caa68e6e82cf059c83b81cd15ed08661cb9433021a08649ba8432820b59dc1f5803f070a0e04a1981eb00520aac08281a50faa0d42155c20f077e59841a884332a7a350ca8c429b84d2008c0e840c5a22a03120e8c2cb28722d7a0b3d53d02ce0e0408481070042056c229831882cf50cc1cb84532e0902f683b859f05a902c64f18a3d05562842036c06d016204cc98940b180da0d9401185cb256e0dc424b922b0c7a18d49808269322e516c6168ed71952353c9398d5e80db024401180bd2df601b41b280d706e2167c1ae80b082334714b3840fb945e2a0c1b08a2081af09a4aa740c58b3e0d7205ec09100da0d94011954f04d20dc42e58635322e30b4058ced7053601ce00a9085205d01b6048836500460314b7d890306da014c05882692ce241dc2cf83fb01f60c3c1da806d03a6276a036c03700e601b44ed40b186da00dc029802306ca0314481863d2d22114cc4d96710b3e02f410b963706620fec21983b512f202c40a040bd8c7a17242e1803700465bec1b2816700e600a40e8819925aa035c18f83b5017a04621b6c365018a240caa78269216e172c211435f959a00ac41c8702817b0d7c19391f10ae602f2104c2093142431a062d54f06ca0dcc0e990ad018a0db454143738b96108c1b8d60d256d0db651e836b14410d96139954e86bb29b4540876f15090d5e12c852483df020c0f74349b0f618521a1c4e126410cf61a98e4e866b137c8994315847a2282100d0a304010bee368836485b71b548e842d79722008a15fc4e726950aee336974a855306dc2d442998c7e64d20fcc03f27950726296882481530b6c054419b84862bf20bec44b0c4d05b618685b082c317fc696413f880e2d9207bca7d2ab5030612491b680d70c5403540ad833601ea035c3110532578a02ac0c102d9008e011861301ee01540b0813f015a19940be82bf0c0e1c9c39692b725ca342c03588ef220207220bec17d004602b433283490c2603dc02a8161027e1cbc39682bf256e4b9401b8b5f05f6633cb3483011a5505f61a4861301ee01540b0813f015a1cbc33280230c0e1e1415f80370cb607e435c81e8815b008c048802325ca172c01f92b7263e05f430980f700aa058409f833d015a487c39c85210a3631c48878331042102b63038023263e44e42e5803f02fa184c07b805502c204fc15d8631066a0b5c29b82a9071602b42a5835c867b008c97285cb007e4adc98f861301ee01540b0813f02fa1e6419e921f0e72148428d910f0662079431882fa86630ffc19880710d110cf607b805500464c7c95b817d0c26058409f82bb0c62167c83b95ef067a0d5c4f9433d8c624b942e5838b2342079216bc5cb007e443c0f281eb066209d49cc882926910aee98f883b009a1a6437890b50bca0cf2154c63105761e4c34890d506b902b601b87350e460e2c1ef8a950159084601381e882fb008c048802302fa4c9495b960d263e184c07b805502c204fc108873918e2146c8688357055218c446a42a992a23d1c7728341129508463038023263e05f489c80f700aa4adcb0683490c26058409f836d0c620aa416b837104222352154c02325ca184c07b805502c204fc1a4817d263e00fc992836d0c620cd415f80710c0e44e41b98375068641ac1544373b20a06821b8c03f05ae009c89381eb0eb2270216bc03f15920b5a1b7c6512ddd0db698f860710761a643788f6907750aa6303845109ce225c99286310e6a2b2435296ef21be22ec4cd89a3055226721a1c3571f0d0cd630381e503ce1afc89c80270366225c59f42a78d161a6439f4275860a0c54112417d804602440be4219a0164064302901282fb184c07b805502c204fc0be911f0692008c303931f256e086439087390a2a146c1ab839306b21b449f2865112a2114210cc02302fa015497292b72bde27d2108ced7048239ba0bec3490c2603dc02a8161027e008c303817d0c620794b9b81f904221c8439c93b927c9084607b80550046184c0b0813f02fa18c4b9b8027256e0d240f286bf0c0e126c0ddc48508a106d601b881f22324d0419d807282fb05f41a4861301ee01540b0813f0046181c0268d0b047663741c992b72c1a1af401f81bb0a360becb3482ff28520b5453381b504e906ee39f859f20ee1bc416a41b5879e2f5c5ec85ef167505f6011866927e505864438d34827f01540118607036a04fc0b086650ea64b8c82382110775058609f83c9036a015401180f70c0e0afc99294a90692584c31a863b047609cc1ff81bb256e0dbc0ff82191a3a1e4c0be830f06e2)) (q (ReplayFast.packedGroup 6 0x466024802305560b5420d811885ab01243098119110e108c2358ed70b361cb40e9863916060b52235c0230556008c41e837f08c3005477744238232012401184231f9a0e2e1c58ecb268e3b52211c01508463f347754423802a008c22a8fcd0ada11bc42c8a2d1ddd04667668ef50092008c155811887f7561c158800b2506203a08cc0491dce0464230930b108e227cb6642d585aa4fb467692c68797421477341c3aaae070c2f043bf802a3bc21d8c28d08ca18041208a2d11521f5c281433b82a63cba0c3c8490fbe520207dd3af0111012602480fb1da5012619d842301f60efc0248ecd007a061c0a783b126fe059406d897d01a635fa1d8c1590aa9061e2b68455007a11ac92d937f10ae04344658e8c8093108c1bb8423067603ec1df8d271a463dcc7f7856b00923b6c2d0917907f50126231856b09a6545c024886b0bf663c2024c14f09a6545c08f886b10ea416442998f10ff24cb4ab6809f0a8617f40c38049286a0ec41e54423867603ec21190bd1d9d108e1df80fb06760e4c2ba8ecd28fa21648cb856709a616a476487130846142411d92b28b5354ec2c4d5f71d6d108e0c091970e265844211457582b235fa1c9c5551d990cee07d85b106760e4c717857523f6359a2bac015072e394a1c9c3bf0b6203ec2c480fb0b620cec1cb8554867703ec70483930b5203ec76b833b072616c41df80fb08aa15d46e7802f0ada16f22e1c5ff09ce5cba2bac56708aa15d22dec24f0fd90e4e2d880fb072615522ddd6731f4916d622a947d10b203ac74845b181f63b322d4c0fb1d9209348d8458988aa15b42bac24f08de21643e5916b1afd10c636984308aab00547654553913e0dd22a8d6c305dd153ea6d87c920a5152e13e89770739151e51b83628a770c2c1848c008a6f1e1c445800b2db914964178e0e86e70a341b945038002420a02ac055035112062408c5e863b118c29240fb8a060c7407d8519802a3bb2281c50302b2146229ad6510c1a139403f9599245646545ef83428a330c7407d85191b16534c758451981f60c741df85030a3254ec770856d08e6215c82c8859210e362c8f3823f20b9140e1c985028a670a345cb452f84823f1a292c02f0d95140e07d831d0a051466110947913c5140e70a954b1b1513be343894689cf001cb3644dd9bc63b946d284052d75122ec7694d8890322dc29d93888837005470643878dc23aea1b8c2070b7e636a18ec3bf01f615b43a541f589064d920e9c59b026a0fbc1e3949d2b6206aa07dcef701f6074c85e81f51b0a0efc2108ef28637526c1f7859b2ec60dc20e9c3bf01f6106c0e9831b07ae325473b8c9706e1074e1df80fb03ea106c0e9831b9db609648d841d3848636141068353036e05bc4fc89e303a647f45108a770b7a0c6c02183868637426c84f831b074a0c7220dc1f5044208b44f143f9824212020fac1f5315a58cc21b8053085a014c4bc841b247d07d601c80fb077e07d492d88ed105e04c48578edb0f8608ec1fc848b1522130e80196031e79122e03f95ef096653640e780c887f33b6c24584dd29b2038c83484c307f2128480195952c0a3cf226ecedb0b72432c26183f90942400caca8cdf1e79130e76d8c0d0e263bca25cc0392cae633c0bb448babde12b41a294d889034254904441b83b6075c121893c878f166c39894d6868b1a34c6f41f583ea0efa082c15b068a04121c3ce5d1ce10c0e6758e7083eb0f5c70740fb9d5603ec06d841b132103ee18180fb02b357e4b1990af247e120409f40fb860600f41df81f52bde496c857848b14c6148428e813726fe29b476d85350a66271c5428977078e03ec1c38158894f053c43641f5807a01fca6c925b215e296c11d848b26fe04dc76d84a7147a0f341b184a103ea298a253d1bd32a226dc4e3448b8b42122c53643038606036c4c8841b1d55123e069885486070e5c181448b8ae215947c7448183ae26f2181c52f077e0c0caf78a911dcd0c0e01c83bf060638d49c68e648607096c20b88ef14b607d453184b9096e2644aea8a8083eb12b4346869f0b9e2a2c259830301921b8c0e78b85098a2aba0d8c81b03ea06c2211c4d30aca1c4c28144218086397219dc59b026a0fbc39880bb03561ecc19d80de8837034c6c243fb82ca26dc4e243f989423ee21f4c8812c810f7e8bb8cea87af118c675432b97de0cac03c43bf9da23c1427f8ef48777338ca3d43b5a4ea29d21d1c053219e505c0ed98e8873f116467543978072014c21b8fde872710dc526439181c60b6a1c5c0151fd10dde2d08f9714d90dd62fd828d08ca29d46ae85eb0c890dce14e8b9a86e31cc4915803f07de3204a4e859b09c6138490187b3248e06cc97c90c303d10db6404881504b617fc19e82892e6a2d4a1b2c74320d248a21aec3cd04b22c1c44a881723810cf612d85ff2dda0a24b6f9130866316fc103803310010c96152805904d248ac2e5933925fd0b56a84967a855758cc09f95f8853739b460f8fc084eb172c95b95c303c908662e3863483a31d9c60c96fb222a50ec64441cd867a3edc73141cbb22e1d7437d8450836b010cae4411980463be2083c24b277d0316a5c8881289902c602180738526528202bc09100ad01b6261832480af015c062806d020e1ce42408ed70162008c96280730725031603680c501620464011911506ba) (q (ReplayFast.packedGroup 6 0x16ec7f5432f87de0cba198c159002a008cb99833d08b215dc198433da9fa3eea198c015070d05660ac8025134a383a0acc1591d990c0e2268c8082b30d7c00781590cfa0c0c96283b120110c0e00783ad004a05641988c81089a0c0a198c00f02b219f41af8fcd08d640220acc35f001e0eb4012802302b232044b6844d06d90566198802306be009400783ad07de00e40bc81590b2a49143a981310482401c8018f3d067a045c1448705011255143d687d103fe4be4449880923d641b20accef506be008c0078025066209040bc839308c633ac81081591e990e4e01c8ee700a610dc216825712f20bbeb1482ee865f04d4398859b2c920cba198c02306be26f480383311f710db61ef900686bf00944d28e0f1d9a003c1af867d08320f2a1b0d24727ca069c634891b2cb10cbe2a5827d0f5a0cbc1d0435f804648dc77b415982a6110208ac0151ccd00961af802506be003c08a8fcd0cf9045600783ad06be056408a817900460d84c56813107260db4704439384ae48fa1b6cec906da3fdc798854f1fe90db67f18ec9139a02243e887cb11262164a3e8b071ff50d8608a8ecc86bf0e4c08ac115004a04541af8fcd0cfa003a1afc115001e05e401183ad02b262b41df813104fe10dc91f8257328e05045744257886e014c21689790102076cb194025886e3dbcafc813f2bf2125c24c844d00a600e40078179075a44fc229859b0c96176c32891950d4a0094013871f0e060d7caf587ac826310dc029842d09560cd43ab8446822b003c1cf867d098604c441783ad0b361cb4b2480151db2005422c81151cda5a042364115802a116412b811500f904c6007839f0cfa130c00a8ed9002a04c44768091215e1b243178631053a0db4a6c8a01142a038c1b0834f140504c609880150a4904c600a825702623bba292d6a71cd9130e181839f873e008c00a84ff1dd90ede389857705090e7e1cf852500463bdc76d839f00461f0c1db82591cca23b426143b7873e3b6c70788ed076e4f247a445518fbe5ed21cfc0230aa20e7c28c455180463bdc01187c319d514ce386870f1fed140e0028123824650fa234c23b20f109ce011872d0b3605e4139965f2a623204a5192b109c61384b3787ad0d9e54ca223c05308a600dc2a843f5802a3ba208cd00f22c61f4444f8119201d07ce2be81f287cb096c1b98086877f090c7f19956876f096428143ad8d02008c33f43738aa61f42171cb4d103e42b485194c2850b459c8c284472ade11a2007c039001e1d9c7c541bf8db216fc611418f8b7e4a02024c5830db221748ba402ba726222cb76400f809200ac0ac83bf001e165401590af04760564417804905c6063c3098023075a3f9c1428cfb1ff1063e01589a505c63b24007804908b2165492d810d02b223b4417807f06e63f9c7fb8f31080a643ca908ff909a206fc0c789fe86e7003c024859507590b8e00780490056056400a82e300460a74508836d851a3bba171c0150b2a20bc536857709fe403a0e3c3ef1d9100ae024802b038e386476b802324e63c3a0e3c0490056008c15585550056008c155800f009200ac01180150c26221c01c859505c6324c1b685771cce597c26f93d10e5a4c149f68e5f038e0edc31a83e507ea0664203963886db0dcc73642e3809200ac011927308c100ae1718ed305c601240078e091dae155465a805308a60db421b842d09560cd43ab9561007232d476a8b6712be00ac75b42e38092003c2ba8d4b0a323c3421b8053227e0cd4229836d0eae56bc2998f0a805700acb6182e31ed915d627f80488883045c8a380031a790eb62bb8a6c86eb110403e4131851a0eb208cc375202101267668131023200d468988ed004620bc7798edb047e01222b5c42d2ac21d6a024ce971df2119402441199df604c4417803500fe003c2ca925b02b226942ba90211a8a351c801990f204606fc2b581188aeb3bdc857823b134a3b6c0ac88ed0a0515ae1f283f50332449492f45039dce3a5c22f960282633b340988e0e876f1ebc3d9904525f20eda1e5c02306070f2c77c41318262008c181446ba0e23ee2098c1311d99108e942841686db165421b836d0bbe415c19a8ce6826304c4707436d8ea6014c2ca843731d210b42ef93c30956440a098cefb02620c0a18ac15d024e069a181c3b11df1071e26f815d3122030c2ad41319dee0c0c00787530b2a04c42118edb001e096c92281c70fa228e404441c786da3b6a098c1c707de490c3988130838f0c5476d825b038e022218acedb248a28e20e3c7c920aa1f44404825b248a071c8018f3d199e45fa181c00f0ea61654181831508470fbc173924327861cac5a598e8862b3b6c12b800f060609fc21b89ee8607491418190071e9a045c9614303a46e3b9a16ac8932dd9071e3a9859508be03ec04481450f92071c4ff4131a0423fbc801845f060504661118805031e113c0df400f8232056400740498c020a2cad3400f85aa0124011838b0092008c41e82d5023220bc048800f08463ba418a8ebe801f00d404893150262426411d810d11da11840078edf268e3b62007c5031d2a11ac221800e8a07101430086a12cda3a6a007c60105165c6c9308fbd1e46003c950446b89b2134c7a04423802a404216ac1191d9a05640248023107a046401a90990476024477c82d531d63ee216ac3151d79) (ReplayFast.packedGroup 6 0x1a141c943aba15e08ec22b857708de115c6c088590302215cb7395711b410e7e1a692bb05d615dc6c0845708de21640c091971af61a146c54393a7623a321a6c0591ac20d341c9839f07560ebc1e5857f2d5d0f2e2798d1108ae0fbcb3343af873e0d341c983cb07570eac2bb84eb010211442fc88970c7e13cc23383af1afa4b942e592b72e5258342d3937b14de29a425284ab327617a453543af88ae1a721cfc393069a0ebc1ef857708ae0e7c1f7c46f000e215c6bc96e11b150f7e1d783cb87964adc2488f671af10f2e22b83a71af90ebe1f5808109d6589c093815d22c2006c05783ab04da11441c497e32602105c31186c507410eae5b58d8a872715dc6c48457072611ba1d3c6010d390e7e23788590f9657cc6bc439386c2215a0f0c26d0e5e19cc0f083a08703422c1d54361a0b20a4cadb9356869b35846c084570aee0a4c125953685df311c166404993c20122166c5c7059908261a586ff04110b6672290af05d6269411d83611e450b3698083f284df3a7c14d8ee28447093ca2e42038dea347c080d0cb29b1012608080491c2e09bc70b804308b201641018f0b256e172c134961910b2215c42d87cb20b22454c3b922f0136455c086814503fe4d14b9b92e70d8a06cc66c831f1d3d080e49d8ec48093119c011804904060bba0b9c01b08250126024817300b2080c23380230446119c011804308b219b4b0c885910ae216c3e59059122a48bc878915702420a0c0ff87071dc1088e021845909e6119c2bb961929be216442b80cd0f964164c3b922f0136043409081451dc20fac0d28e9d0456167a101c26f009107ce1278f20809305cc0808203070e01243b3866d07ee1164021846d10ae416404d8859210e301c141816f0bfe384c2b384d3069a0554273966d2aa2254c0ff82cd291208ec16c404988ce13cc2cf81f308b211b442b905902de17fc02483812039012622c962d180e3b9476f8c8719160124269822287031164021846d10ae416404d814507d6049c0d280cd27fe139c709420388ce008c0808e1502e60404101422b82ba13acb139161267a02bc923838a84070164afb82031c0d088e22c804308da215c82c809b075e0a3c9c9800709fa03541d34203980e0a0c22c804308da215c82c809b028a088c22c846d10b206042ff84712c5a301c021885720b2026c1d78c6d18d6382c70c82650e161b64100861b0c2e08ac2dc838b1c0605449de800712ea2534aa88381040625221c5c26509d604145039626844719b4111436d84c60fe2164c20b24f505ce080817306da0b24c39838788ce008c70a4173820205cc75982c9b0e6385a0b9c10102e609be22c802f049e2c320b9ce052bee301c9f082831c0e3cac42d891504de05c40b9806503fe012470c866d09ea3422024c70b009109be79588610ff2216c48a857f09e6119c90280d3079201940ff82d1059219b411d82650b4e0edc87e99311dc9040608092bb215e099c13782ef80863b0c177961884df496c08690af04ce08ec01e954305d609bc26c85772c3246ac42c8491232e1feca6c93b10b72308475c4361ac063ec2137d3db1d1d0406137810111920db2080c26f0aee586442c885703021164021905929420404afb84d91d464734086848b0bfe16e491d822b0c3109be1b0826f1d3e119c0118e9c84df09bc1b6ceb308ce008c758426f86da010cc1a803d1e56215c42d886120b224543fc94a105063c2c137808d1dc60434069920500ca0f241e881ff059619cc787436db06a119c0118ee1023e010c795885710b6218482c89150ff2528484882831d86099c069920500ca0f241e881ff059619b4786436186c23a342ff836d31c23a3a1b6c04308b2473408682671d1a15fc03f84f308ce3cac60393e1298a216c4308283028a24543fc952701a64814003806507924f8c0ff82cb09a23a7c74d866d15a2438a1b0c4592c5a60d41b0826706d90d86c1a836106db4f6c75c436181260434c1a8613007a01fc27984670aee514c7718ea710ae216c43080d300864d8482c89150ff2062c0328edf29420f240ff914b26460a0c1b282cb0cda19342d3820109f10d7e26c8601111a0914404844310410cf622b97688663097c925430389a663c2177d3d521210a6e126960282b30564b5e427380665fd43e8880925ed095ebb7885682b30a0ca104131849e242a012c13509be23dc2c7915d2b25003e01289a5001e0eb40ac82ef02621cc42cd964912da0c0c12b802304e60a6c72d832f8642394a14dd819002a39a47108e4505360a340a9820719564eea12bc131001e0eb401289a50cfa0cf4197413185de056401289a508363f340078025134a05641778257075a106c0bc867d026262b212bc2ef02b200944d2800f02f20cc402984371f9a62b433e8257085a1274704835f09fe39ea1afc4591c26159ca3e885710a659040a984ff1c510cc601289a505de106c0ac42ef82b2009400783ad066219f4177835f2cbe0c0c1c5435f801e0bbc198867d02b23f342aa433182b2003c1d6802502f2008c198833d05de0d7c09882571da60d84798845909810d862da8ed086bf0bbc2aa8158867b0fbc0bc81350e625274640896d0896138c24b859b2c9244e41b042ef8776056212bc43700a610b44bc803904ae0bba198c025134a003c1d68023065e62b41988159002a)))) (q (q (ReplayFast.packedGroup 6 0x216c0c0891502a2084470596f91c310846915803f09be163c8ae866d0dd60fdca0587530e3e5b6c25293c3248e4be4108958284af5f943714215a0ca22320f0c0151cd505ee1368739026a3dea062c979318612ba02bc04900ae05ec062805903e6278410a8f0b03c2137c2c7915d0349085601782152a4e57dc7b5421580860854017965f039a5d7a10ac4151fb507ce4f08f0083c300bca938eb2836b0574b4f41a58b1e00fc13492b70b962c7c19293ed251e0b1c1078215034e22240d5405780ae106c0d2801516d63bba0d2c41b034a00542339015202e487c47d8fbc834b106c00a802f08b2119c2b681a52036487cadf8fc0834b116412b846e80af012402c805702f704c4062417184764e72062c9e11c2d026e36a843080af015c062809b1c2a052629280fd805e5fac9ff40c58136031470a846709fa32f433c83ef08b200bc9df823b09cd03164f090368137026c22c846701fa05c408687d3025e09b40a481f3007e4ce491585cb251e4c04b9480c48293158c0a48b8f07da19ccc07844b218905c639c826d13e216940bd40fd8e7209b422c813531ca03f4017817b0ac611bc42c885710b61f2c82c891522d6069499c922b0b9643ac0b841a5aa720a4ca72417b89863162083d643068e126424b82f7060a4dbc91e40fd826a1ce407e8442818b031463940fd8ac614ac61e85268137026c136845908ce11b442c88570f964164917810d01fa16847cb83770ce63c6c53981071dfa1d246508f9a820f40d4b0a8f9c81fb09b423383eb020e078483b80fc820f4ac478d872f073903f61f581e10915026e4f08e7c80af015c04d80b19dc200bc22c810681373a1c1db80b080af015c07e81a5013600bc22c846704ea06d42b1872d0ce605ec9638b0327da610213ac02f08b2599c79d81ed93c23aca0d2c09b005e116423381a5036a158c396867302f62c0cc1d994c834b1394040802f08b2119c237885910b61f2c48a916b04764f4c99c922b0b9660fc87585a502e2641c536409b805e1164233809b036a0fdc339817b2fe24b1c9f6872d2765026e017966708de043442c885710b61f2c82c891522d608ec9e9933924564adc2e590eb0086026c918946b02e2051406681ff0a3609d40d241b5820e299a07ec05701fa116423688590f96438491741718c76114c98040fd88b2119c22390770ce600bc23693bf10b208ec3e5922f021a0bc495b85cb01ae07b405794ec80af0e4c1fc805701fa0524c2181b481fb119c0b2846b04d24adc2e5813901b660fc2d2960d138a29bc4d4898d0db205c471f4057888606d4233803f04d24adc2e5844900ae299c29593ed163e18ec94782c721a203f20dac56d1dbe3a0c0da8e4a818b329464e80c519510fe61fc84430ada5ada1fcc39309ca04a498284430ac6503c1fc852b993a15cc65443f989ca0204c4e439387f2416442b839308e514962b685851f3d13f622c846d10ae416427cce9d29723c12273c46f10ae4164017804329424e74aa843b7a0b2215c1db84728987149c2958c3d080e311a245c45908ce167c0218c1d29bd11ae239885710b6416448a84551182392a22ac9b7101511263398638888f00bcb43966708de1fb408688570476416417892b709de633c95b85cb005e010caa8809b03fe05149a292e70d8a0c7a178c24b05e1110e239885720b2010ca5082931c2d0fe60588e7c87df15b478243b78ada3a021c9c56d21650bc6afb8fb283e711cc42d891502a3010c8488e06809301240a88d7e8347491c178415581a63a920a8c04902aa05441c981a308ce008c1db90af047611640f982710b110ede7bc88c91e69068e1c9815122f23b2401e808f021a42bc11d8467004601fc2798ed30e26068c8a5827b06ca3a9406d80d31329068e38984f308ce068c142439382a211641c9846d0b122164a9d8181160e3b221c9c46700463b4a0f9c4f308ce3b249258d550725055602483ca82a30544704845928123a920a8c155076e0544233802302620fba0a8c16f1c3a116402184d90aee586442c885720b2027404d815108b2119c0118e5903e64e2a1dbc155076d0fbeafd8f34876f0edca3d88590f9661dc74841f3800e0fba0aac4670796008c0aa8e0907f200bc2338023248a3b5c0f98ed287f304c47fd415588ce008c0aa83af1da50556269856708aa119c011816f1cb2010ca3e885910ae416404e880b02aa17fc9c584e707df23a44788c8318fe119c1d687a70ece237ca4495508797278476a43b793c2396a115c8fb1d6d0126024822b073d0eae20284d90bf611243f392eb113221042eb93d92606190c004849d0e8e2e321cfc0151b050dd6149921c84570124115434d8f961f94b68940283df368426c84f31ae63b846d081ef0c02092c1a08443312508ae1a6822b073e0eac22c8d8d06ea15dc237885903022c1c6c0439f9b1a0dd401e89a5215e08ec047810d076e36021bac4670046362a115c34d073e08ac6b08d8b08b2093cb0d8d7a845701641a68375073e358422c8d8b079608aca2c83df81d635e2115c22b1afa00cc1308ca68797362c6c483afa8fa21643e585c286eb0e7c1d74121824244741318374875f360422c83af0242116429c43afac5a35ca1cfc467004636321a6c34d073e26941d5d1791af623246bc439f869a4aec1cf83aa872711bc42c91970302) (q (ReplayFast.packedGroup 6 0x4ce491585cb07760fbc61a8d71195e15b46b4968108e50fbe1bf804885d3221c1ef823d07720124233802305d235d46e388131bf10ba61ef823d08ce012415284f300460a3414e83ef142227a431782790c6228341a98a15044219fc4e887670d0622e440e85ef14264be43d18a0105d228121dcc46700920a9401184df053a0ee495b83bb051a235c50884510cfe4fb42c6915c8773119c0118049086601241f7846700460a9414e84df051a235c50889e90c4a114211ec3b901220f7c1dc84670046012401e9625047a10c46f9423d8092110c6e380b508b208f414496ca88870124221838730e1110e11e96ab28450ee61ef844308ce008c02483bb08ae0ee41bf8d6e8773119c0118049054a0eec22b829d0b96508c42f8577113e0a34b4d8a111416174433f87a107710eee02483bb1ae9110e1ef846700460124152844508ce008c22144459ade3704c89961d1be5110e024857708e60fbcb5584339aea371c05a8c4c88630a946e09913082b06bc11e879087f3273c2f589f687df09046b043df946601221e5c049054a024411089d08773283450985e9141d0edeb648472873f034c7594393ab2e505a1c3d6811b750dde2e8864886eb00545ca8eba8267005423380231ddd048e03f84df08a2182444b81330b1e4c149bd915d02450d1e49293aa846f008c1368d0280130d040a396bf0fae4f7c0058009304608da15fc4df062e1634a05917f0cda1d4c25584a502c65bd415f42cf87920b3a178c2a3061e037c85f42bf87721eba0e3c1c7248509d61e481a0842b416422a42119f620bc47914131826623dca17858f09be01fc8ae88bd0262450a079c7530dd6502c394871f094a1a948c580f2836b5ecc9274057841e652a024c057009235fa098c07f284e1834099942f0b1e23dc37e88bd094a502a091c4a50df9012602b81230092119c1e580231da604c4acc8459079601640da846d10ae41647688cb7297214d474841b59d9201fca1385f908b211b442c8857030241648f1814522fe0934b23413188ce0f2c01189068093015c0248ece8247015c091846700463b4c0988e088247015c1e540b1826a58d202bc05701620e7a07ec0151bbd03d610a94b68163015c024846700b202c46c380fd0046362c85e803d2bbe048c8e681b504ce565c0868d811af203d48c341b580fe31146d58b0108b217fc12694d9088a11b2091c1230b0a1164a888d7c81fb02c402480571b0e220cc228123007a577c6c68d7d1b0216142df80fc824742f46bd40f5828e47b442c40b180ae012402c80b11b0e048c6b080f52456119c0118d8b187635ec8c381b510b2020427295ad015e46520dac45928f60f7c42c41239b0e35840b78467004606d422c8d8b1b1211b42b685ff049e130442c86e7194601f40c0908705220014091861a836b03d422c846700464d4c13a8209036a5a2c34a8d8a81eb119c0118d8b2ce635f2058c05900ae01246c380b101ea35846c58d8d187635ec1498585230e386c3738d7d049648ac2e59339195e360207acd8d01ea35820a4c60106e903d622c8d8b0c020a4ca3d885f0dce227c11d824b0c8e11246c08d8f2cbe1d246c440b180ae03d46b0405780ae02c40a4846700461464441801527b63aea0a4c0b100ae01240a4415badb202720a4c03d0292056c108937f217a119c0118ec3239a043423380232fd63ac474e84590b0a07ca108c03d217a119c011937f00625fac22c93fb2d4a3ac20a4c03d04224f6c9bf8059029107e6b0496f308a1052601e95df217a01fc22c804303f247340a4846d10b2215c0c0905927be32b474985ff049a2c04c424149a39a48ac22c90bd00fe3a34236885720b2478c0a48145284e137c8b095831602129415f85610042195c21941f980861164236885720b207e49ef8e8e85e304440a393df05c347b43eb4211a15e099c9ed8ebe83f34f6c75140b180ae012405841f3828e4cd49b141ed80623b0a0a8c0311d7d0526a5c8eae81fb097c4b740b1807a07cc05880fd04ce565c4f08459230e215c34b8e9e81fb2784a9380311d8902c601e917303d9015e024805702a202c42338015004604c477640b180b202c40fc813108ce008c01795270422092c770814908ce008c07e80db2fd6160c4668ba51f450846bf5885483f300bc23380230262549c7cc40b180b207e409880b104221164017846700460b841258ee11e0a51fc42b885b20b224548f1946b19aa13e40a281ff093d0b8622c802f07de1fb2108c46700465ff40218459005e4b7c3f6820b0ada3f5a058c467004608440588275a456137c2c7915d026a58d447b8497235e1c94ac9918b248e009c92642118b1e119c011802f08b25d7cab483eb1f6907e6233802302623bfa0adc46700463bfa0a8c04900ae106c708815b02a2010c70994c51c09054606d845908da215c42d9059122a478c0a88e05028a00fc8bf8e1918ca0b820adc0591c22056c108845908da215c42d9059122a0544132901d01021394228860f0c1a07e4a23814523c507e60108029015e114c0fc415b84221164236885710b6416448a81512456407404084e5025209d40ad9351004202bc229919484eb1394040969f288e082405783112329084626f858f22ba084409a88f72c6a1cdc24b91af004a462c00f80270bb616dc203842e84230e1c22c846d10b2) (ReplayFast.packedGroup 6 0x216c24e80cd0302218c26484cd09221b5c36c952f1cfe16e433683ed0c2e1c140c64245809206dcc238399001a00e40f0821704ca1ac410f8201052e0a540f88c6d2e9d07860f081b7308e11642bb95111c0d07860db984702f638420dbc1b71106003423380231c2a06dc4418e0b009205ec17b81b7042e220c67b82e90092398471b8115230e17fc126843700a610b4c74885910b61274066818110c6186406884c8836f0bdc0bd81e1009242bc233800d00464c3428c8049215e4c341229413050a06dc75c42858e260124857823b262a0434142424580de116400a975d1f750786233800d00460a0417b817b00920aa473d8ee11c76393408f81e1048a10dc0a18ae8855301240bd82f708ce003401182f900de045415480151c8a116419842a99c860aa472f42f788ce0034011804905ee0d8692e82f9a27e176cc4142f7802a119c00680231dda005417b817b08b2220c7748b0b05b10bde0bd8467001a008c00a8e671cd633dc72f428b842e19b492283f70b2a493c8fc83e3052a415cbc842398cda0fdc3a98595209905ee024817b24ba00540bd88831c19087e33684f482f7119c0068023009262b4233800d004605ec03780151d763bb42c281b788b254420bdc015051500361e5800c826758ccc7485c502ad00362308015001903c676880f11d21041ea5f93ed0c750296136873907d604d41d080a5060a1a1c17b40a584da1ce41f594a3026a0e84083817b0932087a039d2fd05f21264a5f400d80e60f2c052800d012208e4706400d801a01cc1e580a50266119c024800f00de16145bf847310b2421c0db96ab1f4904ce3098887009200e4c4f83612456172c99c8caf026634821b0c0490072627c11b823988ae0dfc76542379c8a0eec72940a5809201cc1e5800d014a33041a440a580e600341e580a4843b00cc75d40a5843a08e4233873904da0d84037813507d65a4c05290d72b9a0c0411b43618b0a0124a278e0d1c363aea11cc361043b0124a27821d0f96421c11c804686c30124a5f944f0c26221c39c826d0c764fb46498d3b1a19055e21b93651f020c042f1913e80e70f2c28c81570796119c024800f00de01cc765415787963bb45b583cb02ae01bc006828b809220bc706421f87d604d4b4988f717de601c17b415787963bb41e5815711062dac706415782ae42bc11d887b0b7e3aea0abd18707be2162039c58508e6217c44f845705165a6c12195130bd60eda006c3cb07ea10540398157001a0f2cc3880150092119c00792f52576087a11cced91a0e3aea10fc859210e087c02382930dcd011e1f78e5e801b0054039815707f2508c1a9816f10ae416442c90870f96115c300829306c244dc04e800b0002003402382392be60e021fcc4670092003c95d83cb1c1901ce0ab83cb00e601bc22b801527ba0fe476c96811d9506de0db8b7f24a50fe60378457002a4f7442b905907f2106c5c5800121063b2a1fcc06f002a232402488b51d290fbe8e18e44876712543db4073879601bc0ab8049289e115c039841a867b0cf47a14157879611841e581570a310cf61af8fbe82af115c00a83cb067a01bc0248467001e055c04190af11060b6411d87eb24a5055e2bb83cb067a01bc0248467001e00e4a94885910be215c44f83ef047610c41ef8157002a09341fc41578092085c82c85fb08ae119c3589653050619e490b94a1290a1d9c006804728ca0eccb36815709ae2312218d52910ae416442c87cb002a119c26c96e128ca001c47888e925a257cc33c85951cd10fbea94885903020054024896f2dca1c4c1ef83ef07f32dac72f43ef842e0994c2583f887bf421c22b801507be2dac722433d87de15fc1e58015067a3fb43a5901a867b00541e58eed07de0f2c19e857f2a5221640c091970d0a005421984430b6610c2221c74b1d9110ce2bf952910b2421c00a844324a608ec219809288871d2c7d2443396fe04ac218c74b170d0cf61e58b6b06790fbe1f78415879611821c3d5a1070e22a21f7c3cb07de115c2bf846f10b2421c00a90af04d608ec44184151f7e470c770441588ae15fc23788590302465c00a868512de16fc7d843ef8796115c2bf846f10ae41641f7833d9192115c2bf846f10ae416442f889f10b2421c0c080151922323473585fb067a0a4c89b84712e4a52840a685d300160034a328239211613521f7cb8b000250521efc293074e5af473543cb85560122039d3dd1716215c000905900e50e1e00292a8827f10dc858813f2cad0dd6029843724cd0dce21b8053085a129404d80392a5e038c43b42e98aee161471b42ada0b2120205ac2890a6e41b2024c04909fe02d20ddc0e3093618440dd423d8fbe4eaa091c23b055a024c086920481fb0dcc8c040b5816a048c07e801505d2024411e42e9824602d46de8049016a048c1038467004610546f0423d88ce008c09180b51bc25a14024837f1ad5048e00a80b502463bb2099c45706fe324a091c0b50266048c04882e8824701241ba80b587be362c1ef8887047a0ba4233802300920a94048829d024602d414483ca82470244091803d009258941f78dc3070e51fa1f7c049051a119c0118049054a0a7410383ca824700f403f84670046137c091845121324dfc314831712cd0eee1038414877318944f442e9847a119c01183df110e01241dc845905d2))) (q (ReplayFast.packedGroup 6 0x3884b9e80468c770c847224639864235aa31bc90503962b5a30ac61502de358406984352655189e33b962e8c2b1854a4a86250c4e034c018805f2fae1efc41f905a8c4f52546b58d71094218140a785710cee165c58d935d18111896b868e448c2b1854311c43529fd0f061e093ac8c0b35cc6bb92390b7e1b6430246159c1a1854a4a976d0f7e2db48488d728c2b3914c878e4c85ef0bdc30a400b840e0954005800113a5185670483bb1c0d002e103828d04aa002a309c58b1a35181642387bb24290bde30282f705d1181631f82ab1c190bde17b85fd8876587a17bc5d7083218fcc4a82f70942643c74045e9a4b2034c90045d3a42a506cab945c98b1647cc45e8d1a8b87595c28e925a8b7b0a4c84091c28ab72e5421943818702156a19dce57172a392a14fc5992ef20a7c9a181a6801b003419d4327801a0c9a2ddc00d147108b6006822c8a8300342a045b7801a56322dac00d237d16c60068d3e8b5700346a045a9801a34c22d2c00d21b9167e006902a8b2b003462b4589801a3b6a2c2c00d1ce9160e0068e728aff0034662457d801a35b22bbc00d1c6915d60068cfe8ae700346f4456d801a3f222b5c00d200d159e006902c8aab00347c94553801a3bda2a7c00d1fe5152e0068d288a7300347384537801a408229ac00d204914ce006901e8a5700347c84525801a379a28cc00d198d140e0068ef489ff003477c44fd801a3bea27cc00d199113de0068cc289eb003481344e7801a37aa26ac00d1fe113260068f72898700347ca44c1801a3a5a25dc00d1e9912ae0068f4e893f00347924495801a3d2a246c00d1e91122e0068f50890300346cd4473801a3cf2238c00d1e5d11be006900888db0034802446b801a3b9a233c00d1bb111860068fb888bb00348014459801a3f9222bc00d1a6d11560068de488a700346d74449801a3732223c00d1f4d11160068dbe888700347b14441801a3f12219c00d1d79109e0068fca872717ec2328293049a0d04bde809c852b0a541c98e110c7e0f7c2138ee9086342147674427a576106e774990f1dfd0a5eb18843b2aae292a14ac393052e0a5220ac75d084d0a5614a83991c090fbe03f84b5007a53c421a8bf70d821b54ab08497019212bc2c594271242188452885ad02f219ecacc92470dfa1d4438f812d2b220f6468a86e30f590a561f78e05052a0fe675483f5a10a3a9214ac03d11064ddc857823b1d520a5475843ef9c0a4c54a7b83e799c214741f34157aab658ccb1b85ab02ae63a214bd0bd07260a5c1f783ed086a35847048b27172a381c97293f687df0e4c14b963b07db460c70643e799c2625421d95ef148e291425e84bb131656c452742978726633414b4227aaae089cc2d848c852f0a5c70643e38f7e0a4c45542978b32423414b439386e20f8c17c41db80a600d403f9633086e04cc2e281d703b6300c1c9978087c742f4174421f801a3612005c9d30562002c10f880e87bf53e40bc83a087976264acd43b780fe00d4029843911da15aa1d7c67723650e8625a94f1007a2fdc1c8d8cf07210e6601e993324b50e0614f855886ff4c54670843b0a3a4bca1b9c28d246638521b8c00d1de50cc60068ecc85f3003475542f799c210ecb1895ef17c50ba60068e0e857710ec25c42958bf60a52154d0c1169d0a5ec878e14852b18fc2eb8295283a272c91a429588ba247c6d3415f8b16137cac8855902be45048c880b121da4d3a078c0f11d950a4633993e8850b0a3476b42459d9214cc76b421f8ff60dc20b6c29702da0aea10ed1d7276a20320f8c265042e0c0417f83e71a050786187874c836f163c9f8419384be640a037c00f1d490126a1391af0bf246e4a5f400d809201bc0064015a27e176c0298437085a01fc858965705b607d48a590cf1136064a006c467001a0054024806f88ce01bc0078396802b13fc00a806f1d9501f6132807c801b0034011851880df0124006846700460d840068467004601bc28c418d8cda0fac37582e7031a1cac5a5411586e60dd2037c049001a119c0db806e8137051cb9d407d80a610dc21680bf227e176c04d922b2bf203745ef80272b3d01be03781e104ca012410b81f1022a005422c947b10b206042ff824f0c3201f42dc92e72b5a60220f8c01500de01241cc800d03c200e410b86b1043e0a5c14a82e303e23304ba741e1822a119c0068023002a5f3c22c821d277d07060a3844080df0124037800d08ce06de011812082c3014c21b842d017e44fc2ed809b089a3dbc91595f901ba0b6c5ef90cf05fe20dc30787590412157428d87028243014c21b9067315901be0b084f3022a020c024846707320034011803908b206dc090824f075e586c76f806f05160b8c3a08ee50db21c2c5434121824204520dbc4f30106119c011824f050227e43368741317e27f20b0c11502c201bcb22801529a23b620b0c11508b205bc23688590f960604843824f2e5e2ac40b0829101d6140c03e4115801a119c01181b7308e045470a418d84720fac37585950dd905ee421841e822b1164233800d02f601240db9847048a0ba40f0818d08de216c431885900a610dc216821731d2033424e8115050a132424881c109ed0a164ae950512c106360db98470835045602481e1042e00340db984702f6091417484671c6e04548c3843700a610b4c7485ff10b2) (q (ReplayFast.packedGroup 6 0x11c164854b0cea381ca7c964d1c26134c2b38e0d1c321d7c6b045678aca134c2ce83f71c1a358494b8e232521152e08382c9014a0a9402c86752c96593431f843b2c62338401c975b038616e485184ef01c657bc920875d07c2142c36c8c2d0ba60724734450b9cde4c2474242c9814a0b2408344c989a61d7a1e0d44507821572164c0471c0e542c31f84c929f210d4a7886772aee227432485d130b6142c1648e8117fe3a22164c5bf059222140c0955f1c31142e6bb8bff1ae11326706949508ca13246b986050bf619dc91091e91ae11326a0e8e14888f44145d04107820e0be202fc50b00bd041e083800f088d041e152805905d210cc08388fb09f2087c45381b708d5105636c85f0820f041c21943fba10a377a19dcdb9055b42146de425d805e4fea123d1630fa21f2444f905908ca22dc15693890e8e0cec6c4422b8e9218da07ac59908fd029607a80a509e60a54123802f162e08aa123cd7d20e235fa109cdb907ca37120bbc293129d03d605280f502ee13cc14a8213048e23ec6bd42478cea2fca0e8c63f1b1207446c7421391f6087a0e8c7490ade07420bbc0a501ea13cc14a817716ce3ac20bbc10702ee5dec5b398cd1dd905de0838d8b319a09842df8a231b05041e5b3855281eb3a8c07a98cd086503d61908eba814b029407a810709e60a5401984650c7e05dcb1881570b72084c146820704820fea109cf71036f55cc420908725ed05de31f84c9210a0aac1b14107a2e2003a07ac4151d4658ec00740a58a9603d410982a500b213cc14a863f02ee1ce4b21826d014a17f42ba81070556091caab840716ea0d8a0bbc4f3052a0a9402c8177315a18fc0db843b2c623384c4a85b92aae57bc33f826114564d6a0dbc5550ce60d8a0bbd8ad0072139431f8105190205dc632867907d606dc31f84e5020a1d8c12e82610cb5097607c8566842703d42a584f3052a19a4279829504ba18fc17c803909ca020421d963119c2055cc4a86752aae11fc2cb960d0a3a2d0c10d8213321a34bc05c927f2f75097631f82ab22e2162412e8465123e11aa334c669315a3a9c7588ea904ba28ea33fcf8926123e7a07ac54b09e60a5407a82a500b219fc05285fd05f119fec5686691d523ac4339c04b04c22972334d8ad22e2198214cceed05323c120a4d35b15da222c7758ef110ce0522330c66104c2154a07ac54b09e60a5407a82f90c7e10ecb188ce102ae6254aab95ef0ccb3aa49848eae81eb45c42c4863f055616ec33280f508e5199612e8033259655ca330c5530cb728ec235454b8a963a8a0bbc039087605dc34992408a9745c4219452184c6022a24ac29501de011a064c0c9095d11660188043040a4ba21f3c0d3043d0dfe0698d7c85bb051c4df421d88ca02d2108c14f092903be0048210809f42142354009809e05bc31f8009054a0a3416e83ef051a566484285e9189e3754077821d1bbd0b76048829d0cfa2842004c16f0c7e002444183ef1106170a0edcdcb321e374a004c04f02de18fc004844901a60a7414980db1305002602791cd025a0434acc858908ca01fc0b78077284e137c18b84c10bf203bc004824d0aa501de10f93610a05013e31f816f03b6013c16e908500ed0b760ed83e680ef0a34acc858908ae03bc10e856a809f56644418ec90c7e05bc0ed803b00fe0dfc98a95492a7e10ec670963103be14840eb81cf00ee01ec02780b9184e0bfc16e437f8a961164077990f0a9d0846108816f0c7e0dfc22383ef082a0eec2e1c3211d95111e110863f045a0a7414989d0882b3adc8428eba86ff241c1bf841502de18fc2238053086e4514b19444787760c8422c4415882a0dfc2194415b15a10541f3c3e726291056223908508c1084695d84150cb6512c0b780db007a0e64857937f047608443308ee10b86034c9488eec8b8711942e18da08cc3197c069820b13220b0c4bf465f96da360a108cec308ca1974021990f04211976c878dbc8cb700f4aef85890866154c12fc25f24a6201c3fe85bf1842087a2e1c6010011105601a909904764dfcaef863f0cb601ce01a909926fe577c98a989508763384b1880730b861484864847f069e19dc16290a30829196e31f8589027e1194300865b001211ca32dc2932466061c0a384ba830f061cab94657807e53c421a8bf7094a63d48fb4047808e3842326c6d90ba5192621798c1002e2fda04ec2932102249a023c29505d2027402346479ae218fc4dc8201244e35da267c587099d0cee0a29590813b0cec04e863f0c4710d48fb803f29e22fdc2e28483095e0c4c2f18c0a8677188c04ec33b05265254232809d0fb2210cab98e0c8807250c4a284bd11f90fb62cb980a86770cec01b816f0c7e0fb4bfc955b08060a743238429010205a48ad828d122e18560a786148c8f10e4a7f43ed87da0ceeb2782f786423832023c2e9052a0bdc02386470c92034c110864d0062195cbeb833a8caf08842c596210ce22e5427d8ed70b0e2772326c63f1c820834146829d13a119266b383bb1ac9191e023816f1ac2034c321c0db0c7b09f435789808c7739148428e408c2b051c71340479ac2185402386750c4a381c01880d32fae384a312c43512410f8e1f193188013044400440479ac2034c023862500625f5c9488e68808f034c232858b0c7600c498c93fb0f821efc0a390872eda) (ReplayFast.packedGroup 6 0x59348f495770cee10d40d4840708364d3c0af80b10de248320d4d577086a47a433b964d0b2600fc31f94ab083648ac0af84df03920a7c09a81a903cf079c95e81ea83530b0c16282b903d24a7c17a81a905fe155c5a08293080507260d980272456057c24b84df0da2615422840518c7e0f2cc4c843b2c626084bad906700a201042dc821700f60a641278148834b028423281a5001e072414985a9115907261d88448836f003c10f41a586420a9402c80a1000e07240db81a509e64adc2e5846509de087c01782930c024aac45687d70fba092c3e5889f0b1257ccb9484c109fa0e2c90e8502834b087c02181a504d2172c2818371307e0a4c300956309f906961b884f90349072619080a1000e154c0db85fb08ca087c2db802f2eb106de92e846a8143001c17480a1008e13cc31f9183036e188c70641b78c7e195c70640a1808e13cc232863f036e172cc10826925ca4adcb268675086a124406b8d0b28225254382860b211a158c2ce864725260facb3b974d1e6e07fc107828303c20a8c08283c301be15d40d084d3021a141c4359059107e0284ab98368836f011c31f82b304ae0fac13281b700b613cc31f859323d255dc18a8677086a08041648e6b03923a22164ce0d2be2136470142578c7e095c159c62305ed095e279803f0c7e164c8f495770cee10d43a081c304ae3b847358e890bae1c3c2bc8c1284af18fc1288465321e397c14d8e2084a3057427583c0836f13cc31f825704ca0acc31181b7007e18fc31181c307d6099416f843b2c62338410b906703e21ac4a9a975b0b9a428c27780e32bde486432a83bd0a161cec1ce80ad04a10ace279863f0b2662648f495770cee10d46bb82011ad607262bc86d90bae072212bc4f3007e18fc12b8623056606de6b88d73036e35aa159c63f087658c46708291a0ce17342e2801f0375095e279863f0b2662648f495771ae635a433b84350e2635dc3a08d6b038615e42eb8c12813b119404e4007800e119412b83a71d45095e0038e04842710d4a7c992b08f102f67c2864d1f390296ab98fe8801719c48f44007814a041c05e800b000e0ec41094227a0a20cea109c0a5020e02f4005800704e63ada009c6712ea9001e1098047044e08840038b950442001c31f84fb1cae134c2b280130b3a3b5c3af87491ca610d4a78889d1691004e59e84352ef6394a003c63f1ae2359c2698565051a081c0038d73002616746bb87490a7e35ac21a94f10c9212741bb40139ae218fc5ab8b250ce257746bb874916b9001e103846504aa16fc9cb80070025089e31f83cb087658c467095572bde089c146863f079610ecb18955719c257bc023950b04ae1674285960d0b821b042b38621318e00e4071849b0eba1214228801f12aa067c03a425788fe19c4353829d1415089e7299469260d084e7208e4b0426359492c87d9108657f472284350442436a109c63f079610ecb188ce12bde391431f95573035002e0839899017a089c00582733132084c0178b171d6d084e1d88db8838b36e4109833b1b8a00b421a83b48017626411085930016095c0e28b9531320884005859304ae071427d977b1ca610d4a758b3d0af23b5a0e2d8990b26359c1468207210a35ac21a94eb08ee35dc2bc86d916b224b459295e11206225c3c681c484af08847208d65041a18ec21a94eb167a15e4728400b9c0e002c5ca98991c0e002c02182210b26119427d8e59283a17ec2df8e53086a2cf449590910f820604159400bb132359c0058d72844f0294023822711f641c46e742279f5241446e040fdb22603f4019822704ae094cac2425796ce3fda113cdcf07ca37c207ecfd11f5203f46e041bf8e1606fc2df95e1184902f61648107014a02f20e8cddf1bc6111c6ee419584ae1ec41e287b281f323bc0e580f9221a06520dbc4d32be1061ec5e9018817b0a9402c81b7017a089c33a94f905a623ec33a964d29f2061c6c181d11b1e36242b1874909a614fa0c3c6752c9a0b4c019863f0b3a0fdc15482d105220a0c11d81871b050b4e75d9573108221243e587df2ee208ec6be8465005e5f2483d42278c7e089ca7c84350cee55dc324985b05a62d9c52786d91e190b4eaa98ec6844f089c8f482d3082a3b1c76185e18db21c2c54095e115050b4e31f859d07ee0aa416882d3050608ec2f08033030e3bb42fd85bf278a360a0c3d573030e21040a287cb2e8d178676192331d75089e33b84150bc23aec31f85d7044e292a2f0c4750bc1105620a8b671dd91056ab985d71082211c42481810f761f1c4608d8f082a5e1c6c545e18c7e603476386d90af20724c2d8a6a839330442f085e70d3e633c18997453276213a05ec2a500b218fca8583cb313210ec67080390cea5d6cad484ef01c657bc92083e10c7e1d7405e85f103923bc22f8c4a117c902f631f875d017a3c220dbcebf11f617c42fa867529f23afc0db8dda8beb18fc2fa94f9086a53c433b9577113a1924c2d8605149e2d9c36c90388c0b3f3cab28fd48beb3afc2fa8b672ef6403a2facddb0ce637c22f8c63f2a160f2cc4c843b19c200e433a975b2b52070c27780e32bde49043ae83e10be217d40e4c1c9185917d698490128be302f481a453f88ca55cc250853e8aeb39a4742905b0bae1b642fa4567b17a142a2a5c6d90a95111e223955e8a9742a4aaf42c9820e))))) (q (q (q (ReplayFast.packedGroup 6 0x6ae14881410356076cabb82b9215e10d411d8b27053d0ae60b7829101060a54abb814105462694857843504762c9c14dc28d053648cc6ea429badd2222c41f829b09b255cc6cc429bae02360a14cc141043d076e0ed89a50521076e148858902de020c14a82eb0aa6119414d84c083570a440d581db0b2647a44d2816f01060a54279863f053242e4441823b1d920f7c15c429982de020c14a82991d9213cc31f83df215e08ec15cced3056717ec389861b111620fcab98eca85330ebc14c42a38b26057427581252a7a61fa14cc16f01060a5427987410c7e0f7c85782b903a23b8478685790e1e0a4c5cf41d182de020c14a82990b7e082c2a581d0853305bc041829508ca0c8416c41db852226940b7829101060a5427984650c7e16240ed88830a9e19f43898293053a0a6c5d5847104ba057409294370dfe4c8a0edc58903b6154a12fc5bf0062082c0ee41db8282097c21941ab82de0a44041829509e60504232829903b626940d541db8c7e220c32b81da83570a44232814102de020c14a829923d213cc31f886907be42bc92d83af276e06ac14fc3211bbd06ae14883af23d2164c0b78083052a13cc0a084650c7e42bc17583df0572197426e85bf0e1615e40d590a3181d0a6622490af05d6269413384810b120d7c222429182de00420a0c141054a6264007414182de004414880910532164ca21888302810a66441800e852362640b7801102de020c14a800f289e00d4aa185890c7e0aac47690af04761194148856d06be12ea148c4650bf61c4c30d888b107e55cc16c835f08e50a162c086da840701fc101425d807e0d9212bd7eb1b15094601b82e28467116c9cf420f886a192200ac9bb0029080615283be83f7112cc6841efa4c6008a022c045004501360d6804c83d72c8c01141e7a112008a0f0d9150045072ec3e80228367418401141ad8cce008a0d2c49917bd067e22d92208143121c19b405786e639aa008c007014206940088056832b3cd4af98ff680af18fc02b8623033e60840ca85c2833f18fc311829d033e065c2e1419f8c7e188c21d8a1f0281065e31f8623032b42148288d8280af18fc02b84f30cae0ec42e141419da6643c76540578c7e015c073814125ca10d414e81ad313229fc95b92e50b96164c01f863f2456137c99c965f22ba4c04228802703ce065431888d706720a120cac6350e420e0438c93e482bf0c846e5414181ce18fc2c9867b08ee10d4c4c829d028200bc58b863f0cf63b5c36c8293175105060ed8119a10a360a02bd8990b26015c2e592e5256e29fc3388435035a137cabc92c680af626401f805705fa1a3c0bc80b30dc609fc1e38ccc80af55dc02b863f053a164c21a811909be25b47f1827f028252ac9a796350b721714382871f021a1844c3784510fa21f2449988932eda0a3430f8fea8283137c8ae896d245600fc203814080af55dcc4c8593007e10d40ca80572456137c4b685b922ba09fca558141892e079c01381b308a21a9437c89c316610466017863f01f210c408c40f988623f9a065ca79131e29a202bc05714ea0fea02bd46d1ba6372c1278aec802306940508007054a016400840518dea1cea008c05109e600fc232863f0282188c0f483af0196172c13492b70cea035c68580570922038c38294ed252617e4846848707d65d341ed8f370ac607fc0f082a301be0f0cb1481a1021a4d34286968910d64fe482a8405002237748a88d98819718fc0288141075e039c0f4803f09e6188c0e180cb23ee10442dc849101c657bc3ae815f0395039eb0690a32955032e02881410c7e188c1d781d109e6032c20380e708ea03e2073c57914ae29bc25b84c514c22a2c4c640cb80a2050431f862303d20ebc0e8803f09e6070ca5580e309de57bc3ae80e700ae07aca5a8475185a0fac1f083f1032e067cae181e7063250cc01480ca83d715e431f81c914d629cc3208a1681cf18fc27980e30eba074413280e70e8211d46168197033a570c160993f065226b2073c4f304ca1d040e8857901cd07a6279863f087658c46709821052106a60a98ea0828313cc232863f0b266264b2691e92aee195c33b8251028208040f485b9080e06a40e8857914ae29bc2628176835311940d486d90ba6360a0f4c03f0c7e015c0e481d10af20a4c50541d19e1a643c77841ab8db20a4c5ce414189e6119413282c521fa050487081a703560514066825d03522bec0f7415f88ca057a0e5d60703a106a66ff8de3075636920cacddb321e37c20afca4b149e291452984bf0c82253a028c0510c7e057c31181a90b96106c2e585cd0c7e188c01f8599032a31940f481cb03d60fac0fd884f03322bc45f941fb895a1224876852283d707ec12781ea83f7119414988ad041d07ae1ac8f0c83d3101c7a241e58096010c6c141cba22a1d7437d8522832b0fdc33b81952f1a075c16841c9afca0bc20d4c63f0c4601440d681a903d106b61908ee8835318fc31194ab0b3248ac24b81c917e6166401381ad2bde119431f86770cea58340e588bd2c9206a40f581e5057a0b1c0fd8293041e253c25e8a08841f362cc878d8283d7119411d82930c0208cc40490870fba226495586450bae360a0f4d4ab007e166491584970392079c5f982c3058a07a494f9751035107261f5967712ae60043f441a9a53e0bd4ae18b2082bf) (ReplayFast.packedGroup 6 0xbbcbcd8b2a8173074403a867503d210d423b863f29e2311cbfd82a500b2004400e800b0c4e248406d820f043608ac2e085c72c6e4abc852920306260c0418692a70822006422892dd0c525f6c16583fd025e02e40a787f0817302e46cf422b886a311c207841327da143c00c8450843718fc1bf8dc3045637220f4c1d100ea00442fe827303d107c61908d8283d30c846de41df8db22c720e8c1670c7e0aac10f4167864211aa05cc1470fe101d6008801d054a002c31f805902ce01d407b843529e2036c0e880b9045a005c00c842f03d211dc0e1950d068a5c4c86492af08a20c4c2a2909d09e1070e20698cf30be300c5f840b98c4e077c36c81f1132501d60b38011001618fc03a8321038501d601c963119c210eca8598952e2649c4af785af00ea56c40d4821b11c202e20d4c43b13b2523c14b40758876338401c807500f6007c8668ac10a1e11420b3c01102ce62b40d4801083d318fc33b81df0b0e1b640f4422d886a2fdc1c8841283e3428cb06840e83d3616c36141df9bfe2d9c6e441d186fe2d9c12b41c39bbe2d9c6de41a98cc210ca0b3c57316ce111200ec0110106001c052800b003a4b9421a83211d5105261fe8166803b004400e800b005e119414990e92fd6253a05ecf9f2fd639247c4401d8022020c00380a5001618fc05e84f3015a0074c1083211b59007631f80110106001c05280bd09e602b4005801d1b6a643c6d6401d815a00fc0e18083042e338421d801d20ce01ec00f95b1017207c4b4a814315bd02f605280110106001c00580bd304219d462283251b6102f6052800b1af600440418007007e002c31f82172c9e58c421d807b003a419c2dc801f008202e41998d3304765f941688677017a62540a48eb0802306a495d801082a3010c219803103d100460d4801100860b7c0e88883215e09ac0a88ee103be13cc441863f07423b0cbbd8eec83bf119424a85bd1fa1054616f801103be054427990af04d6220c021863f074208b404e8eb8845b076cc878eba82a300440ef8883092a054402181e988ca0f8a0efd0af04d60b7c008800b052a3a9c441871309e618fc1d0825f0016643c7b041d183a2154a0edc713023e15ec01893190f82465ca3898790a19074600880a501a606a402d800b01b60744279857b03b6099c0f491790b121c4c12681de83ef093455941e988ca034c2bd81990981077e5568ab30b4e1e6c55741db8086027421941d1802207448e681db025a0dc20edc1db2b320dc20edc0430b120e4c26041d18022010c24a809d088106a600881a905d2011c0e4c57b01a6016c00581ab81b606420d4c00b1c09066608981f2832326440c3c98b08ea26320afd8ef1dc904fe3898588814b002c17c4055965a0e22008c63f0022015427980a5110607a431c80ad8cae188a052c01111060ba202ac883008d00460088055014a0b7c6b092bb09e618fc1d080ad0cbe362a056c65d1b890296279963119c21b04c6785fd0b9d015610f8055289e0ba202ac63f05d204fc02a855316da11aa02ac461321e15b2008c047092a0dc46c3800da89e0aea005c16f014a05bc02a80110c7e057c006816f000e0a740c3805b015a13cc005803d07be088487a81911da2134c2b28e911d96054ca8d4191851a2ca20c3c055030e02441484187830e064431f815f001a05bc00380ad09e60f7c6bf82ad1436360a0c8c63f02be00340b78007053a0154476863f2a924c5405684f3001658c4670843b0c5e18a431980e325e6004ca02875d033a064461681a91621061e0058d8902be01540b78007001a002c05684f30c7e0edcaa493152c62338421d862f0c5218cc07192f3002650140ce875d185a061c7ec8a1b1dad003602a800d020f0244174400d8332057c0b78107015a002c01e85030aca0a4c31f829d001e08b41108b25001e0884116808f165204940c8800d161106660db815f82de057a008c0910021057e0af88830021057e02a816f2576001a0a0c5ed13b102b60b78295014b020c0084055815a0a440528055215e08ec6c58b271da5015614881db110602b44d28ee1007a43d40b78083052a13cc03f80a50016119431f83df00aa362c19e8f0d09923c12056c1db052242bc11d803d21ea26940b78083052a13cc052800b0c7e0f7c0568141164e0acc7644141ad120a6caf88dca815b18fc0ed829102de020c14a84f307be00f487a807f014a002c44180ad03a201562ce83f70cee0aa416881c9061a07dcba28054815b5a24af88d82814b0294148863f03b60edc01a917b1dc223b40b78083052a552498a882f001658c4670843b2a1617340eb81df01c61d0c03d80ad069e0664212856506424052052c16f0522020c14a81db2a924c5401a917b105e18fc1db81410bf608ec08681db001618fcb188ce10876542c2dc85cd03ae12440719001015a1b8c3a1807b08fe066433d86190f5a222c4488747107e219c84988b724f202920a0c8830575002e0b7863f02820a44041829503560a642c9957705465934048800b208608840af828d053a0ae45948091053e364c21a8a1b1b310ae677283670af22c9214fc5311b1d057e0a0829103560a64abb964d02be024475b84352ef63b2a0afc43502bd0a660d5829120860a7c14c81ab05220ae426081252626156a15cd2590fae421c9bc8588853f0a440d592bb0661)) (q (ReplayFast.packedGroup 6 0x12c9c68503235e30cca5f849d0b7260bc20e4065886e014c21695f90906465201bc075008e0164198800709f213fc2d595a10bfe1f243e783032336424c28184eb006e02b42354037842e04742bd8037086e014c89f98e9085a01942ed80cd017e12942c4818501ba09940a29677065a068c2e680ff0d5901d619880470a8201d4c56846b2652130203ac541008e0344c5680b70172093c04387c90f9a416403a812f08d610140259391028a1d1405187b9035e10ca05cc5410b12169405c852081a31504a0180b98fa2224c66e8432816f001c27f40ad823a13ccad080fb0f92051441f88af297a4db42d340a5828e0d343fa809a80eb20fc82c80b908ba13acb954065823615ecca080d13059011e2a98011843e0f9c45f400b974e2b9a003c047000e0a541d88010800f01940038075262a13cc00580a5006a589409e954929ee18fc03f80472c62338421d95570b8e18a424d907f09061992052c4f30c7e0194003809d00eb011c0524007808e001c0058d7a80cb011c005806500230044023800b1d4901961d88e04809f04747044047808e013c05680652a9258c421d862f08f50196023806500e902b602780470c7e02b4023804f016e01960038011001618fc61b908500ca360a05bc0470c7e01d4056c0ef013b3384b1886c100fe633c0dd406587de0e8202bc5b30b110156281992f06e1011e008804f00ae019402384f300aa0274c108fcd0c76286c11b409d80ca001c6b0405580ca015c0278011013a001c65a8169190a359cb18843b0b8e0154a7586dd0c4262f476b4065815a42140278057016e0194c1080ad07763aea05bc0ad00ca001c08c40ad80ca00442e1406580ae013c008809d000e18fc21a94f1188e1294056828d086a53c403294f908f21514228829d04820ee2056ccb502d20e24b188d7e813b015c0278011001618fc04e82f72b36036c05b409d8c7e013c02b809d3042566c0569085051a119475d8eeb04a6228a056c04f0c7e0274acd801101f1027631f800b0022013c02b80db016e03f405680e10ae2053cc8e809d0fae1f6c06b87cb23361e3c98782270b9629fc9159339195e4e3476c40fd800e00446e8938d1b9502de21a94f1188e53e423c98af0ce2083c2d1822b0b8e170431092af24061144180830d22b644d420088dc80af013c05b80fd2c6233842dc86c1020e011c279849b09065fe410e8056820f0ec405b40fd81fa02dc0278007002218fc84282131b0503f6008800b016e013c0038107008e065c0e280fd00660452083c007020e358208ac24704ae190a083c007013a362205bc011016e011c0e18ed281f33b449c68eca816f00440b4804f0c7e13cc03a963119c2542c2e685c5037501d600380111afd013e008800b0c7e02dc14680750556013a03ac63f01b60f9c03a40d7800e035a070c007210a313a06bd0851bb502b600390851bb9027608e857b029e64749b3809d0fb6466c9aa409d88ca053c1f4991c80cb0a7446b401d828e0842004c7cf23361f24429811d0af6053c4529366800f0074004829509e6035c008800b0c7e001c5ca809d1d45001e00380d7003a002414a84f30022002c03280ad1eba4b9421a83f51ee102b665a863f02aa0e849488f7080cb0074004829509e6035c008800b0c7e3de40328f5d013b02b41fc406580860272003c0d700120074008800b0c7e001c717828d2aba38cc21a94f90c4611e4972992a801317a400480e10122016c008822101a6002c06d986b1d6d002606b80e100ca17a400480110c7e072405680f880cb038406980d7003a0454083925908b21f5c3ec87db210e24548cd931900ca0014091916f1fa1048e0919078820f034c02d80110016041c2bd81aa820f010c08340e18bd2035c069801d008e15ec02d8011001618fc0c894cf01c20a84aa38435065d052600b822c822b13cc24a41079fee02747d440d780160be400e80d7020e054206bc0b724b21f5c3ec9087122a4c6400280d708d242ba06bd2590fae421c14693870b0502de0088330803b02dc0bb801c816f002c0bb82f880eb0a744c1401d8106001c0178011003a4b9421a8b170b850076017801100162c5c0e18f78802307c40d48075022a0a9400580590022007413485cb256e4ce433a80b71a16035cc1f98590c12146c17d80e718ce0c141888148803b002c08a81a90022074406d82570642377c21a898a802301d40f8922b007e0a9402c81a9022a004400e800b0b2a07a413485cb256e4ce49f68caf01b60f9c94797b112f507c610d81a900ea045431f80ad03e1086e03a81a9022a004400e800b08ca11540f4857b0b961804149838704961624b9480db07ce32c20f4c1a9022a07442b941a9802205dc00e40758022007403a817781a611940bb4167a3ca54520adc0d30af646b2099d7ff26c23c1208ac05b00ea0454b2782170c7e58c421d85cd00f62d2c0d44115803a04cc008800b02ce13cc1528059042e119431f98e90c020a4c1c3823b022a5b1c957913e8267004423281330526557422e92c502b614da099c217001618fc09981d1052655742b584570691074600881c388ca0a4c0add0e9049e0014000815a81731174be0853280eb01d400e8011001618fc0e881e9017219d421a847729e25fec1528059010608b4bd78017085e070ca869637214a2bcc0a1813b04da) (q (ReplayFast.packedGroup 6 0x1bd488b4033800e00cc04190370a6e37c433780d308fa036c07740838066020c12b80db110642bc1358d8b1dc2496c08681ed24621f14101919b132a48141ad836b130e26141798208810700cc0048e14806700cc00480830cde023c06d8d8701a62642047c009010619bc0548883007a036c0479099292e11f4086826b0406037407280f79b0664bc6c440e58a5a46940468d8f0db22b54614837f214606fa06ec0d326c202344ca40a9801202a46b040d7a636648422588490aa2157205fc60f25c102a606d80d3014715ec0c8409b8062381a046c7130e16057a041c083006e01fc441803d011e4264135813d20fe028cb8994d88107001c01b803d011e043478393611b1900de0038e16806702dc0418009043e0dc4174803d0066043401b40338af6034c06d80330fc61302019c07f2296034cc1a80330b121c4c219826704ba07da041c0090b42140c10f804326c2585408687d9122a020c29c91cd21221102041d6150fae118c2b884d311d24e2a01bc08d023e09ac2c44033b06a076c2c4400980123b4c00480370066020c09095ed000e406cc4a938d2079020e0048083017e362a041c033010600dc004809b0cde01640548ddf271a58846fb40a9805e4c643e087bf0f9602a4bb68f4301fa5ffc770824b30dd02a601793190f7e20fc06997d7202a355c7ac8831297a0204306849d034a50648ed81328137001c6fe901b01a600bcbeb9319323e40f2041c033006e002421a80db04ae189ca4b80071bfa410401785872fae2b0c2c5903c8067002401b80a90066051c004809b006e002421a810f01ca020c06d825702762a4a04dc0d70af6026a06bcdf1201e117cbd3409ba50e026c6ef4033801200dc01980a9abda001c81b8ce1087615ec2489367207a291c2c895ab208100ce004803700b2035c06e803300f602a427580db04ae362c01790730f7e22bc077c563032100ce01f8033086a2fdcc018257045a12442168041266e362c017931931fa1f148188865310e133c81c40dd8012600c6c58083005e4c64c7e949f158d035e6d098fd1ea902a680798fd1bbd01ee03d938d206263f46fb407ba01e377c18e90148067001c6fe98fd206d002601b807b01520164004963119c210ecaf686c102d200cc06b85c50236126c76781f5250e3b2a06bc037015201ec0048033028e043caf681690876338406b97431dae161cc53942708a20594287851715b9035e67084912bda03dc06e857b01ad03767d48cb91fcd035e087928709b214f47d24033abda3a42004c0a901de002405f8d7e801300dc054807b01de051c087866f017e002401980d7086a360c12792c081af00fc49084770822059428e8ada806713cc33780bf028e043c06b8477086a35f40f28d830066453a06bc10f1afa0374a6e9424801319bc05f810f01ae10d423b80090ac600fc20884911b0e136411140d79b0e4a1c6c14009817e043c23b85631b0e35f4004826101ad03be0778d7882975db43e4411988f2045633585a28137043c069802f21ca026a07dd8fd1b3d01ee0548037023210ec07d807b020f13cc083407b8106001c650813b022a051c76a8217132e457c03d40fb806e03ec08c4123800e3b5208cc007022a043c0a380672512363208ac0071d3d029678080070af6029474f40bf821e00bcbec40a9806e02a408a8059010258c467095ed017e04642e28ecf023732dc0d24119ac62338436095ed00b2020408c84e508a2125c306918b19e201aa08cc0bf2bda3b3a05fd63119c21b042dc95ed0876016404084f30af6047427798cf25b6019407c9887049e02fa08ac0a9010200dcb188ce10d8204542e2810709e606ea08ac03701f703ec083c0071e02055cc4a80ff9dde4e3478340fb806e13cca8540bf82fe619a054c0a9017e00dc07780fb00b200fc0408d87187648ac27284510bf218348c5824f034a50645fb849d1b064e34a5e80dd1082060421140fb807e047412795a10fa21f243e786cd112621fc82c883f2126362427580ff086a360c4579063297a1bbc07d8591050612742e881451b1e25943a3828481ff1044c43849126fa363a077c0d3117d038600398fd1b1902a605f80a901c203bc0408d871afa139422885f929e503be01797992c2903860548059006e036c0708d7f0442034c4bf991329ce162c4ac88ff1319038633780e101a60dfc6c38d8901ba509427289210f9210d44578d8281c319bc45f80e101de36246c380fd810204bc2c591f323f246ba077c43501b6020c12782811b222a3c04481430f923624bb68d8281c311dc06ecd870b163622054c0db010602a431e80b982aa35fa054c037049e56843e8889301525b5c1bf40a9ab421f3c849919b0f9220fc82c80090cde04742bd80e50172062c0a6814b01ba10d4c7e80a91b0636242c8992081bb002408e857b31fa035e6be8d890b7e621cc33870b1b1d002608e846300124d84a128d7c815304746be81e51b0630e46c7840520c64df41e992bf051e124c05440d1b1fa362205fc24f000e123c6c640b9a1ce0222056c0071e0d028ec67937280eb0e7c6c64037806e154a023c41d108a2194266403780ea011c01b833124ba130423585ab258101f610b98e900fa058201bc075008e016401b80a28093115c024846c81470204003837109f213fc91584e50b5617fc032846b08be) (ReplayFast.packedGroup 6 0x58c42dc8035019a63a40ff819a801b00440068e151e0a007403d8eff31ee338200ec00d1e0a0044004801d271a3bb200ec435003a036c12b898a801b004400482a500aa003407c8d1700ae5c3cc9780d080af07947068eeb1b0604740699336801b58c467086c10936120cbfc800c80ab0044004805500ae0032039c0c11b11015e21a80dd2ca2059416e80339c0600cc6bc40558022002400e800d801a48dcb87400d9dd6118c006401d88765d0c67084972c621b0401c82a5315a311cbfc8053089a62bc25790cf00f201948a481d903ae1e94ab5820118f224d2008c0090aa6004400e805506e215ec02b80db07ce26342d383e70af6036c4c6821f13221fdc3cd84c1132a45e409f40578aa60054235845f0096015ca4184c080af4c8c2fc8ac506ba015a02ac07f0afe154c27c82a5235e5364121805501b6087c1f38981120e075c106897e80ab137c2bf84f900fe46bca6c94270c1a154c152801508d601cc05493a909820d042c4401d8022154c004850302920dc402a84a708d6162400a917901b60f9c00e41498a06004401e814901b60f9c9bf801c829300549c6846a8023154c00482e9246e11ac1cb801082370a9421d89592a1655fc51a4119886a53e40bc864b08560524217407b81f201ec70a40f9a9f210d408c4093b15603c48d791a929b21aec03f94270c1a452c2c584df015221c4049873c81e305e4312853a81bb53e4325820e803b00740b2897c819702e43ac92470a3d02e62c584df0962564201ac58b2ab610e401a8803284e4c8c328890122be5642039c07f284e18348a5986500e602e48d783ad00d5031e4718d8e81834e346c1405780ae10ca05cc58d2286503201ad55b0c96200a019c25b091d00367768ceb1c19002600380091daa00340048033006a05a4a13860d2296137c65a98ab062e0cc40d2858b29b24d3c054920d0d7621c4049c66b1a2a0f6437196da806b00240198035001a024c063816501b602e40608ed1029e03142cb94c907fe2a6a063c13724b503162b8814f1545024e00480350066030400680c5025a05a465a809304f648ac65b84e508a218340d283432315031607e80f88183037426a4035801a00cc0048035262a552409b80c10b16256476b838d299209ec2c386d904a22f42060c009001a00cc01a9315026e3b24a7b953f01e102a609b959926b214a2039d4d9025a5034b54858d26b255ec906403580120cc2019c033001300340038035001201fc03984df015202dc441858b2c4201d406d95e908a200f48578c652e260b0c06589930bde25fa054c007312a13fa039c009006a0034003807301b662ac0b2800724b604340479361018a051c7ad408f800e3632039c883289654fc039859f09ea109c2c480c10955002601a8009006d01de3379620806b003404780a900b201dca2585892a7e220c01a8553086613040608502806b512c01a9099261a1624a9f931500fe137c8a580bf062e2c041a78c6529b248342a984c109fa0d0438686d9179101de054808f001a00f4aef8589018e62ac2da8076818f003401e95df0b120f9c06d805900fe137c8a598ab0aa60c5c1a7988d235e536421e82bf18ca483429180c7028e0d0455e8a99157212dc2a68aba818f122c386811a815357b400680a9011d0316069897c8153036c337847d2c4257a4a258883007a496ca4b90af18ca4dfc28e823b02ca53642dc8345095a018c054825701a60dfc6c08d89018235e2054caa7153e12dc5504063828e053c6cf8f2700c63d02047c08f2bda02a203ec07d315902fe336940b2bca45fc05f8bc0808f128402340bf818e058c8c8816d21d9023e0048e1500120ba4004812101b60034337808f017e10d449081650c2a2a7205fc66f0012036c0068e0d018a04e4b87858b23e6346c24c9143017e1cf2090c0d31ac10316b8784190b165794bb687bf1ac2034c839802d1c3231942c386d915a5023e337808f02423834312808109ca1144307866f05be10d423b8c4715c62fdca868017007e0d1421698c50189048604084e52e1e012c228860f0cde162c8fc82df235e3ca4bb691a90f7e1cf490695e12456105c140802d00da3c640c98d64811f023c70680fdb0c2020427284510c1a10d462381a52c562fdc2079593007e0d12047c66f2e1e618407e400d811e0034767408f801a023c1984015802a62b206ec44931f6496a047c00d011e037400381211daa04ce21d847b022a45b2090cce12c621b0424d98cf01c612442dc843b2a9208ec98a810d02d22cb48b6847b0bf21644a5a90a31dae04847fe8cf12afe1b641228bfc82431864882937c81bb003406e411b8db22b62087c6f504b903be6e8992f1b95035e3a9859101ad039601e84b51a4a2fda06ec0db0af602e40c8408f801a00ce0048e08801b0024019808f06e2001c00695ed1cf9023e0198009000e023c2a9800d2bda3a1a047c0330012023c07280dd215e611c986858908d617fcb56850281bb611c857930d24b6220c0038aef08d613fc2c48713047615ec99182030bf203742d380ef058a2f4c1e884fc81bb117c025857b08661c4c2df80dc81df1c4c2bd85a7182d03960048033011e02a206ed4710c3a2104445841f212e17440ac40a980120ba2047c08f001b220c006408f800e57b4b18843b08f619dc8518e8b01071c2c36c8bfd12c6)))) (q (q (ReplayFast.packedGroup 6 0x340048607010211442688033023e004402b809f013a181c0d6946f264a63f462e8ddd07e620c40f387c90e11027630380230102114427284ed264a10d404e8cd105dd027e00493250c0e020422884d109da1394019800d023e004402b857b035a51bc6b88c9b07e618d4382809d1cd220c43df886b20e61434016926e813b06b401186070c6a53b4a86405780124d840008d60806700341a980090c0e020422884e5035a51bc99280110066354473c8def07e600bc0f3823b02cd00ce5558032802300e40084001829e15ec9b386cd00ae500c3f9800126aa555202bc463035a4164429809f0a860a0c3a393a680674d846c34011804602040d698210bfa10ec00882fd061208d49368822801b00243038023035a51bc992800d006600f4a008edf325e3b6465d83f3096900ce00680a90012181c011808108a2139427681ad28de4c9423d81cb0b4603e40198edf0e5e51dc166840b180900cec978056801b0024303808108a2139404e80a90066002430380230102114427284d1264a06b407c800d018a37bc806820d14f503169c78ddb0173034c01797d681530024303808108a2139427680090046013eb188ce10b8e126a019c0090066013c95d8ec8813b3b74027c277306500ce01980090c0e020422884e5264a02740278edf15564d846c0404f8012181c040845109da06b4a379325009e01641f997e31da1013e00486070046020422884e509da06b4a37932500b20fccbf1804f26c203e4077409d80660024303808108a21394992809d1dbe2aac9b08dd6813b0024303808108a2139427681ad28de01641f997e31d9d00ce00480590023181c01181ad28de0fccb18400d9cf24e3c7334009813a031400880c7001a00240038f011e1636342bd811f04b255f401987f4813b004405480c7001a0272008c00d0022032c06880072862002400680b90196004406883cd000e01d406e8e9f00ce051c8ec936281bb001c6fe8da3028e04440c191ed0fe9032e05c80a9018e01fc008800d00120a9400384e5025a032c2c586130b9201d406d80dd02ea3634033920123c503768f9858b237a1e2c3ce8559124210d48a040cb817200340048007018a0f3478380cb1b190316003800d00223b8a05cc0a9312a002400680a90022031ca9f800702ca030406280b881a3001c77140cb81a615c40a7961526660622062c5711e0d02e615289c50b2e31e419f4011817202a40068009000e00440628f0100ce3c2c74f857b028e13640898f11030a01d4aa494f704e23bbc0768ec4818b003400480071e02019c7858e171d3e096c0e04011801a002400380c7025616cc98a80751d8a00446c640b98152031c09b800d00120a9406284df0b16184c8f987310702120c1f780b8818b03140638137262a036c003800d00ea0594060897c818b02a40638137262a036c003800d00ea566400482a507da03441ea85870196162c55f91490189032e05483ed018e04dc00482a5019645245c996a10e8a0de400d94b281970024003800d018e56640548137262a01d41f680d107aa036c06540d19fba004470040cb854a0a741448ab48173137c2c5838101724bc48a040c7801a002400380671c2e33ac78540c587da04bc27298610102162c83f861323e645741c0873706fa120c8a08c49021210d42d681728183051c0a78f5a8153001c00684fe814702349eb409980fe510caad97f92c961514c8c40939ade48dc6ed40118086004203dd5531cfd017623c811508f500d60eb89388067465c389971d2f1d0046102905f00b9003600482a50022003401980410236036c03d803504ae362c77f8eed0af6117c0cc8e9d2bea4ab476187db0b66466c5d1403580f600d406981e5032215ec7748073841a090c2f940359b0601cc335803480f700f403f8435096a2fdc360849b09062cb4215864b0cb20a245cb4073818e361a020c03d00fe137c514858b22ba024a01ac59110f26482019c00d0022007401980351e0a362c77f9361325e043408f8eed1dc255ec072403580660044006801d01b600d402080d300e6028c77e40738ae20642020c0f71b0d00d60198011001a002400e80db007a01fc21a84b517ee1b0424d848509061144215842d0c96010423b8563006a034c0c840359b0e39746c440338022003400e80db31560594019803500e6034c03d8587032101ee784938d1de100d6335859700e6034c0628e9b028e2a92019c03d00fe10d425a8c4717ee5d0c85180330b0e53ec61b8d8915c6053c0ef40339e12336c6c78571029e2b8c0698aa2803b28a4099400d80220024006801d1c2a00cc77f9803006a362c4ac815b07aa3c3201accd32c623384c6780e305b65fe49618eec8067007470a8011001a002426f82890066036c12b9621119a441c4c140338512334c66a963119c210ec36084972e864cfc7868e9d302a0f542c38098803b00440068009054a007401a80db12b200cc68b857b00f65d04c7e8d8e80f704840c84033806a10d408c8479264622ec09d8033119e051c2288549132d00d6b188ce108761b04c43849b09065fe401a92371dd25d0477840359c32238c708401d80220034004801d12b253fc21a803504b6123c02ad2371b0500d60f282a51c1a358470c93f708be08341ea82ae803b137c2c5915d054a58c4670843b092e24840bc91af0196) (q (ReplayFast.packedGroup 6 0x327a03ac00100ea3a3203ec0011d62093c000916b0f9208547574079809e00bc0088001001a594406d860700f202f4127800122d61f2475797091d5101e6b2886070c1a020421a80fd2e86311c0d2950d17ee428c01f82810eea2aa2036c00108a619bc51b8dad086a2c5201ac0011af50046000808b002201f4b18843b19c257b43609743092e583401a84df0b160c5c49081e102f2560c75a806d0eb2491c13e877514bd01b647290aa806b10ec6708165006a181c0f0850f0a3a01b201ac1650876338400080352bde3aa475789b7162500d621d95ed19c258c401c98ad00a65fe486783a300c601e4120803480fb004404580010046155404e852b00fa01bc91b839706c501f600080230aaa137c2ff85b119fa3a3401c807d06c602fc22f84c318ca1b6407594f30fae210446384432722418ca5e86ef042e0514141849d0ba22594b8187470f021df41e4870d0b120994bc2893f15a1027600080111d1a0e5c2a340118116000404084e50022003421d8ce12bda02742c5892122ba05e48d7409daca2183404080cb034a33d468283d71a01022e000857718f631dcb18843b19c21b04ba184972c1a38fc8c586d92ca2022c4b194268117000463b8c7b02ca38e44db856f12462b8c58e407580023abc51b8ea880c70004752404f80023812006c00105f100260d6860703ce0e5431a4001801a001c000804f021a018c03a80091e023a7c0338d8d0af607ca004c00d0002027c03180b700fe002401e92bb07de027429d808a813b0034000809d00c7027c027800d0012018c674813c813f013c000800d0012001c09d81390e72027c06d8075016e029426f94ff269e0c5c20488cd08a203c49f640a5801a000404f809d816e001c03a80db02ca030404e84351539027e006804f0276018e000810700c5027600380fe809f496c027408b89be162c18b817d08a1013e000800d000e448c027808b00ea029401b408b801a00040039123009e00247e680371e023a7c9438eee809f013c03180090002003400396310876027401b912101150276309862d1241022e000800d000e05940608ada80c7000405b404f8002001c03a932e800300340048607004606b4000807f08a200f4027925b005a04f40198277311653645fb80b92855013e01e81ef0c0e008c03f8451035a51bc26f803329b22fdc6028bc280671214019402d8c0e01fc228851303950006004800d005a04ec45d8001009e036c04582d700c602740e54063835a181c019848304622cb2027c0230c0e013c21d890d165900060068165005a22ec09d80090c0e027c06d806312122a3422880d3024213446c380011b11027e01181ad0c0e3f3402795ed007258c421d982119c21a6c823809703c212143ca86e908a250ac13c8351003e0cac1cd409d919e181c2288545134d022e4ac802280c7051c0a7861501f63d4a026d7f90852556a016c009004606b4b108009001a022c05480db004606b43038165009a04e403183ff039653e488984510a22138c016863480c706b430382d700c61c8404e8019015a02e40f38417013e146c3d240b9a08e025ca1440ad804610d45fb851b03c1027630384510a220274270851503c5018e15280590c0e06b4a3786350b82171c9018529080e06ca026c00d02ca002401181ad0c0e1ce402695b90c6a08eca7c85b9208e025c03188d12a4902a601181ad2415027e0d689c9056e4e9a04ec1ad0c0e114428881fb0a2a5d9c0f0408b8012181c01181ad001a10ec67081e112421474287816500d900b6016904680db114402bc90d22162472016c76103f60c3440d400d801200b401e9401001a001c02b92bb1b1a010c09180671dc608341e6823f055d00b6036809d09d6001c0068057001201d404f8037005a001c65080e1000e37cc808802f08be41cc961894f0f821efc3e28ff905061f2c457919b0cea022c2b1818b04760b3a016c00d00ae0274036809f006e001c03a80db001210d4a75808120fe001ca7884a519ae53c424e8435188e001c6508609045a0bbc9808017005a543435b842f0922300c054857b28061f343e788632336424c265818b0a1a1ddc78740a9a0762fc42c3818680db02742758007001a015c004808101b6027c83f858b2e7a53fc21a806d037a14ea036c58b22ba4fb4062934f27a2073431595e100d902760068057017200dc00380750152001c650809d00964cdc05640a980ae003405c80a9001253c4c578435188e53c41168017085e031c22584ed26e24274a868313319e178a063c43529e208b400b842f12f2311c04084510c161824c27831306020c343b284af02d61a34241831f02161b8ca86814306f60e1431087ab0b4611da05cc0cb001a015c01b8007001201d405c8007013a031c6318fad1ab1032e185830702d633ba063c09d00961394003808108a24fb4b2197c5266e3c1a062d89d256d02e6004800d00ae02a421a92e52ca2182c623800700ea036ca7898af27da1044b21840f002e3c1c0e6936f0c5210bc0a784a9152e20acc2740a9800e161427380b909e9015e004800d0102015c05b9631087641fc310847a813f003405b4057801a001c02b959b01fd02760038eee80af001c27a938d055611ba006c0810012181c01181ad28de114427684e5001a07bc01e8033082e2fdc29d82cc806753b410c849a801b) (ReplayFast.packedGroup 6 0x39c2e28bf712d6069200ec43b19c246d4ad48f451cfe326436c80751cce57bc5f340038002000c032801d0cde57b48da949700a6362401780831e11014e029802f00ba3bc4041c5ff049e1c2c898405383ca00c46c1401d8a06000c032801d005e014c03ec4fd0b6e1c2c64740538ece000c2b284d300ca00741b6858908c600041f5802f054a05bc28c84f70b6e002c45f972f115a10cc06a80cf0f920a3c1ee8265126e4e4a00ec003003a014c235401d803a087a032c2e9000219bc00191b500c901de7068fe11c0501be860921a80cb178470c404fa192445a001c001009e000c33795ed2b8a525c6c38ee91dfa017602195fd108221243e587c70fbe45ac8ab817125d9000e1b8804f000601740178001054a016404084e5025213e42db85ff22621c142938ae30a51017626085032972614c3eb40038006087c00e850300ba13f42b7806188d63f84260405d8072319400084e50252140c27e846b2a7a1b6425084b314c9000e10f80010cda00740e9846b0a061624916805d108213042dd87cb0fca4544001852080bb166c33683f72ec60a9402c8129034e605c05d922301b206d2027c00105d2571470840458102503cb28860d0349010626c9369324d00d62b7920e806317fc0cf402d94e257845374017851201ba008ce691cbe0a1c710400d8e0a1c4c0e34001806a005c018800d2576019402181ad0c0e0044000802d008242443df88312bea3dc2020c017006200040228ea2806301040188065002e181c0d6800110621efc70291f51d4901060188065002e06b4303801100020104b05931c80830a9402c931f0c0e06b4a378e2d1eca00bc41887c9196645ac1f9823b03cd00c603b8065008600c484887c10f963ccc02740318002003400b843525ca3a8a016c60700fe114401e81ad00662fda00bc0011d6200b4000801700ba0034008803100c201f40208f5d035e09249d1407da15e09ac756866f08fa17fc425808d04be3a8a030c001005a0104000805d11063a92026c66b01ad00c67c280411ee2220c8578f6104d600c410585bf1efa1c4c0ee40418086083414495c10562203c4068811210e416448a905d00c100b6000804d002e01746da8dad005a369c2df8249000201340088db1009617fc0cf8db308be10146218c3f001a496c4ac810d1b6e15e436c870b00825e3c44588911082221446390972726424c37794bd0bee1e0cb5e84d70a1a17542ec84a3074a0eca016c001009a005c6d6804b1b6a117c02e88831b520a24ae0802c80f300bc8c0820d126101de0008ea880cb00040268d7a80a717fc029405d802e01340008d7b1d6200042ff804f005e093cb978ea90f921f3441f89150dde2da49034017801a005c008805d00c705e425a84352cae1b0401e807f093608b424299190855005e00684350022018c2098017003210b4217847b0c961144a7480f880c70034008800100c61dd402e866b0cde428c13e80f902324c8c09d88bb15d63ad2031c00d002200fc2e6805d02f203e45fb8435093608b408c842d003e2cb202ed4f9001901360f7800d0876004402684b9001a10ec026847b02f2004409998872b5245b42b19549047601fc8a58ce1262a2df4086852d00ba58c436084910b7257b400082710b8a126c19a82db165a2b442b0864f028a018c03c80650a1a21cc435889320b201dc144948080ef3e249408f8c80cb028c0468fa280c700440008f991eea3e747bf82890db247745d6404d801a0134008950a809b003421d963100220004026866b00c601dc0328eb1000200440069631087657b4335807919c212442dc923700023e34675906d0af21c2c21f83a880cb00340bc80390022019203cd0a31ef2020c76b4077a14638ec0418e3e80c700343359631214657b421d8011000238dc7cc8f751f3a0a2491b86d91f0a2e64329913e809b0034b188001009a018c03b8eb10b7241b203bc88b112a416484b919f0a5d018e00695ed00c501d601c8065845a5fe2026c43b2bda01acb188ce10d8216e401c8c771c7638bc6a680b516ee257c22f81cf1c660194bfc88030a8a0132037c2b1101e2034408908720b2245482e946a80db21cc449926880bb026421c805c80a7012c0cf40418e16185a016d2ad016a561c3ec85eb02f50076029843724ba4a2c2168375068a0752008c001000e3acc008807f003a31c400082f900ee010200ec01d00b6036c0068011005a62ac03a805b086a311c2ef806f05fa05e402c822521e500b6006801d00220004c55866f073211f42b18eaf00023a344db84db2a363aa200ec011003a00b492d401d80220004036801d188231146d980db31563a340378a371b5901be01e807f086a12d45fb97432146125c0d28ae3158216bc064406d80da004400084530a5601bc00a836300961284a5e88490fbe14ac23194d480db0044000800d003a62ac6d98e8d02ca26dc0364057841a025201ac001000e3aca008c00700023acc008804f00ae00d4a80806280af01e401197df00ad01e60458079009e00bc02b800d29fe10d403e808713f60212045c079009e00bc02b84df054a0164040800d0b1653fc8ae8435235e47cc086808500fb00043e4976d1d5101e600080111af5015e00082a500b2013c008803500f2059417c866f00fa2bd403a860728de10d409c847700ae083c11584510bb6))) (q (ReplayFast.packedGroup 6 0x136472984050bfe4e4c12f93f91116390424886170b7252aa015c02900060004007989900425254013801f003a3b5c7378e7f1c56117ca414029804a000c000800f004200740268e53002f08341218016804b000c000800f31320084013801f003a359c6b78d631ad61364202845f009a00ac6bb4021804e0004001800f003a164c21a988700ca00a4010802500f21b641918be8804b00a401080030002003c21a9887003a0092010c029000600040078027003a62646bf80013132007400f84350b2611dc010988700ca1b6412d8d870e1615e40748c1b15f24edc5c0402184b6621c6fa80e9011200843e840298006003c01380010b2610d4c4380651c321b645f485791c21009e0008003001e00740138029007201e40178ecb007f052cb97403980020074c4c80551afd00c691b8de280530004001800f004e6264a4a8029006201cc706403180060004007801d1c1100a6001800f000262646b04027801e6334000402580f23b5a010c80911263b5c83682892d7a16e48fb8dc8803f164c040815d118613aca22914b22c2339cc088051003608b4061401d8cde47a2007c553001e0074174807906610076174801f001e00bc00e807d06e1007e007801d0006000400f86eb0cda0fdc17386b3248a00bc2c483270e86148430784e90f9245544ff905917c1007e001818d000100760018001003a3ca400f846a803b003c000800305d200bc00585b709fa10cc36c85ff003a44c43868588803f137c2c7915d054a016433680f2803b00fc63284df0b1e4574152805907d602c48d78497089e38948558951004a101c1b7400f8002007400f800f002215f491b8466803f007400f82e9043e000c000802700420dc42ff846b09fa1304202845f008100860008003004216242ff911d06e10086275815d22c2020401c82a500b20facb138127020a008401480ab018606849208d391162158498b97b303fa19441684027854a016411c818d05160a0200fc01d05d2087c000800309be163c8ae808326a60a9402c852d003e162486382630b7602243e887c9112622bc02486e508e5007e26f858f22ba0a9402c9353007249041f580b1026a1fa48d7849701760364034905700e2009c01297b30bba07f200ec001036e0d8410f400380063c1400f801d000600c40228047009657f442487c723ea3b4a025c02f00ae3faa023c66f00ba3bb2022c0031c2900c600f801d0006000421a946700ca00c40178057292e3b4a018d5531d1100760018001003e00746fb843b236a56ac81f401d8006007c0188001008a007477680471ba648b442088490f96421c3ef852e808f128421d8ce12bde291200ec001003a362a022cd732c6210ec670801d236a428caf78e6b2c7e3a22018c463000219bcaf695c5236a11f46b98df1292e37fc2b184d31bbe1b649168fe1252e012c02388411b4205140669197056a3b841f59792803f000c2a94011801e1122001c011000600c476880790022000c00f80311da200040298045246e3772022c0110006007c0188ed104b600048da804f01ce0112029c00f0a4900c6008846319d600c2027d1712a15011601f9631087606c44f78a4f1496075c0a04031803e00440018331009e010c02280311d950116000800b1d9e16640228ed700a6039c75b40538db215bc53740458cd600042ce805900d601147658a371d21013e198800100b2118c8da8ed70ade013ca368dcb1896128436c94bd008e3f844208847108a03346ca919710fe21f40288dcf0e1646ec1198783021a051413a40518b320112027c001236a3b5c21d8ce122e256a424895ef009e1c2c5d0976b10e5013e1728be71fcd007e0018011003e00040278079003a3622027c001003a374426a800b086a3eaca3380e700a1007e00f804f08c6000c0088ceb00ca10d4028d5531dad013e000801f086a519a00fc463000600446758330803b003cb1d801e80230ba403a80031cae014c734845f00960004008801d09e658c421d91b52b5211ec74286d90e1601440278bfc80a7000c03a8e57002213cc1748001086a007ca338d711d0a010c36c870b00a6014472540758022000c23184d300ea01dca4a92651c11014e029906f29e900ae385802a80ef01d400882e900060004b18843b19c246d4ad485b9092257bc03b807b048615a203dc43b000246d49668e6e80ef3b5ca34963c80eb004427982e90006000421a9467003e358421084f31dae140436c8051044208a45a395e11689014607391f71c4a2ff42e6805080a709540c7401fac9605e403a40118022384a00ecd71041a090cac4401185d2000c0008463003a014c00f80111caa399cafe823d1091004617480010b3200440008c6d010601ec2b780768107354c022407b9cde28dc715401185d200042cc80030cd60044704809b00ad00460358001007e0c6c13f80b3008a38240088a371c05007e000801d00a610d400f946700f60196b0690a32a19007e0008599086a311c07a8179008a5d0c00f8221013608a423194a7167a054c2b78e2a803f05e421a9743188e00fc8fb85c517ee125c0d2801f12b63894217842d0ade131c32981d51dae0a2455b4053800235bc61a8c310b3201146b18053146e35aa029c5991ace30c461a84352e8635dc2b786d900a6359411085bf040e2d648518b5480a710d4ba1803f23ee) (q (ReplayFast.packedGroup 6 0x64e2007c005001619d400094f92c9a003400a8009801e016c0058003000e002495d809104420a7476a82891651003e00380031b1a004427980070002000c002800b079658c421d8ce13132004caf7960d01c61d7400789a524b642bc9799293033a18bc6168f0e801f39b40078e82802300140018001000e0044c4c8d75217a37ca008c0070002000c00580051e02166485e8d7508763384009960d0021003e250963d1d15002e00180071e16002c01e80030002001c8bd90f5217a003a005c0070006002c78540158006001c783805d1ddd002e00680090016001c00180791da9002e004800500020054abb91e90cee00340018435005e001c7778f0f00161b6476280e72ab215e401f8f00802b002400280030002001c0068015000e000c7778f0700ba002c33b8ec51e1e039c36c856f2ab2554a00ac4352eb60194aa98f0e801b00340008003000a0f2cc4c8ce12bde10ec0038f070006001c9668eee80233a0c01a8e8a801f3c04033826e801b000c0474009800600da002c0b70007000c0e580030366000c01180010022003400c859d0b2616640d68607086a02e420b86bd001e0024002400f8f6a0052002c0010006181c0d68023002216642c9859d001a006421a843b002e003c05c8417000a633ca39400d8366008c2ce81ad0b26181c22881fb0b3210d405c800d00120a9ca3985e5061a50a2006c607035a008c2cc85930b3a114421a80b903ce006c019800c8037277c1c78014801b005c011859d0b2606b421a86070172079c006843b0b32105c002801b03d6343ca3997ab225a040a00bc0230b3a06b42c984350c0e02e40f3843b0b324c7c037826d2852005615394728023000c0e58011000606b447740118006181c01181ad0002164c2ce863529f2411c04b91ee801f56d41aa400d87060bb40f54005a852029c18782ff001d000e0008003000a00348da90bd134a00442c98eff0e823b84786870f31a900460008003001a46d400b90bd002226943a080051dc200f487a925b002a007476980011e1a1c3c2bc83cf2ef9007685e91b5134a1d0492d807f110619bcaf68f0d08fa01bc0ce91ef1859005eb0690a329b1005681890391eaa08bc807401180c653e2006c553000b000c000800d000a004400e8868802300440018005000200344d290bd01ca496c101950b002a536485888690cde11f400091b5092204342b1819d08ea005c0df8d8f1e1221bc7784017ac1a124475c87130a1a21cc43f8ec716f24bba00ad0af0476496c85e89a50406542c01e90f5236a01fc2dc83452192428c278845110d217e4337806f08fa47bc2b1819d185a3b94389861d1122424c9d88ea08023001400080030c06000c000800d217a004400e8ece8023000c0028001001a269485e80e524b6080ca85803d21ea46d400a94d921622cd4c67960d002211f43378ece802300042b1819d08ea00446168761061a43040dc40158006000400690bd000a542c072925b134a080c01e90f5236a01fc85188690cde01bc23e91ef0ac606746168011a06a3d5c7f09012801f037c0d04005801a000c00091b500fe220c01d90b9326e55fc87a9173047604343a081f901ce003c00880151282000400b9899160e222c4479097122a4e14002918d1af1005e2ff8e9b1d4201b4bf040159dca1c2c2bc8e9309b2005428440118e823b244a08e90801f04340078edd1d323c0c1a08011105a0d5a007c7411d920914172800f1791005616a8872801f0d04798400d8006005c000860300060004006801f00b204c41b8801f0002000c007801705d60034098807f229616241a78015128241a40804015802a127a00fc003134a000200bc00300fe0034007805b000254ec85e810f06e2005c000953b00fe452c1a785891282130200bc8832a7601fc8a5812502ba230c27590a122c22e241a580af248e52b441480a0801f000400782a5036d00461449738801f000c0008011134a0bac03f800d22960d3c92d88830b1242f410186eb001e463c260400d8006003400082eb134a496c2c4810d0a0613040a982e129710056246871304bd003e38687130a69003610f8003000220bc476801506e2140c2b28060800700a40138017004a00bc021800f000600040068021003e08348ab87c10f7e1f2c82c92ad1e8657cc8074029804e005c012802f001e000c000800d0042007c00e8feb1e6a3fdc0ca845f009a045c26c87c90f9a1f3c76b883f122a424c2bc92110a09009e0128017001e000c000800d004200740218ed3041a455c3df976d1dd900960068e148043000c0078001086a55da00bc003001e0004c4c8d8b001b000c0078001003e009c0108017004a003400e859300f23b5c36c802d1e623f9c22f84050086093c8b585ff01d61f24a31884110a100360218001003a19ac06b8079005e3cb47f3800d2be61f343e789152126017a012c00f0006009c00098990042164c00e801f002e0094014802b0126096c074870b0af202243e887cf1126424c924926880570004c4c8593003a007c012803100533b5c6ca8dcb1b9e1b64c9384d9080a117c385857910e621ac3f0887f20b220fc2fc877d297a1bbc3a3849d0ba2157cbbf8662804b0004c4c804d1b05005e0158003001e000400e801f004e00840128029002e00e2016c70b0af200b201cce531caa387422f85010af2) (ReplayFast.packedGroup 1 0x2003c004800d005e000c0038ed500ce3bbc1a391ce8003003c006805b000a002c0018001000e10d497280130442019476a8f0f041a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38705 : (runProg 6 (evenMask 217) (s38705,get4 s38705 0) p38705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4503 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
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
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h21 h36 h38 h44 h52 h56 h71 h72 h74 h85 h98 h102 h103 h108 h116
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s38705 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7700,(R u1 Z3 1)⟩,⟨(R u52 Z993 52),(R (R Z4813 u8 8) u72 72),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1657,Z5789,Z1657,Z1657⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6883,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3757,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1146 u85 85),(R (R (R Z4898 u8 8) u56 56) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u57 Z2076 57),Z6054,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2911 u116 116),Z7028,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z660,(R Z4082 u36 36),Z660,Z660⟩,⟨(R u91 Z1380 91),Z5180,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,Z6332,Z2348,Z2348⟩,⟨(R u121 Z3150 121),(R (R Z7281 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z796,(R (R Z4736 u8 8) u72 72),Z796,Z796⟩,⟨Z1533,Z5491,Z1533,Z1533⟩,⟨Z2451,(R (R Z6753 u10 10) u74 74),Z2451,Z2451⟩,⟨(R Z3289 u56 56),Z7439,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3574,Z7805,(R u65 Z25 65)⟩,⟨(R Z1038 u116 116),(R (R (R Z4834 u8 8) u56 56) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1791,(R Z5853 u56 56),Z1791,Z1791⟩,⟨Z2780,Z6923,Z2780,Z2780⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3825,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R Z1199 u71 71),Z4929,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 Z2175 44),Z6092,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2943 121),(R (R Z7187 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z691,Z4226,Z691,Z691⟩,⟨(R u27 Z1399 27),(R Z5317 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,Z6460,Z2374,Z2374⟩,⟨Z3192,Z7309,Z3192,Z3192⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4756 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1552,Z5572,Z1552,Z1552⟩,⟨(R Z2483 u108 108),Z6776,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3307,Z7482,Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z7852,Z88⟩,⟨(R u21 Z1098 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1880 37),Z5970,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2824,Z6947,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z550 91),Z3882,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1238,(R Z5013 u36 36),Z1238,Z1238⟩,⟨(R u44 Z2235 44),(R (R Z6200 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2980 121),(R (R Z7210 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4374,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u21 Z1455 21),(R Z5377 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2404,Z6598,Z2404,Z2404⟩,⟨Z3208,Z7365,Z3208,Z3208⟩⟩,⟨⟨Z905,(R (R Z4775 u8 8) u72 72),Z905,Z905⟩,⟨(R u91 Z1592 91),Z5674,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 Z2573 98),Z6800,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3352,Z7537,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3696,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1114,(R (R Z4876 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u37 Z1972 37),Z6022,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2857 u103 103),Z6986,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4010 u8 8) u36 36) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5082,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z6250,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3101 u108 108),(R (R Z7245 u10 10) u74 74),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z760,(R (R Z4575 u36 36) u56 56),Z760,Z760⟩,⟨Z1507,(R Z5408 u56 56),Z1507,Z1507⟩,⟨(R Z2434 u103 103),(R (R Z6714 u10 10) u74 74),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3260,Z7402,Z3260,Z3260⟩⟩,⟨⟨Z929,(R (R Z4794 u8 8) u72 72),Z929,Z929⟩,⟨Z1640,(R Z5761 u36 36),Z1640,Z1640⟩,⟨(R Z2641 u116 116),Z6854,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3403,Z7638,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3524,Z7774,(R u1 Z9 1)⟩,⟨(R u52 Z1004 52),(R (R Z4818 u8 8) u72 72),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u98 Z1753 98),(R Z5819 u56 56),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u101 Z2732 101),(R (R Z6905 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3799,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R u7 Z1151 7) 21),(R (R Z4902 u8 8) u72 72),(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u121 Z2102 121),Z6058,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2931 121),Z7035,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z669,Z4122,Z669,Z669⟩,⟨(R u91 Z1384 91),Z5194,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2353 u38 38),Z6358,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3169,(R (R Z7286 u10 10) u74 74),Z3169,Z3169⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4740 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1538,Z5519,Z1538,Z1538⟩,⟨Z2455,(R (R Z6759 u10 10) u74 74),Z2455,Z2455⟩,⟨Z3293,Z7458,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,Z7811,(R u65 Z31 65)⟩,⟨(R u21 Z1043 21),(R (R Z4840 u8 8) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1811,(R Z5869 u56 56),Z1811,Z1811⟩,⟨Z2786,Z6929,Z2786,Z2786⟩⟩,⟨⟨(R Z429 u10 10),Z3841,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1203,(R Z4956 u36 36),Z1203,Z1203⟩,⟨Z2211,Z6100,Z2211,Z2211⟩,⟨(R u57 Z2947 57),(R (R Z7193 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z701,Z4254,Z701,Z701⟩,⟨(R u91 Z1421 91),Z5337,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2380 u102 102),Z6464,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3196,Z7317,Z3196,Z3196⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4761 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1560 27),(R Z5581 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),Z6781,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3311,Z7506,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3651,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u21 Z1102 21),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5982,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2831 u56 56),Z6953,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3890,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1248 u72 72),Z5022,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6204 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7227 u10 10) u74 74),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z728,Z4459,Z728,Z728⟩,⟨(R Z1494 u85 85),(R Z5381 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2412,Z6610,Z2412,Z2412⟩,⟨Z3219,Z7371,Z3219,Z3219⟩⟩,⟨⟨Z910,(R (R Z4781 u8 8) u72 72),Z910,Z910⟩,⟨Z1606,Z5705,Z1606,Z1606⟩,⟨Z2585,Z6805,Z2585,Z2585⟩,⟨Z3372,Z7543,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z176,Z3739,Z176,Z176⟩,⟨Z1134,(R (R Z4883 u8 8) u72 72),Z1134,Z1134⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6034 u10 10) u74 74),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2889,Z7004,Z2889,Z2889⟩⟩,⟨⟨Z622,(R (R Z4023 u8 8) u72 72),Z622,Z622⟩,⟨Z1329,(R Z5092 u36 36),Z1329,Z1329⟩,⟨(R u101 Z2316 101),Z6274,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3111 57),(R (R Z7259 u10 10) u74 74),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z774 u71 71),(R Z4658 u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1511,Z5426,Z1511,Z1511⟩,⟨Z2438,Z6720,Z2438,Z2438⟩,⟨Z3265,Z7408,Z3265,Z3265⟩⟩,⟨⟨Z933,(R (R Z4799 u8 8) u72 72),Z933,Z933⟩,⟨Z1644,(R Z5771 u36 36),Z1644,Z1644⟩,⟨(R u52 Z2649 52),Z6860,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3447,Z7655,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,Z7785,(R u1 Z16 1)⟩,⟨Z1018,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1018,Z1018⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5844,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R Z2748 u85 85),(R (R Z6911 u10 10) u74 74),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3814,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u21 (R u7 Z1162 7) 21),Z4910,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨Z2117,Z6067,Z2117,Z2117⟩,⟨(R u121 Z2935 121),(R (R Z7176 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z674,Z4178,Z674,Z674⟩,⟨(R u91 Z1389 91),(R Z5231 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2358,Z6378,Z2358,Z2358⟩,⟨Z3175,Z7295,Z3175,Z3175⟩⟩,⟨⟨Z807,(R (R (R Z4747 u8 8) u56 56) u72 72),Z807,Z807⟩,⟨Z1542,Z5540,Z1542,Z1542⟩,⟨Z2469,Z6764,Z2469,Z2469⟩,⟨Z3298,Z7463,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,Z7834,(R u1 Z38 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4846 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1815 u97 97),Z5954,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2794,Z6935,Z2794,Z2794⟩⟩,⟨⟨(R Z455 u74 74),Z3868,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4963,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2220 u108 108),(R (R Z6176 u10 10) u74 74),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2953 57),(R (R Z7199 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z711,Z4302,Z711,Z711⟩,⟨(R u91 Z1425 91),Z5354,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2386,Z6486,Z2386,Z2386⟩,⟨Z3200,Z7337,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4766 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1571 27),(R Z5594 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2525 121),Z6787,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3315,Z7513,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1106,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1106,Z1106⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),Z5997,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,⟨Z2837,Z6958,Z2837,Z2837⟩⟩,⟨⟨Z582,(R (R Z3982 u8 8) u72 72),Z582,Z582⟩,⟨(R Z1252 u72 72),Z5033,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2276,(R (R Z6214 u10 10) u74 74),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7233 u10 10) u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u7 Z735 7),(R Z4538 u56 56),(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R Z1499 u85 85),Z5390,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2420,Z6654,Z2420,Z2420⟩,⟨Z3240,Z7376,Z3240,Z3240⟩⟩,⟨⟨Z918,(R (R Z4785 u8 8) u72 72),Z918,Z918⟩,⟨Z1622,Z5735,Z1622,Z1622⟩,⟨Z2594,Z6824,Z2594,Z2594⟩,⟨Z3378,Z7554,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z187,Z3746,Z187,Z187⟩,⟨Z1138,(R (R Z4887 u8 8) u72 72),Z1138,Z1138⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6038,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2899,Z7010,Z2899,Z2899⟩⟩,⟨⟨(R Z640 u5 5),(R (R (R Z4035 u8 8) u56 56) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1351,(R Z5152 u36 36),Z1351,Z1351⟩,⟨Z2325,Z6294,Z2325,Z2325⟩,⟨(R u121 Z3132 121),(R (R Z7264 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z778,(R Z4710 u56 56),Z778,Z778⟩,⟨Z1518,Z5457,Z1518,Z1518⟩,⟨(R u44 Z2442 44),Z6726,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3271,Z7425,Z3271,Z3271⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4804 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1649,(R (R Z5775 u36 36) u56 56),Z1649,Z1649⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),Z6871,(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,⟨Z3465,Z7662,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7790,(R u65 Z20 65)⟩,⟨Z1029,(R (R Z4826 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1765,(R Z5849 u56 56),Z1765,Z1765⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6916 u10 10) u74 74),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3820,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R (R Z1195 u71 71) u85 85),Z4925,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u98 Z2160 98),Z6078,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2939 121),(R (R Z7182 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z681,Z4206,Z681,Z681⟩,⟨(R u91 Z1393 91),Z5292,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2365,Z6394,Z2365,Z2365⟩,⟨Z3182,Z7301,Z3182,Z3182⟩⟩,⟨⟨Z815,(R (R Z4752 u8 8) u72 72),Z815,Z815⟩,⟨Z1548,(R Z5548 u36 36),Z1548,Z1548⟩,⟨Z2476,Z6770,Z2476,Z2476⟩,⟨Z3303,Z7476,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3615,Z7841,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4852 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1851,(R (R Z5963 u10 10) u74 74),Z1851,Z1851⟩,⟨(R Z2803 u102 102),Z6941,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u91 Z541 91),Z3876,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1231,Z4993,Z1231,Z1231⟩,⟨(R u44 Z2227 44),(R (R Z6189 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2976 121),(R (R Z7204 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4330 u36 36),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1429 91),Z5367,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2395,Z6578,Z2395,Z2395⟩,⟨Z3204,Z7344,Z3204,Z3204⟩⟩,⟨⟨Z896,(R (R Z4770 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1585 91),(R Z5648 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2541,Z6794,Z2541,Z2541⟩,⟨Z3321,Z7531,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3690,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1110,(R (R Z4870 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u37 (R u7 Z1962 7) 37),Z6006,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2845,Z6979,Z2845,Z2845⟩⟩,⟨⟨Z608,(R (R Z3998 u8 8) u72 72),Z608,Z608⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5054,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2285 37),(R (R Z6228 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u52 (R u44 Z3069 44) 52),(R (R Z7239 u10 10) u74 74),(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨Z751,Z4550,Z751,Z751⟩,⟨Z1503,Z5400,Z1503,Z1503⟩,⟨(R Z2429 u103 103),Z6684,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3251,Z7389,Z3251,Z3251⟩⟩,⟨⟨Z924,(R (R (R Z4789 u8 8) u36 36) u72 72),Z924,Z924⟩,⟨Z1628,(R Z5747 u56 56),Z1628,Z1628⟩,⟨(R u52 Z2604 52),Z6848,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3385,Z7560,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z191,Z3752,Z191,Z191⟩,⟨(R Z1142 u85 85),(R (R Z4891 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6043,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R Z2906 u116 116),Z7022,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z648,Z4050,Z648,Z648⟩,⟨(R Z1358 u74 74),Z5175,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2339,Z6314,Z2339,Z2339⟩,⟨(R u121 Z3142 121),(R (R Z7270 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z784,Z4730,Z784,Z784⟩,⟨Z1528,(R Z5470 u36 36),Z1528,Z1528⟩,⟨(R u44 Z2447 44),(R (R Z6748 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3280,Z7431,Z3280,Z3280⟩⟩,⟨⟨(R u91 Z977 91),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,(R (R Z5783 u36 36) u56 56),Z1653,Z1653⟩,⟨Z2700,Z6876,Z2700,Z2700⟩,⟨Z3475,Z7676,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,Z7770,(R u1 Z5 1)⟩,⟨(R u52 Z999 52),(R (R Z4814 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1658,Z5790,Z1658,Z1658⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6901 u10 10) u74 74),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z1148,(R (R (R Z4899 u8 8) u56 56) u72 72),Z1148,Z1148⟩,⟨(R u121 Z2093 121),Z6055,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2915 57),Z7029,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z665,Z4094,Z665,Z665⟩,⟨(R u91 Z1381 91),Z5184,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2350 u38 38),Z6338,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3155,(R (R Z7282 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4737 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1535,Z5492,Z1535,Z1535⟩,⟨(R u44 Z2452 44),(R (R Z6755 u10 10) u74 74),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R Z3290 u56 56),Z7453,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,Z7806,(R u65 Z26 65)⟩,⟨(R Z1039 u116 116),(R (R Z4835 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1799,(R Z5857 u56 56),Z1799,Z1799⟩,⟨Z2781,Z6924,Z2781,Z2781⟩⟩,⟨⟨Z406,Z3835,Z406,Z406⟩,⟨(R (R Z1200 u71 71) u85 85),Z4930,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 Z2179 44),Z6094,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2944 121),(R (R Z7188 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4242,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1400 27),Z5327,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2376 u102 102),Z6461,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3193,Z7311,Z3193,Z3193⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4757 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1554 27),Z5574,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2484 u108 108),Z6777,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3308,Z7487,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3645,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u21 Z1099 21),(R (R Z4858 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1882 37),Z5971,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2827 u56 56),Z6948,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3883,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1240,(R Z5014 u36 36),Z1240,Z1240⟩,⟨(R u44 Z2236 44),(R (R Z6201 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2981 121),(R (R Z7212 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4390,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1470,(R (R Z5378 u36 36) u56 56),Z1470,Z1470⟩,⟨Z2406,Z6600,Z2406,Z2406⟩,⟨Z3209,Z7367,Z3209,Z3209⟩⟩,⟨⟨Z906,(R (R Z4776 u8 8) u72 72),Z906,Z906⟩,⟨(R u91 Z1596 91),Z5677,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2574,Z6801,Z2574,Z2574⟩,⟨Z3353,Z7538,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3727,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1115,(R (R (R Z4879 u8 8) u56 56) u72 72),Z1115,Z1115⟩,⟨(R u37 (R u7 Z1973 7) 37),Z6024,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R Z2858 u103 103),Z6990,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4014 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5083,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6258,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z7246 u10 10) u74 74),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R Z771 u71 71),(R Z4578 u36 36),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1508,(R Z5412 u56 56),Z1508,Z1508⟩,⟨Z2435,Z6715,Z2435,Z2435⟩,⟨Z3262,Z7403,Z3262,Z3262⟩⟩,⟨⟨Z930,(R (R (R Z4795 u8 8) u56 56) u72 72),Z930,Z930⟩,⟨Z1641,(R Z5763 u36 36),Z1641,Z1641⟩,⟨(R Z2642 u116 116),Z6855,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3441,Z7640,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3525,Z7775,(R u1 Z10 1)⟩,⟨(R u52 Z1005 52),(R (R Z4819 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u98 Z1754 98),Z5820,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u101 Z2734 101),(R (R Z6906 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3810,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1152 21),(R (R Z4903 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2106 121),Z6059,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2932 121),Z7036,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z670,Z4146,Z670,Z670⟩,⟨(R u91 Z1385 91),Z5199,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2354 u38 38),Z6366,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3172,(R (R Z7290 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1539,Z5521,Z1539,Z1539⟩,⟨Z2463,(R (R Z6761 u10 10) u74 74),Z2463,Z2463⟩,⟨Z3294,Z7459,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3596,Z7815,(R (R u65 Z34 65) u97 97)⟩,⟨(R u21 Z1044 21),(R (R Z4842 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5870 u56 56),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2788,Z6931,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z443 65),Z3854,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1206,Z4957,Z1206,Z1206⟩,⟨Z2214,(R (R Z6170 u10 10) u74 74),Z2214,Z2214⟩,⟨(R u57 Z2950 57),(R (R Z7194 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z705,(R Z4275 u36 36),Z705,Z705⟩,⟨(R u91 Z1422 91),Z5338,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2381 u102 102),Z6470,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3197,Z7332,Z3197,Z3197⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4762 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1565 27),(R Z5582 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),Z6782,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3312,Z7507,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u21 Z1103 21),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1901 101),Z5984,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2833,Z6954,Z2833,Z2833⟩⟩,⟨⟨Z560,Z3891,Z560,Z560⟩,⟨Z1249,Z5023,Z1249,Z1249⟩,⟨(R u44 Z2246 44),(R (R Z6209 u10 10) u74 74),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7229 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u7 Z729 7),(R Z4498 u56 56),(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R Z1495 u85 85),Z5382,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2414,Z6618,Z2414,Z2414⟩,⟨Z3233,Z7372,Z3233,Z3233⟩⟩,⟨⟨Z913,(R (R Z4782 u8 8) u72 72),Z913,Z913⟩,⟨Z1618,(R (R Z5713 u36 36) u56 56),Z1618,Z1618⟩,⟨(R u98 Z2586 98),Z6820,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3373,Z7544,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z177,Z3742,Z177,Z177⟩,⟨Z1135,(R (R Z4884 u8 8) u72 72),Z1135,Z1135⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6035 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2893,Z7006,Z2893,Z2893⟩⟩,⟨⟨Z628,(R (R Z4026 u8 8) u72 72),Z628,Z628⟩,⟨(R Z1330 u10 10),Z5099,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2317 101),Z6276,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),(R (R Z7260 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z775 u71 71),Z4662,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1513,Z5428,Z1513,Z1513⟩,⟨Z2439,Z6722,Z2439,Z2439⟩,⟨Z3267,Z7409,Z3267,Z3267⟩⟩,⟨⟨Z934,(R (R Z4801 u8 8) u72 72),Z934,Z934⟩,⟨Z1646,(R Z5772 u36 36),Z1646,Z1646⟩,⟨(R u52 Z2651 52),Z6861,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3449,Z7657,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3548,Z7786,(R u1 Z17 1)⟩,⟨Z1021,(R (R Z4823 u8 8) u72 72),Z1021,Z1021⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5845,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2753,(R (R Z6912 u10 10) u74 74),Z2753,Z2753⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3816,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R Z4911 u36 36),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u44 Z2118 44),Z6068,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2936 121),(R (R Z7177 u10 10) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z675,Z4182,Z675,Z675⟩,⟨(R u91 Z1390 91),(R Z5269 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2359,Z6380,Z2359,Z2359⟩,⟨Z3178,Z7296,Z3178,Z3178⟩⟩,⟨⟨Z809,(R (R Z4748 u8 8) u72 72),Z809,Z809⟩,⟨Z1545,(R Z5545 u36 36),Z1545,Z1545⟩,⟨Z2470,Z6765,Z2470,Z2470⟩,⟨Z3299,Z7465,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3603,Z7835,(R u1 Z41 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4847 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5955,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2797,Z6937,Z2797,Z2797⟩⟩,⟨⟨(R u27 Z518 27),Z3873,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4964,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2221 u108 108),(R (R Z6178 u10 10) u74 74),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2973 121),(R (R Z7200 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z712,Z4314,Z712,Z712⟩,⟨(R u91 Z1426 91),Z5360,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,Z6498,Z2388,Z2388⟩,⟨Z3201,Z7338,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4767 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1572 27),Z5601,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2529 121),Z6788,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3316,Z7516,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1107,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1107,Z1107⟩,⟨(R u37 Z1959 37),Z5998,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2839,Z6973,Z2839,Z2839⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z3986 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1253 u72 72),Z5039,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2278 37),(R (R Z6222 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7235 u10 10) u74 74),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u7 Z739 7),(R Z4539 u56 56),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1500,Z5394,Z1500,Z1500⟩,⟨Z2421,Z6670,Z2421,Z2421⟩,⟨Z3245,Z7383,Z3245,Z3245⟩⟩,⟨⟨Z920,(R (R Z4786 u8 8) u72 72),Z920,Z920⟩,⟨Z1625,Z5736,Z1625,Z1625⟩,⟨(R u52 Z2595 52),Z6826,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3380,Z7555,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3747,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1139,(R (R Z4888 u8 8) u72 72),Z1139,Z1139⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6040,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2900,Z7013,Z2900,Z2900⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4038 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1354 u74 74),(R (R Z5153 u36 36) u56 56),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2329,Z6296,Z2329,Z2329⟩,⟨(R u121 Z3136 121),(R (R Z7266 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z780,Z4722,Z780,Z780⟩,⟨Z1524,(R Z5464 u36 36),Z1524,Z1524⟩,⟨Z2443,Z6728,Z2443,Z2443⟩,⟨Z3274,Z7426,Z3274,Z3274⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4806 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1650,(R Z5776 u36 36),Z1650,Z1650⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z6872,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3469,Z7664,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7794,(R u65 Z21 65)⟩,⟨Z1032,(R (R Z4827 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1786 u36 36),Z5850,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6917,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3822,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R Z1196 u85 85),Z4926,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6082,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2940 121),(R (R Z7183 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z685,Z4210,Z685,Z685⟩,⟨(R u27 Z1395 27),(R Z5294 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2367,Z6398,Z2367,Z2367⟩,⟨Z3184,Z7302,Z3184,Z3184⟩⟩,⟨⟨Z816,(R (R Z4753 u8 8) u72 72),Z816,Z816⟩,⟨Z1549,(R Z5568 u56 56),Z1549,Z1549⟩,⟨Z2477,Z6771,Z2477,Z2477⟩,⟨Z3304,Z7477,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,Z7842,(R u65 Z67 65)⟩,⟨Z1095,(R (R Z4853 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u98 Z1857 98),(R (R Z5964 u10 10) u74 74),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2804 u102 102),Z6943,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u91 Z544 91),Z3879,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1232,Z4994,Z1232,Z1232⟩,⟨(R u44 Z2229 44),(R (R Z6190 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2977 121),(R (R Z7206 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4342,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1430 91),(R Z5369 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2398,Z6582,Z2398,Z2398⟩,⟨Z3205,Z7347,Z3205,Z3205⟩⟩,⟨⟨Z898,(R (R Z4772 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1586 91),Z5650,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2542 52),Z6795,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3326,Z7533,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3691,Z141,Z141⟩,⟨Z1111,(R (R (R Z4872 u8 8) u56 56) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1969 37),Z6008,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2853 u103 103),Z6980,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4002 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5063 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R (R Z6230 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u52 (R u44 Z3072 44) 52),(R (R Z7240 u10 10) u74 74),(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨Z753,(R Z4562 u36 36),Z753,Z753⟩,⟨Z1504,Z5401,Z1504,Z1504⟩,⟨(R Z2430 u103 103),Z6688,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3257,Z7390,Z3257,Z3257⟩⟩,⟨⟨Z925,(R (R Z4791 u8 8) u72 72),Z925,Z925⟩,⟨Z1629,(R Z5748 u56 56),Z1629,Z1629⟩,⟨Z2632,Z6850,Z2632,Z2632⟩,⟨Z3386,Z7564,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3753,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1143 u85 85),(R (R Z4892 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6044,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R Z2907 u116 116),Z7024,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z651,Z4054,Z651,Z651⟩,⟨(R u27 Z1377 27),Z5176,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,Z6316,Z2341,Z2341⟩,⟨(R u121 Z3143 121),(R (R Z7271 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z787,(R (R Z4733 u8 8) u72 72),Z787,Z787⟩,⟨Z1529,Z5474,Z1529,Z1529⟩,⟨(R u44 Z2448 44),(R (R Z6749 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3283,Z7432,Z3283,Z3283⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4810 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1654,(R (R Z5785 u36 36) u56 56),Z1654,Z1654⟩,⟨(R u37 Z2703 37),Z6877,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3489,Z7679,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,Z7771,(R u1 Z6 1)⟩,⟨Z1001,(R (R Z4815 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5793,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6902 u10 10) u74 74),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3794,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1149 21),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u121 Z2096 121),Z6056,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2929 57),Z7030,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z666,(R Z4106 u56 56),Z666,Z666⟩,⟨(R u91 Z1382 91),(R Z5187 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2351 u38 38),Z6340,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3158,(R (R Z7284 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4738 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1536,(R Z5503 u56 56),Z1536,Z1536⟩,⟨(R u44 Z2453 44),(R (R Z6756 u10 10) u74 74),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3291,Z7455,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,Z7807,(R u65 Z28 65)⟩,⟨(R Z1040 u116 116),(R (R Z4836 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1800,(R Z5858 u56 56),Z1800,Z1800⟩,⟨Z2783,Z6926,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z417 1),Z3837,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1201,(R Z4933 u56 56),Z1201,Z1201⟩,⟨Z2207,Z6096,Z2207,Z2207⟩,⟨(R u121 Z2945 121),(R (R Z7190 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z699,Z4246,Z699,Z699⟩,⟨(R u27 Z1401 27),Z5333,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2377 u102 102),Z6462,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3194,Z7312,Z3194,Z3194⟩⟩,⟨⟨Z826,(R (R Z4759 u8 8) u72 72),Z826,Z826⟩,⟨(R u27 Z1558 27),Z5578,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2486 u108 108),Z6778,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3309,Z7503,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1100 21),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1883 37),Z5972,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2829 u56 56),Z6950,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3885,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1242,(R Z5018 u36 36),Z1242,Z1242⟩,⟨(R u44 Z2239 44),(R (R Z6202 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2982 121),(R (R Z7213 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z724,Z4394,Z724,Z724⟩,⟨Z1476,(R Z5379 u36 36),Z1476,Z1476⟩,⟨Z2409,Z6606,Z2409,Z2409⟩,⟨Z3210,Z7368,Z3210,Z3210⟩⟩,⟨⟨Z908,(R (R Z4777 u8 8) u72 72),Z908,Z908⟩,⟨(R u91 Z1597 91),Z5691,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u98 Z2577 98),Z6803,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3355,Z7540,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3729,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1132,(R (R Z4880 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u37 (R u7 Z1974 7) 37),Z6026,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2887,Z7001,Z2887,Z2887⟩⟩,⟨⟨Z618,(R (R Z4018 u8 8) u72 72),Z618,Z618⟩,⟨Z1318,(R Z5084 u56 56),Z1318,Z1318⟩,⟨(R u101 Z2311 101),Z6262,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7247 u10 10) u74 74),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R Z772 u71 71),Z4622,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1509,Z5420,Z1509,Z1509⟩,⟨(R u44 Z2436 44),Z6717,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3263,Z7405,Z3263,Z3263⟩⟩,⟨⟨Z931,(R (R Z4796 u8 8) u72 72),Z931,Z931⟩,⟨Z1642,(R (R Z5764 u36 36) u56 56),Z1642,Z1642⟩,⟨(R Z2644 u116 116),Z6857,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3443,Z7652,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,Z7782,(R u1 Z11 1)⟩,⟨(R u52 Z1008 52),(R (R Z4820 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u98 Z1758 98),(R Z5833 u56 56),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u101 Z2738 101),(R (R Z6908 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z294 u72 72),Z3811,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u7 Z1158 7),Z4904,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u121 Z2109 121),Z6065,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2933 121),(R (R Z7173 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z671,(R Z4150 u36 36),Z671,Z671⟩,⟨(R u91 Z1387 91),Z5201,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2355 u38 38),Z6368,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3173,(R (R Z7291 u10 10) u74 74),Z3173,Z3173⟩⟩,⟨⟨Z804,(R (R Z4744 u8 8) u72 72),Z804,Z804⟩,⟨Z1540,Z5530,Z1540,Z1540⟩,⟨Z2464,(R (R Z6762 u10 10) u74 74),Z2464,Z2464⟩,⟨Z3295,Z7460,Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z35,Z3598,Z7816,Z35⟩,⟨(R u21 Z1046 21),(R (R Z4843 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5871 u56 56),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2790,Z6932,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1212,Z4959,Z1212,Z1212⟩,⟨(R Z2217 u108 108),(R (R Z6172 u10 10) u74 74),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2951 57),(R (R Z7196 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z706,Z4286,Z706,Z706⟩,⟨(R u91 Z1423 91),Z5339,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,Z6474,Z2382,Z2382⟩,⟨Z3198,Z7334,Z3198,Z3198⟩⟩,⟨⟨Z830,(R (R (R Z4764 u8 8) u56 56) u72 72),Z830,Z830⟩,⟨(R u27 Z1566 27),Z5584,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2519 121),Z6784,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3313,Z7509,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3663,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1104 21),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1902 101),Z5986,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2834,Z6956,Z2834,Z2834⟩⟩,⟨⟨Z565,(R (R Z3974 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1250 u72 72),Z5026,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6210 u10 10) u74 74),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7230 u10 10) u74 74),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u7 Z732 7),Z4503,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1496,Z5383,Z1496,Z1496⟩,⟨Z2415,Z6626,Z2415,Z2415⟩,⟨Z3234,Z7374,Z3234,Z3234⟩⟩,⟨⟨Z914,(R (R Z4783 u8 8) u72 72),Z914,Z914⟩,⟨Z1620,(R Z5714 u36 36),Z1620,Z1620⟩,⟨(R u98 Z2587 98),Z6821,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3375,Z7545,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z181,Z3743,Z181,Z181⟩,⟨Z1136,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1136,Z1136⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6036 u10 10) u74 74),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2894,Z7007,Z2894,Z2894⟩⟩,⟨⟨Z637,(R (R Z4030 u8 8) u72 72),Z637,Z637⟩,⟨(R Z1331 u10 10),Z5104,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2320 101),Z6282,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3117 57),(R (R Z7262 u10 10) u74 74),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z776 u71 71),Z4666,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1514,Z5430,Z1514,Z1514⟩,⟨(R u44 Z2440 44),Z6723,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3268,Z7410,Z3268,Z3268⟩⟩,⟨⟨Z935,(R (R Z4802 u8 8) u72 72),Z935,Z935⟩,⟨Z1647,(R Z5773 u36 36),Z1647,Z1647⟩,⟨(R u52 Z2656 52),Z6862,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3451,Z7658,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3550,Z7788,(R (R u1 Z18 1) u5 5)⟩,⟨Z1026,(R (R Z4824 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5847 u56 56),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2771,(R (R Z6914 u10 10) u74 74),Z2771,Z2771⟩⟩,⟨⟨(R Z298 u102 102),Z3817,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1181,Z4914,Z1181,Z1181⟩,⟨(R u44 Z2129 44),Z6070,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2937 121),(R (R Z7179 u10 10) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z679,Z4194,Z679,Z679⟩,⟨(R u91 Z1391 91),(R (R Z5273 u36 36) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2361,Z6382,Z2361,Z2361⟩,⟨Z3180,Z7298,Z3180,Z3180⟩⟩,⟨⟨Z810,(R (R Z4749 u8 8) u72 72),Z810,Z810⟩,⟨Z1546,(R Z5546 u36 36),Z1546,Z1546⟩,⟨Z2471,Z6767,Z2471,Z2471⟩,⟨Z3300,Z7467,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7836,(R u65 Z62 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u98 Z1845 98),Z5956,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2800 u102 102),Z6938,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u27 Z522 27),Z3874,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4968,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2224 44),(R (R Z6186 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2974 121),(R (R Z7201 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z713,Z4326,Z713,Z713⟩,⟨(R u91 Z1427 91),Z5362,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,Z6570,Z2389,Z2389⟩,⟨Z3202,Z7340,Z3202,Z3202⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4768 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1580 91),(R Z5604 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2532 121),Z6790,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3317,Z7519,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1108,(R (R Z4868 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u37 Z1960 37),Z5999,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2841,Z6976,Z2841,Z2841⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z3990 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5052 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2281 37),(R (R Z6224 u10 10) u74 74),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7236 u10 10) u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u7 Z742 7),Z4542,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨Z1501,Z5397,Z1501,Z1501⟩,⟨Z2424,Z6678,Z2424,Z2424⟩,⟨Z3246,Z7385,Z3246,Z3246⟩⟩,⟨⟨Z921,(R (R Z4787 u8 8) u72 72),Z921,Z921⟩,⟨Z1626,Z5737,Z1626,Z1626⟩,⟨(R u52 Z2597 52),Z6830,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3382,Z7556,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3749,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1140,(R (R Z4889 u8 8) u72 72),Z1140,Z1140⟩,⟨Z2054,Z6041,Z2054,Z2054⟩,⟨Z2901,Z7014,Z2901,Z2901⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4042 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1356 u74 74),(R Z5154 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2332,Z6304,Z2332,Z2332⟩,⟨(R u121 Z3137 121),(R (R Z7267 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z781,Z4723,Z781,Z781⟩,⟨Z1525,(R Z5468 u36 36),Z1525,Z1525⟩,⟨Z2444,Z6729,Z2444,Z2444⟩,⟨Z3276,Z7428,Z3276,Z3276⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4807 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1651,(R (R Z5779 u36 36) u56 56),Z1651,Z1651⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),Z6873,(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3470,Z7673,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7795,(R u65 Z22 65)⟩,⟨Z1036,(R (R Z4831 u8 8) u72 72),Z1036,Z1036⟩,⟨(R Z1787 u36 36),Z5851,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2778 u38 38),Z6920,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3823,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4927 u36 36),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2170,Z6084,Z2170,Z2170⟩,⟨(R u121 Z2941 121),(R (R Z7185 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z686,(R Z4214 u36 36),Z686,Z686⟩,⟨(R u27 Z1396 27),Z5295,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2368,Z6450,Z2368,Z2368⟩,⟨Z3186,Z7304,Z3186,Z3186⟩⟩,⟨⟨Z819,(R (R Z4754 u8 8) u72 72),Z819,Z819⟩,⟨Z1550,Z5569,Z1550,Z1550⟩,⟨Z2481,Z6773,Z2481,Z2481⟩,⟨Z3305,Z7478,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3620,Z7846,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u21 Z1096 21),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5966,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2805 u102 102),Z6944,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u91 Z546 91),Z3880,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1234,Z4999,Z1234,Z1234⟩,⟨(R u44 Z2230 44),(R (R Z6191 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2978 121),(R (R Z7207 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4354 u56 56),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1446,(R Z5375 u36 36),Z1446,Z1446⟩,⟨Z2401,Z6584,Z2401,Z2401⟩,⟨Z3206,Z7362,Z3206,Z3206⟩⟩,⟨⟨Z901,(R (R Z4773 u8 8) u72 72),Z901,Z901⟩,⟨(R u91 Z1590 91),Z5656,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2552 52),Z6797,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3341,Z7534,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3692,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1112,(R (R Z4873 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u37 Z1970 37),Z6010,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2855 u103 103),Z6981,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4006 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5066,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2299,Z6238,Z2299,Z2299⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7242 u10 10) u74 74),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z754,(R Z4563 u36 36),Z754,Z754⟩,⟨Z1505,Z5402,Z1505,Z1505⟩,⟨(R Z2432 u103 103),Z6706,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3258,Z7399,Z3258,Z3258⟩⟩,⟨⟨Z926,(R (R Z4792 u8 8) u72 72),Z926,Z926⟩,⟨Z1631,(R Z5749 u56 56),Z1631,Z1631⟩,⟨Z2633,Z6851,Z2633,Z2633⟩,⟨Z3388,Z7566,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3754,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1144 u85 85),(R (R (R Z4894 u8 8) u56 56) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6046,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R Z2908 u116 116),Z7025,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z654,Z4066,Z654,Z654⟩,⟨(R u91 Z1378 91),Z5178,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2342,Z6318,Z2342,Z2342⟩,⟨(R u121 Z3144 121),(R (R Z7278 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z789,(R (R Z4734 u8 8) u72 72),Z789,Z789⟩,⟨Z1530,Z5478,Z1530,Z1530⟩,⟨Z2449,(R (R Z6750 u10 10) u74 74),Z2449,Z2449⟩,⟨(R Z3285 u56 56),Z7435,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z985,(R (R Z4811 u8 8) u72 72),Z985,Z985⟩,⟨Z1655,(R Z5786 u36 36),Z1655,Z1655⟩,⟨(R u37 Z2708 37),Z6881,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3491,Z7685,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,Z7773,(R u1 Z7 1)⟩,⟨(R u52 Z1002 52),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u98 Z1752 98),Z5799,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u101 Z2729 101),(R (R Z6903 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3795,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1150 21),(R (R Z4901 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u121 Z2100 121),Z6057,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2930 121),Z7034,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z668,Z4114,Z668,Z668⟩,⟨(R u91 Z1383 91),Z5191,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2352,Z6354,Z2352,Z2352⟩,⟨Z3160,(R (R Z7285 u10 10) u74 74),Z3160,Z3160⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4739 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1537,Z5510,Z1537,Z1537⟩,⟨(R u44 Z2454 44),(R (R Z6758 u10 10) u74 74),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3292,Z7456,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,Z7810,(R u65 Z29 65)⟩,⟨(R Z1041 u116 116),(R (R Z4838 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1801,(R Z5863 u56 56),Z1801,Z1801⟩,⟨Z2784,Z6927,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z424 1),Z3840,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1202,Z4934,Z1202,Z1202⟩,⟨Z2209,Z6098,Z2209,Z2209⟩,⟨Z2946,(R (R Z7191 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z700,Z4250,Z700,Z700⟩,⟨(R u27 Z1402 27),Z5334,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2379 u102 102),Z6463,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3195,Z7315,Z3195,Z3195⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4760 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1559 27),Z5580,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2487 u108 108),Z6779,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3310,Z7504,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3649,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u21 Z1101 21),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1885 37),Z5974,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2830 u56 56),Z6951,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3888,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1245,Z5021,Z1245,Z1245⟩,⟨(R u44 Z2242 44),(R (R Z6203 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2998,(R (R Z7214 u10 10) u74 74),Z2998,Z2998⟩⟩,⟨⟨(R u7 Z726 7),(R Z4406 u56 56),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1483,(R Z5380 u36 36),Z1483,Z1483⟩,⟨Z2411,Z6608,Z2411,Z2411⟩,⟨Z3211,Z7369,Z3211,Z3211⟩⟩,⟨⟨Z909,(R (R (R Z4780 u8 8) u56 56) u72 72),Z909,Z909⟩,⟨(R u91 Z1598 91),(R Z5703 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2584 98),Z6804,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3359,Z7541,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3737,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1133,(R (R Z4882 u8 8) u72 72),Z1133,Z1133⟩,⟨Z2011,Z6028,Z2011,Z2011⟩,⟨Z2888,Z7003,Z2888,Z2888⟩⟩,⟨⟨Z621,(R (R Z4022 u8 8) u72 72),Z621,Z621⟩,⟨Z1325,Z5085,Z1325,Z1325⟩,⟨(R u101 Z2313 101),Z6270,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),(R (R Z7257 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z773,Z4646,Z773,Z773⟩,⟨Z1510,(R Z5421 u36 36),Z1510,Z1510⟩,⟨Z2437,Z6719,Z2437,Z2437⟩,⟨Z3264,Z7406,Z3264,Z3264⟩⟩,⟨⟨Z932,(R (R Z4797 u8 8) u72 72),Z932,Z932⟩,⟨Z1643,(R Z5765 u36 36),Z1643,Z1643⟩,⟨(R Z2645 u116 116),Z6858,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3446,Z7654,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,Z7784,(R u1 Z15 1)⟩,⟨Z1016,(R (R Z4821 u8 8) u72 72),Z1016,Z1016⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5841,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u101 Z2740 101),(R (R Z6909 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3813,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u21 (R u7 Z1160 7) 21),Z4906,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R Z2112 u97 97),Z6066,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2934 121),(R (R Z7174 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z673,Z4158,Z673,Z673⟩,⟨(R u91 Z1388 91),Z5210,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2356,Z6370,Z2356,Z2356⟩,⟨Z3174,(R (R Z7292 u10 10) u74 74),Z3174,Z3174⟩⟩,⟨⟨Z806,(R (R Z4745 u8 8) u72 72),Z806,Z806⟩,⟨Z1541,Z5537,Z1541,Z1541⟩,⟨Z2465,(R (R Z6763 u10 10) u74 74),Z2465,Z2465⟩,⟨Z3297,Z7462,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3599,Z7817,(R u1 Z36 1)⟩,⟨(R u21 Z1051 21),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5953,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2792,Z6934,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1222 u8 8),(R Z4962 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2219 u108 108),(R (R Z6174 u10 10) u74 74),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2952 57),(R (R Z7197 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z707,(R Z4298 u56 56),Z707,Z707⟩,⟨(R u91 Z1424 91),Z5352,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2383,Z6482,Z2383,Z2383⟩,⟨Z3199,Z7335,Z3199,Z3199⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4765 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1570 27),Z5591,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2523 121),Z6785,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3314,Z7510,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1105 21),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1903 101),Z5996,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2836,Z6957,Z2836,Z2836⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z3978 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1251 u72 72),Z5029,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6211 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7232 u10 10) u74 74),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u7 Z733 7),Z4526,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R Z1498 u85 85),Z5387,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2418,Z6628,Z2418,Z2418⟩,⟨Z3239,Z7375,Z3239,Z3239⟩⟩,⟨⟨Z916,(R (R Z4784 u8 8) u72 72),Z916,Z916⟩,⟨Z1621,(R Z5734 u56 56),Z1621,Z1621⟩,⟨(R Z2589 u116 116),Z6823,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3376,Z7552,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z182,Z3745,Z182,Z182⟩,⟨Z1137,(R (R Z4886 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6037,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2895,Z7008,Z2895,Z2895⟩⟩,⟨⟨(R Z639 u5 5),(R (R (R Z4034 u8 8) u56 56) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1344,Z5141,Z1344,Z1344⟩,⟨(R u101 Z2322 101),Z6286,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3118 57),(R (R Z7263 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z777,Z4670,Z777,Z777⟩,⟨Z1515,Z5436,Z1515,Z1515⟩,⟨(R u44 Z2441 44),Z6725,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3270,Z7423,Z3270,Z3270⟩⟩,⟨⟨(R u27 Z941 27),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1648,(R Z5774 u36 36),Z1648,Z1648⟩,⟨(R u52 Z2662 52),Z6869,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3463,Z7661,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,Z7789,(R u65 Z19 65)⟩,⟨Z1027,(R (R Z4825 u8 8) u72 72),Z1027,Z1027⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z5848 u56 56),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6915 u10 10) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u7 Z317 7),Z3818,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1183,Z4922,Z1183,Z1183⟩,⟨(R u98 Z2148 98),Z6072,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2938 121),(R (R Z7180 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z680,Z4198,Z680,Z680⟩,⟨(R u91 Z1392 91),Z5282,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2362,Z6390,Z2362,Z2362⟩,⟨Z3181,Z7299,Z3181,Z3181⟩⟩,⟨⟨Z813,(R (R Z4751 u8 8) u72 72),Z813,Z813⟩,⟨Z1547,(R (R Z5547 u36 36) u56 56),Z1547,Z1547⟩,⟨Z2475,Z6768,Z2475,Z2475⟩,⟨Z3302,Z7474,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,Z7840,(R u65 Z64 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4851 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u98 Z1848 98),(R (R Z5962 u10 10) u74 74),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2802 u102 102),Z6940,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u27 Z531 27),Z3875,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1229,(R Z4969 u36 36),Z1229,Z1229⟩,⟨(R u44 Z2226 44),(R (R Z6188 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2975 121),(R (R Z7203 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z717,Z4327,Z717,Z717⟩,⟨(R u91 Z1428 91),Z5366,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,Z6572,Z2392,Z2392⟩,⟨Z3203,Z7341,Z3203,Z3203⟩⟩,⟨⟨Z883,(R (R Z4769 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1584 91),Z5636,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2537 u97 97),Z6792,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3319,Z7520,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1109,(R (R Z4869 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u37 Z1961 37),Z6000,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2843,Z6977,Z2843,Z2843⟩⟩,⟨⟨Z596,(R (R Z3994 u8 8) u72 72),Z596,Z596⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5053 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2284 37),(R (R Z6226 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3052,(R (R Z7237 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z747,Z4546,Z747,Z747⟩,⟨Z1502,(R Z5399 u56 56),Z1502,Z1502⟩,⟨Z2427,Z6680,Z2427,Z2427⟩,⟨Z3247,Z7387,Z3247,Z3247⟩⟩,⟨⟨Z922,(R (R Z4788 u8 8) u72 72),Z922,Z922⟩,⟨Z1627,(R Z5739 u56 56),Z1627,Z1627⟩,⟨(R u52 Z2600 52),Z6833,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3384,Z7558,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3750,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1141,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1141,Z1141⟩,⟨(R (R Z2058 u102 102) u103 103),Z6042,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨Z2905,Z7015,Z2905,Z2905⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4046 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1357 u74 74),(R Z5174 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2335,Z6313,Z2335,Z2335⟩,⟨(R u121 Z3138 121),(R (R Z7269 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z783,Z4726,Z783,Z783⟩,⟨Z1527,(R (R Z5469 u36 36) u56 56),Z1527,Z1527⟩,⟨(R u44 Z2446 44),Z6730,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3277,Z7429,Z3277,Z3277⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4808 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1652,(R Z5780 u36 36),Z1652,Z1652⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),Z6875,(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,⟨Z3472,Z7675,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,Z7803,(R u65 Z24 65)⟩,⟨(R Z1037 u116 116),(R (R Z4832 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1788 u36 36),Z5852,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6921,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3824,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R (R Z1198 u71 71) u85 85),Z4928,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u44 Z2172 44),Z6090,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2942 121),(R (R Z7186 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z687,Z4222,Z687,Z687⟩,⟨(R u27 Z1398 27),Z5316,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,Z6458,Z2371,Z2371⟩,⟨Z3187,Z7308,Z3187,Z3187⟩⟩,⟨⟨Z822,(R (R Z4755 u8 8) u72 72),Z822,Z822⟩,⟨Z1551,Z5570,Z1551,Z1551⟩,⟨(R Z2482 u108 108),Z6774,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3306,Z7480,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3642,Z7847,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u21 Z1097 21),(R (R Z4856 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1879 37),Z5969,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,Z6945,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z548 91),Z3881,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1236,Z5005,Z1236,Z1236⟩,⟨(R u44 Z2233 44),(R (R Z6192 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2979 121),(R (R Z7209 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z721,Z4358,Z721,Z721⟩,⟨Z1447,(R Z5376 u36 36),Z1447,Z1447⟩,⟨Z2403,Z6590,Z2403,Z2403⟩,⟨Z3207,Z7364,Z3207,Z3207⟩⟩,⟨⟨Z904,(R (R (R Z4774 u8 8) u36 36) u72 72),Z904,Z904⟩,⟨(R u91 Z1591 91),(R Z5659 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2554 52),Z6798,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3351,Z7536,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3694,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1113,(R (R Z4874 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u37 (R u7 Z1971 7) 37),Z6018,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R Z2856 u103 103),Z6983,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4007 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5078 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),Z6246,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3100 u116 116),(R (R Z7243 u10 10) u74 74),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z757,(R (R Z4574 u36 36) u56 56),Z757,Z757⟩,⟨Z1506,(R Z5404 u56 56),Z1506,Z1506⟩,⟨(R Z2433 u103 103),Z6712,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3259,Z7400,Z3259,Z3259⟩⟩,⟨⟨Z927,(R (R Z4793 u8 8) u72 72),Z927,Z927⟩,⟨Z1635,Z5750,Z1635,Z1635⟩,⟨Z2639,Z6853,Z2639,Z2639⟩,⟨Z3390,Z7637,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3756,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1145 u85 85),(R (R Z4895 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2062 u72 72) u103 103),Z6053,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨(R Z2910 u116 116),Z7026,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z657,Z4078,Z657,Z657⟩,⟨(R u91 Z1379 91),(R Z5179 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,Z6320,Z2345,Z2345⟩,⟨(R u121 Z3149 121),(R (R Z7280 u10 10) u74 74),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z793,(R (R Z4735 u8 8) u72 72),Z793,Z793⟩,⟨Z1532,(R Z5490 u56 56),Z1532,Z1532⟩,⟨Z2450,(R (R Z6752 u10 10) u74 74),Z2450,Z2450⟩,⟨(R Z3288 u56 56),Z7438,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z989,(R (R Z4812 u8 8) u72 72),Z989,Z989⟩,⟨Z1656,(R Z5787 u36 36),Z1656,Z1656⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6882,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3495,Z7699,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38705 ok38705)
